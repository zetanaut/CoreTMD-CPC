"""Local log-grid cubic interpolation for the specified NNPDF member."""
import pathlib
import numpy as np


def _hermite(t, v0, d0, v1, d1):
    t2, t3 = t * t, t * t * t
    return (2 * t3 - 3 * t2 + 1) * v0 + (t3 - 2 * t2 + t) * d0 + (-2 * t3 + 3 * t2) * v1 + (t3 - t2) * d1


def _slope(t, v, i):
    """Finite-difference derivative at knot i: central average inside, one-sided at the ends."""
    n = len(t)
    if i == 0:
        return (v[1] - v[0]) / (t[1] - t[0])
    if i == n - 1:
        return (v[-1] - v[-2]) / (t[-1] - t[-2])
    return 0.5 * ((v[i + 1] - v[i]) / (t[i + 1] - t[i]) + (v[i] - v[i - 1]) / (t[i] - t[i - 1]))


class GridPDF:
    """One member of an LHAPDF set, read from its `lhagrid1` file."""
    is_placeholder = False

    def __init__(self, path):
        self.path = pathlib.Path(path)
        self.name = self.path.stem
        blocks = [b.strip() for b in self.path.read_text().split("---")]
        if "lhagrid1" not in blocks[0]:
            raise ValueError(f"{path}: not an lhagrid1 file")
        self.subgrids = []
        for b in blocks[1:]:
            if not b:
                continue
            lines = b.splitlines()
            xs = np.array(lines[0].split(), dtype=float)
            qs = np.array(lines[1].split(), dtype=float)
            pids = [int(p) for p in lines[2].split()]
            vals = np.array(" ".join(lines[3:]).split(), dtype=float).reshape(len(xs), len(qs), len(pids))
            self.subgrids.append((np.log(xs), np.log(qs ** 2), pids, vals, qs[0], qs[-1]))

    def xfxQ(self, pid, x, Q):
        for block in self.subgrids:
            lx, lq2, pids, vals, qmin, qmax = block
            if qmin <= Q < qmax or (Q == qmax and block is self.subgrids[-1]):
                break
        else:
            raise ValueError(f"Q = {Q} outside the grid of {self.name}")
        if not (np.exp(lx[0]) <= x <= np.exp(lx[-1])):
            raise ValueError(f"x = {x} outside the grid of {self.name}")
        v = vals[:, :, pids.index(pid)]
        tx, tq = np.log(x), np.log(Q * Q)
        ix = min(max(int(np.searchsorted(lx, tx, side="right")) - 1, 0), len(lx) - 2)
        iq = min(max(int(np.searchsorted(lq2, tq, side="right")) - 1, 0), len(lq2) - 2)
        dx = lx[ix + 1] - lx[ix]
        u = (tx - lx[ix]) / dx
        ks = range(max(iq - 1, 0), min(iq + 2, len(lq2) - 1) + 1)
        col = {k: _hermite(u, v[ix, k], _slope(lx, v[:, k], ix) * dx,
                           v[ix + 1, k], _slope(lx, v[:, k], ix + 1) * dx) for k in ks}
        kk = sorted(col)
        tk, vk = lq2[kk], np.array([col[k] for k in kk])
        j = kk.index(iq)
        dq = lq2[iq + 1] - lq2[iq]
        return float(_hermite((tq - lq2[iq]) / dq, vk[j], _slope(tk, vk, j) * dq,
                              vk[j + 1], _slope(tk, vk, j + 1) * dq))
