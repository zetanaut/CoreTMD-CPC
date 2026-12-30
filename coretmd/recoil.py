"""Reduced E605 replay. No optimizer, PDF installation or network connection."""
from csv import reader
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from math import acos, exp, expm1, fsum, log1p, pi, tanh
from pathlib import Path

from .reuse import Case, Family, Scope, compare

BINS = "bb751f5e3148e5fbe69732c5d7f27a57773c7dd3bf60a02637b89765d65af7b3"
WEIGHTS = "c98cd5f026af0e7380e0eea53143b8aea4a44da19d57ba1cd046dc80282b2dee"
K = range(7)


def _read(name, digest):
    source = Path(__file__).parent / "data" / name
    raw = source.read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != digest:
        raise ValueError("Unexpected input " + name)
    return [list(map(float, r)) for r in reader(raw.decode().splitlines()) if not r[0].startswith("#")]


def plan(subdivisions=40):
    """Project the angular integrals onto the piecewise linear basis.

    Accumulate one triangle in the radial variables. Reflect it in the
    knot indices before rationalizing. Exterior nodes have zero weight.
    """
    if type(subdivisions) is not int or subdivisions <= 0:
        raise ValueError("Positive integer subdivisions required")
    step = .4/subdivisions
    grid = []
    unit = [0.]*7
    for i in range(6*subdivisions):
        r = (i+.5)*step
        m = 2*pi*r*step
        j, left = divmod(i, subdivisions)
        b = (left+.5)/subdivisions
        hats = [(j, m*(1-b)), (j+1, m*b)]
        for l, x in hats:
            unit[l] += x
        grid.append((r, hats))
    blocks = [[[0.]*7 for _ in K] for _ in range(15)]
    for i, (r, h) in enumerate(grid):
        for k in range(i+1):
            s, g = grid[k]
            prev = pi
            for t, block in enumerate(blocks):
                q = .2*(t+1)
                c = (q*q-r*r-s*s)/(2*r*s)
                now = acos(min(1., max(-1., c)))
                if now < prev:
                    weight = (prev-now)/pi * (.5 if i == k else 1.)
                    for l, x in h:
                        for j, y in g:
                            block[l][j] += weight*x*y
                if now == 0.:
                    break
                prev = now
    return unit, [[[F(b[i][j]+b[j][i]) for j in K] for i in K] for b in blocks]


def profile(params, unit):
    if len(params) != 25:
        raise ValueError("Expected 25 weights per radial profile")
    def value(r):
        z = params[-1]+fsum(params[16+i]*tanh(params[i]*r+params[8+i]) for i in range(8))
        z = max(-50., z)
        return max(0., z)+log1p(exp(-abs(z)))
    v = [value(i*.4) for i in K]
    norm = fsum(x*y for x, y in zip(v, unit))
    return tuple(F(x/norm) for x in v)


def _bilinear(c, a, b):
    return sum(a[i]*c[i][j]*b[j] for i in K for j in K)


@dataclass(frozen=True)
class Shape:
    """Assignment to one hadron in the fixed seven-knot plan."""
    hadron: str
    joint: str
    knots: tuple

    def __post_init__(self):
        if self.hadron not in ("p", "Cu") or not isinstance(self.joint, str) or not self.joint.strip():
            raise ValueError("Expected hadron and assignment")
        if (type(self.knots) is not tuple or len(self.knots) != 7
                or any(type(x) is not F or x < 0 for x in self.knots)):
            raise ValueError("Expected seven nonnegative rational coefficients")


def prediction(rows, operator, norms, proton, copper):
    unit, matrices = operator
    if (proton.hadron, copper.hadron) != ("p", "Cu") or proton.joint != copper.joint:
        raise ValueError("Expected proton and copper of the same assignment")
    proton, copper = proton.knots, copper.knots
    for v in (proton, copper):
        if abs(fsum(val*w for val, w in zip(v, unit))-1) > 1.e-12:
            raise ValueError("Not normalized on this grid")
    y = [_bilinear(c, proton, copper) for c in matrices]
    rates = tuple(F(norms[int(m)])*F(s)*y[int(t)] for m, t, _, _, _, s in rows)
    pp = [_bilinear(c, proton, proton) for c in matrices[:8]]
    return rates, [sum(pp[:j])/sum(pp) for j in range(1, 8)]


def cost(rows, pred):
    return fsum(((float(p)-d)/sig)**2 for p, (_, _, _, d, sig, _) in zip(pred, rows))


def gaussian(rows, width=1.94665):
    def block(t):
        return exp(-(.2*t)**2/width)-exp(-(.2*(t+1))**2/width)
    base = [s*block(t) for _, t, _, _, _, s in rows]
    top, bottom = [0.]*5, [0.]*5
    for y, (m, _, _, d, sig, _) in zip(base, rows):
        top[int(m)] += d*y/sig**2
        bottom[int(m)] += (y/sig)**2
    rates = [y*top[int(m)]/bottom[int(m)] for y, (m, *_) in zip(base, rows)]
    def fraction(share):
        w = 2*share*width
        return [expm1(-(.2*j)**2/w)/expm1(-1.6**2/w) for j in range(1, 8)]
    return rates, fraction(1/3), fraction(1/2)


def replay(subdivisions=40):
    rows = _read("e605_bins.csv", BINS)
    theta, tied = _read("n1_weights.csv", WEIGHTS)
    if tied[5:30] != tied[30:]:
        raise ValueError("Inconsistent common profile")
    unit, matrices = plan(subdivisions)
    p, cu = profile(theta[5:30], unit), profile(theta[30:], unit)
    def assign(name, x, y):
        return prediction(rows, (unit, matrices), theta[:5],
                          Shape("p", name, x), Shape("Cu", name, y))
    common = profile(tied[5:30], unit)
    third, c = prediction(rows, (unit, matrices), tied[:5],
                          Shape("p", "T", common), Shape("Cu", "T", common))
    first, a = assign("A", p, cu)
    second, b = assign("B", cu, p)
    if first != second or len(first) != 64:
        raise ArithmeticError("Exchange failed on the finite operator")
    scope = Scope("E605 pCu", "independent profiles", "tree, radial grid", "2 pi k dk",
                  "64 rates in pb/GeV^2", "reduced pp below 1 GeV conditional on recoil below 1.6 GeV")
    family = Family("network", scope, (Case("A", first, a[4]), Case("B", second, b[4])))
    test = compare([family], error="0.01")["union"]["lookup"]
    rates, g, h = gaussian(rows)
    pp = {}
    for key, shape in (("A", p), ("B", cu), ("T", common)):
        masses = [_bilinear(m, shape, shape) for m in matrices[:8]]
        total, top = sum(masses), sum(masses[:5])
        pp[key] = dict(P_1=float(top), P_1_6=float(total), R_1=float(top/total))
    cuts = []
    for j, (x, y, u, v) in enumerate(zip(g, h, a, b), 1):
        dg, dn = abs(x-y), float(abs(u-v))
        scale = (j/5)**2/1.94665
        dg_p = exp(-scale)-exp(-1.5*scale)
        pa, pb = float(u)*pp["A"]["P_1_6"], float(v)*pp["B"]["P_1_6"]
        dn_p = abs(pa-pb)
        cuts.append(dict(cut=j/5, A_P=pa, B_P=pb, Gaussian_P=dg_p, neural_P=dn_p,
                         margin_P=min(dg_p, dn_p)/2, gaussian_third=x, gaussian_half=y, A=float(u), B=float(v),
                         Gaussian=dg, neural=dn, margin=min(dg, dn)/2))
    return dict(step=.4/subdivisions, equal_bins=len(first), pp=pp,
                conditional_denominator_GeV=1.6,
                best_P={k: max(cuts, key=lambda row: row[k+"_P"])["cut"]
                        for k in ("Gaussian", "neural", "margin")},
                chi2_gaussian=cost(rows, rates), chi2_neural=cost(rows, first),
                chi2_tied=cost(rows, third), tied_at_one=float(c[4]),
                network_lookup_at_001=test["status"], lower_bound=float(test["lower_bound"]),
                network_minimum_error=test["minimum_error"], cuts=cuts,
                best={k: max(cuts, key=lambda row: row[k])["cut"]
                      for k in ("Gaussian", "neural", "margin")},
                separates_at_002=[row["cut"] for row in cuts if row["margin"] > .02],
                predictions=[dict(gaussian=x, neural=float(y), tied=float(t),
                                  mass=int(row[0]), observed=row[3], weight_error=row[4],
                                  residual=(float(y)-row[3])/row[4],
                                  tied_residual=(float(t)-row[3])/row[4])
                             for x, y, t, row in zip(rates, first, third, rows)])
