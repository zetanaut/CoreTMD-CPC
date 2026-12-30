"""Optional multistart reconstruction of refits.json. Requires NumPy, SciPy and CoreTMD."""
import json
import numpy as np
from scipy.optimize import minimize
from coretmd import recoil as model
from regularity import KINDS, curve, plan


def projections(n):
    bases = {kind: np.array(plan(kind, n)[2]) for kind in KINDS}
    blocks = {kind: [] for kind in KINDS}
    r = (np.arange(6*n)+.5)*(.4/n)
    x, y = r[:, None], r[None, :]
    previous = 0.
    for q in .2*np.arange(1, 16):
        cumulative = np.arccos(np.clip((x*x+y*y-q*q)/(2*x*y), -1., 1.))/np.pi
        for kind, b in bases.items():
            a = b.T@(cumulative-previous)@b
            blocks[kind].append((a+a.T)/2)
        previous = cumulative
    return {k: np.array(v) for k, v in blocks.items()}


def fit(c, data, count, starts=24):
    mass, recoil = data[:, 0].astype(int), data[:, 1].astype(int)
    d, l = data[:, 3]/data[:, 4], data[:, 5]/data[:, 4]
    k = c.shape[1]

    def objective(w):
        x, y = w[:k], w[-k:]
        p = (x@c@y)[recoil]*l
        norms = np.bincount(mass, p*d)/np.bincount(mass, p*p)
        residual = p*norms[mass]-d
        # The derivatives in the profiled mass directions vanish.
        h = np.bincount(recoil, 2*residual*norms[mass]*l)
        g = np.einsum('i,ijk->jk', h, c)
        grad = np.r_[g@y, g@x] if count == 2 else g@(x+y)
        return (residual@residual)/100, grad/100

    a = np.kron(np.eye(count), np.ones((1, k)))
    rng = np.random.default_rng(50)
    solutions = []
    for i in range(starts):
        initial = rng.dirichlet(np.ones(k), size=count).ravel()
        opt = minimize(objective, initial, method="SLSQP", jac=True,
                       bounds=[(0., 1.)]*len(initial),
                       constraints={"type": "eq", "fun": lambda w: a@w-1, "jac": lambda w: a},
                       options=dict(maxiter=500, ftol=1.e-13))
        if opt.success and max(abs(a@opt.x-1)) < 1.e-9:
            w = np.maximum(opt.x.reshape(count, k), 0.)
            w /= w.sum(axis=1)[:, None]
            solutions.append((100*objective(w.ravel())[0], w, i))
    if not solutions:
        raise ArithmeticError("No converged feasible fit")
    score, w, index = min(solutions, key=lambda v: v[0])
    return dict(score=score, mixtures=w.tolist(), start=index, converged=len(solutions),
                within_1e_4=sum(1 for v in solutions if v[0]-score < 1.e-4),
                scores=[[i, s] for s, _, i in solutions])


def run():
    rows = np.array(model._read("e605_bins.csv", model.BINS))
    output = {}
    for n in (40, 80, 160):
        output[str(n)] = {}
        for kind, c in projections(n).items():
            pair = fit(c, rows, 2)
            common = fit(c, rows, 1)
            # Put the profile with larger central density first.
            norms = plan(kind, n)[1]
            pair["mixtures"].sort(key=lambda w: -curve(kind, w, norms, 0.))
            output[str(n)][kind] = {"separate": pair, "common": common}
    return output


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
