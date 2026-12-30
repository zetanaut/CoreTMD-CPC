"""Recheck the archived profile weights or repeat the separate and common network fits."""
from argparse import ArgumentParser
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parents[1] / "coretmd" / "data"
KNOTS = np.arange(0., 2.41, .4)


def operator():
    # Keep the training quadrature and order of contraction.
    radii = (np.arange(400)+.5)*.01
    weights = 2*np.pi*radii*.01
    a, b = radii[:, None], radii[None, :]
    edges = .2*np.arange(16)

    def angle(q):
        return np.arccos(np.clip((q*q-a**2-b**2)/(2*a*b), -1., 1.))

    kernel = np.stack([(angle(lo)-angle(hi))/np.pi for lo, hi in zip(edges, edges[1:])])
    dense = np.clip(kernel, 0., None)*weights[:, None]*weights[None, :]
    basis = np.stack([np.interp(radii, KNOTS, v, right=0.) for v in np.eye(len(KNOTS))])
    return basis @ weights, np.einsum("ai,tij,bj->tab", basis, dense, basis)


def profile(theta):
    a, bias, out = theta[:8, None], theta[8:16], theta[16:24]
    raw = np.tanh(KNOTS[:, None] @ a.T + bias) @ out + theta[-1]
    return np.logaddexp(0., np.maximum(raw, -50.))


def start(seed, widths):
    from scipy.optimize import least_squares
    rng = np.random.default_rng(seed)
    blocks = [np.full(5, 1.6)]
    for width in widths:
        target = np.exp(-KNOTS**2/width)
        result = least_squares(lambda x: profile(x)-target, .5*rng.normal(size=25), max_nfev=400)
        blocks.append(result.x)
    return np.concatenate(blocks)


def train(residual, starts):
    from scipy.optimize import least_squares
    lower = np.r_[np.zeros(5), np.full(len(starts[0])-5, -np.inf)]

    def fit(x, limit):
        return least_squares(residual, np.maximum(x, lower), bounds=(lower, np.inf),
                             x_scale="jac", xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=limit)

    best = min((fit(x, 150) for x in starts), key=lambda result: result.cost)
    return fit(best.x, 1500).x


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--train", type=Path, help="new output CSV for fresh fits")
    args = parser.parse_args()
    mass, bin_id, _, data, sigma, scale = np.loadtxt(DATA / "e605_bins.csv", delimiter=",").T
    unit, kernel = operator()

    def normalized(x):
        curve = profile(x).reshape(1, -1)
        return (curve/(curve @ unit)[:, None])[0]

    def residual(x):
        first = normalized(x[5:30])
        second = first if len(x) == 30 else normalized(x[30:])
        pred = scale*((kernel @ second) @ first)[bin_id.astype(int)]
        return (x[:5][mass.astype(int)]*pred-data)/sigma

    stored = np.loadtxt(DATA / "n1_weights.csv", delimiter=",")
    np.testing.assert_array_equal(stored[1, 5:30], stored[1, 30:])
    scores = [sum(residual(x)**2) for x in stored]
    np.testing.assert_allclose(scores, [38.70521, 58.85645], rtol=0, atol=1.e-5)
    print("Stored separate and common scores", *scores)
    if args.train:
        if args.train.exists():
            parser.error("Choose a new output filename")
        starts = [start(s, widths) for s in range(3)
                  for widths in ((.8, 1.2), (1., 1.), (.5, 1.5))]
        pair = train(residual, starts)
        common = train(residual, [v[:30] for v in starts])
        new = np.stack([pair, np.r_[common, common[5:]]])
        with args.train.open("x") as stream:
            np.savetxt(stream, new, delimiter=",")
        print("New separate and common scores", *(sum(residual(x)**2) for x in new))
        print("Changed parameter count:", np.count_nonzero(new != stored))
        print("Maximum absolute parameter difference:", np.max(abs(new-stored)))


if __name__ == "__main__":
    main()
