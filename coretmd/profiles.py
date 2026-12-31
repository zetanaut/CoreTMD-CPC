"""Finite comparisons of published shapes, without a fit or a cross section."""
from csv import DictReader
from math import cosh, hypot, isfinite, log, sqrt, tanh
from pathlib import Path
from statistics import median, stdev

DATA = Path(__file__).with_name("data")
NODES = (0.1, 0.2, 0.4)


def shape_bound(required):
    """Lower bound for any log-concave shape at x = 0.1, 0.2, 0.4.

    A common positive normalization of the three targets cancels.
    A zero bound is inconclusive. This does not optimize a trial family.
    """
    if len(required) != 3 or not all(isfinite(h) and h > 0 for h in required):
        raise ValueError("Use three positive finite targets")
    a, b, c = map(log, required)
    gap = (2*(a-b) + (c-b))/3
    return max(0.0, tanh(gap/2))


def read(name):
    with (DATA / name).open(encoding="ascii", newline="") as source:
        return list(DictReader(source))


def error(u, d, b):
    # Reciprocal profiles give the same relative minimax error.
    a, c = cosh(b*u), cosh(b*d)
    return abs(a-c)/(a+c)


def sharing_reports():
    nodes = read("art_nodes.csv")
    result = {}
    for row in read("art_means.csv"):
        name = row["sample"]
        points = {int(p["member"]): (float(p["up"]), float(p["down"]))
                  for p in nodes if p["sample"] == name}
        u, d = points.pop(0)
        u1, u2, d1, d2 = (float(row[k]) for k in ("u1", "u2", "d1", "d2"))
        if max(abs(u-(.9*u1+.1*u2)), abs(d-(.9*d1+.1*d2))) > 1e-12:
            raise ValueError("Mean and node tables disagree")
        result[name] = {
            "members": len(points),
            "median_by_b": {str(b): median(error(a, c, b) for a, c in points.values())
                            for b in (0.5, 1, 2)},
            "above_10_percent": sum(error(a, c, 1) > .10 for a, c in points.values()),
            "up_profile_larger": sum(abs(a) < abs(c) for a, c in points.values()),
            "equal_profiles": sum(abs(a) == abs(c) for a, c in points.values()),
            "row_zero": error(u, d, 1),
            "down_minus_up_terms": [.9*(d1-u1), .1*(d2-u2)],
            "row_zero_with_d2_equal_u2": error(u, .9*d1+.1*u2, 1),
        }
    return result


def ordered_terms(b=4.0):
    """Equation (27) for the two pairs with common PDF, B_NP and scale."""
    result = []
    for row in read("art_pairs.csv"):
        limit, dc0, dc1, u1, u2, v1, v2 = (
            float(row[k]) for k in ("limit", "dc0", "dc1", "u1", "u2", "v1", "v2"))
        star = b/sqrt(1+(b/limit)**2)
        delta = -2*b*star*(dc0+dc1*log(star/limit))
        h = [x**(-delta)/cosh(b*((1-x)*u1+x*u2)) for x in NODES]
        ratios = [1/(target*cosh(b*((1-x)*v1+x*v2))) for x, target in zip(NODES, h)]
        lo, hi = min(ratios), max(ratios)
        result.append(dict(first=int(row["first"]), second=int(row["second"]),
                           shift=delta, required=h, lower_bound=shape_bound(h),
                           fixed_shape_error=(hi-lo)/(hi+lo)))
    return result


def kernel_contrast():
    """Evaluate each curve at all radii before computing sample deviations."""
    radii = (2.1, 2.5, 2.9)
    weights = (-.54, 1, -.46)
    curves = [[float(p["coefficient"])*b*b for b in radii]
              for p in read("map_curves.csv")]
    contrasts = [sum(w*k for w, k in zip(weights, row)) for row in curves]
    deviations = [stdev(column) for column in zip(*curves)]
    return dict(members=len(curves), radii=radii, weights=weights, sd=deviations,
                max_abs_contrast=max(map(abs, contrasts)), joint_sd=stdev(contrasts),
                independent_sd=hypot(*(w*s for w, s in zip(weights, deviations))))


def published_profiles():
    return dict(ART23=sharing_reports(), free_normalization=ordered_terms(),
                MAP22=kernel_contrast())
