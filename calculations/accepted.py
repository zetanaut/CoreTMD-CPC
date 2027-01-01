"""Evaluate the E605 acceptance regions on a path between two fitted profiles.

Uses the data and the finite recoil operator in the companion archive.
The path is a separate family of profiles with a fixed list of normalizations.
"""
import json
from fractions import Fraction as F
from math import erfc, isqrt, sqrt
from coretmd import Case, Family, Region, Scope, compare
from coretmd import recoil as model
from stress import normalized


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def interval_test(subdivisions, budget=4):
    rows = model._read("e605_bins.csv", model.BINS)
    theta, _ = model._read("n1_weights.csv", model.WEIGHTS)
    operator = model.plan(subdivisions)
    unit, matrices = operator
    a = normalized(theta[5:30], unit)
    b = normalized(theta[30:], unit)
    check(all(sum(F(w)*v for w, v in zip(unit, x)) == 1 for x in (a, b)),
          "exact unit mass at both endpoints")
    check(a[0] > b[0], "orientation at zero")
    data = [(F(row[3]), F(row[4])) for row in rows]

    def mix(t):
        return tuple((1-t)*x+t*y for x, y in zip(a, b))

    def direct(t):
        # Separate role tags for the two hadrons, with a common assignment.
        rates, pp = model.prediction(rows, operator, theta[:5],
                                     model.Shape("p", str(t), mix(t)),
                                     model.Shape("Cu", str(t), mix(1-t)))
        return rates, pp[4]

    def score(y):
        return sum(((v-d)/e)**2 for v, (d, e) in zip(y, data))

    # Bin probabilities for pure and mixed pairs, before normalization.
    aa, ab, bb = (tuple(model._bilinear(m, g, h) for m in matrices)
                  for g, h in ((a, a), (a, b), (b, b)))
    ratios = [sum(pair[:5])/sum(pair[:8]) for pair in (aa, ab, bb)]
    check(ratios[0] > ratios[1] > ratios[2], "ordered controls")
    check(all(sum(pair[:8]) > 0 for pair in (aa, ab, bb)), "positive denominators")
    y0, first = direct(F(0))
    delta = tuple(F(theta[int(m)])*F(s)*(aa[int(j)]+bb[int(j)]-2*ab[int(j)])
                  for m, j, _, _, _, s in rows)
    linear = sum((v-d)*h/e**2 for v, h, (d, e) in zip(y0, delta, data))
    quadratic = sum((h/e)**2 for h, (_, e) in zip(delta, data))
    baseline = score(y0)
    check(linear > 0 and quadratic > 0, "increasing score in t(1-t)")
    check(0 < budget < linear/2 + quadratic/16, "two-interval regime")

    def response(t):
        return tuple(x+t*(1-t)*h for x, h in zip(y0, delta))

    def target(t):
        masses = [(1-t)**2*x+2*t*(1-t)*y+t*t*z for x, y, z in zip(aa, ab, bb)]
        return sum(masses[:5])/sum(masses[:8])

    # Bracket the continuous cutoff with rational endpoints.
    lo, hi = F(0), F(1, 2)
    for _ in range(52):
        m = (lo+hi)/2
        tau = m*(1-m)
        if 2*linear*tau+quadratic*tau**2 <= budget:
            lo = m
        else:
            hi = m
    check(score(response(lo)) <= baseline+budget < score(response(hi)), "cutoff")
    u = budget/(float(linear)+sqrt(float(linear**2+quadratic*budget)))
    check(abs((1-sqrt(1-4*u))/2-float(lo)) < 1e-13, "closed form")
    check(first == target(0), "endpoint")
    for t in (F(1, 2), F(1, 100), lo, 1-lo, F(1)):
        check(direct(t) == (response(t), target(t)), "independent contraction")
    # An exact finite Region test. Coverage refers only to the indicated grid.
    scope = Scope("pCu to pp", "E605 fixed inputs", "radial grid "+str(subdivisions),
                  "common coefficients", "64 rates", "R(1)")
    families = []
    for name, grid in (("A", range(51)), ("B", range(50, 101))):
        cases = tuple(Case(str(i), response(F(i, 100)), target(F(i, 100))) for i in grid)
        families.append(Family(name, scope, cases, coverage="all points on this half-grid"))
    region = Region("diagnostic objective window", lambda y: score(y) <= baseline+budget)
    report = compare(families, region=region)
    check(report["union"]["lookup"]["status"] == "refuted", "pooled lookup")
    accepted, continuous = {}, {}
    for name, left, right in (("A", 0, lo), ("B", 1-lo, 1)):
        block = report["families"][name]
        check(block["lookup"]["minimum_error"] == 0, "within-branch recovery")
        accepted[name] = [int(r["case"]) for r in report["relation"]
                          if r["family"] == name and r["in_region"]]
        check([int(r["case"]) for r in block["region"]["endpoints"]]
              == [max(accepted[name]), min(accepted[name])], "finite report")
        continuous[name] = [float(target(right)), float(target(left))]
    check(continuous["B"][1] < continuous["A"][0], "gap")
    # On the accepted intervals, both quantities reach their minimum
    # at the inner endpoints. Use hi for conservative rational bounds.
    min_sq = (1-2*hi)**2 * quadratic
    min_gap = target(hi)-target(1-hi)
    check(min_sq > F("52.35")**2, "weighted local sensitivity")
    check(min_gap > F("0.03572"), "two-branch separation")
    # Unconditional probability below 1 GeV. The ab control is larger
    # than BOTH endpoint controls. Bound ranges and matched gaps separately.
    a1, cross, b1 = [sum(col[:5]) for col in (aa, ab, bb)]
    def raw(t):
        return (1-t)**2*a1 + 2*t*(1-t)*cross + t*t*b1

    check(cross > a1 > b1, "unconditional controls")
    turn = (cross-a1)/(2*cross-a1-b1)
    check(hi < turn < 1-hi, "excluded stationary point")
    check(raw(1-hi) < a1, "unconditional ranges")
    paired = (1-2*hi)*(a1-b1)
    check(raw(hi)-raw(1-hi) == paired > 0, "matched gap")
    unconditional = dict(controls=list(map(float, (a1, cross, b1))), turn=float(turn),
                         A=[float(a1), float(raw(lo))], B=[float(b1), float(raw(1-lo))],
                         range_gap=float(a1-raw(1-hi)), matched_gap=float(paired))
    # Unequal responses from the accepted path. Round the distance
    # upward to preserve a conservative lower bound using exact arithmetic.
    def distance(x, y):
        d2 = sum(((v-w)/e)**2 for v, w, (_, e) in zip(x, y, data))
        n = isqrt(int(d2*10**12))
        return F(n + int(n*n < d2*10**12), 10**6)

    trial = F(99, 100)
    raw_gap = abs(raw(0)-raw(trial))
    # This upper comparison needs the actual distance, before rounding.
    check((100*raw_gap)**2 < (trial*(1-trial))**2*quadratic, "nearby cumulative probability")
    unconditional["nearby_gap"] = float(raw_gap)
    pair = (Case("A", y0, target(0)), Case("trial", response(trial), target(trial)))
    sample = Family("two different spectra", scope, pair)
    bound = compare([sample], lipschitz=(F(1, 100), distance))["union"]["lookup"]
    dist = distance(y0, response(trial))
    gap = abs(target(0)-target(trial))
    check(dist > 0 and score(response(trial)) <= baseline+budget, "nearby response")
    check(bound["lower_bound"] == (gap-dist/100)/2 > F(16, 1000), "slope comparison")
    # Equal covariance and two Gaussian means. Use the unrounded distance
    # for the overlap integral, independently of the slope calculation.
    def gaussian_pair(t):
        d2 = sum(((v-w)/e)**2 for v, w, (_, e) in zip(y0, response(t), data))
        check(d2 == (t*(1-t))**2 * quadratic, "whitened distance identity")
        d = sqrt(float(d2))
        delta_r = float(abs(target(0)-target(t)))
        overlap = erfc(d / sqrt(8))
        return dict(t=float(t), distance=d, gap_R=delta_r, overlap=overlap,
                    lower_bound_R=delta_r*overlap/2)

    gaussian = dict(nearby=gaussian_pair(trial), endpoints=gaussian_pair(F(1)))
    return dict(gaussian=gaussian, unconditional=unconditional, nearby=[float(dist), float(gap), float(bound["lower_bound"])],
                subdivisions=subdivisions, budget=budget, base=float(baseline),
                singular_at_cut=sqrt(float(min_sq)), branch_gap=float(min_gap),
                linear=float(linear), quadratic=float(quadratic),
                controls=list(map(float, ratios)), cutoff=float(lo),
                cutoff_bracket_width=float(hi-lo), ranges=continuous,
                hundredth_grid=accepted)


if __name__ == "__main__":
    print(json.dumps([interval_test(n) for n in (40, 80, 160)], indent=2))
