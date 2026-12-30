"""Reproduce the structural examples with Python 3.9+ and CoreTMD 0.4.0rc2.

All finite counts refer to the explicitly named grids. Floating-point
sensitivity and evolution are reported separately. The article proves the universal claims.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, log, log1p, pi, sqrt
import json

from coretmd import Affine, solve_mixed
from coretmd import Case, Family, Scope, catalogue, compare, refine, two_scales


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def records():
    states = {str(i): (f, a) for i, (f, a, _) in enumerate(
              product((0, 1, 2), (Q(1, 2), 1), (0, 1)))}
    fixed = {i: row for i, row in states.items() if row[1] == 1}
    full, restricted = two_scales(states), two_scales(fixed)
    short = refine({"low": {i: f for i, (f, a) in states.items()}}, {})
    sizes = [r["counts"]["low"][1] for r in (full, restricted, short)]
    check(sizes == [5, 3, 3], "record counts")
    for left, right, ids, injective in [(restricted, full, fixed, True),
                                        (full, short, states, False)]:
        mapping = {(left["classes"]["low"][i], right["classes"]["low"][i])
                   for i in ids}
        check(len({x for x, _ in mapping}) == len(mapping), "well-defined projection")
        check((len({y for _, y in mapping}) == len(mapping)) == injective, "injection")
    # Now the previously unused index must match a partner's PDF member.
    low, high, expected = {}, {}, {}
    for i, (f, a, n) in enumerate(product((0, 1, 2), (Q(1, 2), 1), (0, 1))):
        answers = tuple(a*f if n == h else "inadmissible" for h in range(2))
        low[str(i)] = (f, answers)
        high[str(i)] = (a*f, answers)
        expected[str(i)] = (f, a*f, n)
    edges = {}
    for name, p, q, back in (("up", "low", "high", "down"), ("down", "high", "low", "up")):
        edges[name] = dict(source=p, target=q, map={i: i for i in states}, inverse=back)
    enriched = refine({"low": low, "high": high}, edges)
    check(enriched["counts"] == {"low": [10, 10], "high": [8, 10]}, "member classes")
    for labels in enriched["classes"].values():
        for i, j in product(states, repeat=2):
            check((labels[i] == labels[j]) == (expected[i] == expected[j]), "reuse classes")
    check(low["0"] != low["1"] and expected["0"][0] == expected["1"][0] == 0,
          "zero is not inadmissible")
    return dict(records=sizes, assignments=[len(states), len(fixed), len(states)],
                with_members=enriched["counts"])


def nearby():
    scope = Scope("pions", "one node", "reduced", "fixed proton rows", "B", "N")
    points = (Case("left", Q("27.7"), "20.2"), Case("new", Q("27.175"), "21.4"))
    family = Family("sample", scope, points)
    plain = compare([family])["union"]["lookup"]
    stable = compare([family], lipschitz=(1, lambda a,b: abs(a-b)))["union"]["lookup"]
    check(plain["status"] == "unresolved", "a sample is incomplete")
    check(stable["lower_bound"] == Q(27, 80), "unequal observations")
    return dict(exact=plain["status"], slope_one=stable["lower_bound"])


def joint():
    # Use one shared identifier, then deliberately forget it.
    n = {"a": 3, "b": 5}
    denominator = {"a": 6, "b": 10}
    check(n.keys() == denominator.keys(), "missing rate")
    joined = {k: Q(n[k], denominator[k]) for k in n}
    outer = {Q(a, b) for a, b in product(n.values(), denominator.values())}
    spurious = sorted(outer - set(joined.values()))
    check(set(joined.values()) == {Q(1, 2)}, "joint ratio")
    check(spurious == [Q(3, 10), Q(5, 6)], "independent rates")
    return dict(members=joined, spurious=spurious)


def contractions(d):
    f, u, s = d
    return 9*f + 5*u + 2*s, 13*f + 5*u + 2*s


def observe(state):
    r, p, q, d = state
    l0, l1 = contractions(d)
    if min(r, p, q, l0, l1) <= 0:
        raise ValueError("Outside the stated contraction domain")
    return (r*r, r*p*q, p*p*q*q, q*r*l0, q*p*l1)


def shift(state, scale):
    """scale is 4**delta. Inputs are integers or Fractions."""
    if scale <= 0:
        raise ValueError("Nonpositive shift factor")
    r, p, q, d = state
    f, u, s = d
    nu = (Q(1, scale) - 1)*contractions(d)[0]
    return r, Q(p, scale), q*scale, (f-nu/4, u+13*nu/20, s)


def ratio(state):
    a, b = contractions(state[3])
    return Q(b, a)


def null_shift(state):
    # Test the tie while keeping the two contractions fixed.
    r, p, q, (f, u, s) = state
    return r, p, q, (f, u+Q(2, 10), s-Q(5, 10))


def kernel():
    a = (1, 1, 1, (2, 1, 1))
    factor = Q(25, 24)
    b = shift(a, factor)
    check(b == (1, Q(24, 25), factor, (Q(9, 4), Q(7, 20), 1)), "pion shift")
    check(observe(a) == observe(b) == (1, 1, 1, 25, 33), "same five readings")
    # Perturbations and the point with equal contractions are actual inputs.
    states = {"a": a, "a2": null_shift(a), "b": b, "b2": null_shift(b),
              "outside": (1, 1, 1, (0, 1, 0))}
    predicates = {"positive": lambda s: min(contractions(s[3])) > 0,
                  "window": lambda s: 1 < ratio(s) < 2,
                  "tie": lambda s: s[3][1] == s[3][2]}
    coverage = "Only the five listed witnesses and indicated subsets"
    scope = Scope("resolved pion example", "one radius", "reduced",
                  "shared proton", "three DY and two SIDIS", "4^K")
    reports, families = {}, []
    for tag in ("a", "b"):
        ids = [tag, tag+"2"]
        reports[tag] = catalogue(states, ids, predicates, coverage=coverage)
        check(set(reports[tag]["common"]) == {"window", "positive"}, "catalogue")
        rows = tuple(Case(k, observe(states[k]), states[k][2]) for k in ids)
        families.append(Family(tag, scope, rows, coverage=coverage))
    pooled = compare(families)["union"]["lookup"]
    check(pooled["minimum_error"] == Q(1, 48), "minimax error for q, not K")
    check(ratio(states["outside"]) == 1, "window is extra")
    # Recover q from the observation and the family's specified ratio.
    tested = 0
    for r, p, q, d, scale in product((Q(1, 2), Q(1), Q(3)),
                                     (Q(1), Q(3, 2)), (Q(1, 4), Q(1), Q(4)),
                                     ((2, 1, 1), (1, 0, 0), (0, 1, 0)),
                                     (Q(1, 3), Q(1), Q(25, 24), Q(6))):
        state = r, p, q, d
        moved = shift(state, scale)
        check(state == shift(moved, 1/scale), "round trip")
        check(observe(state) == observe(moved), "joint response")
        check(ratio(moved) == scale*ratio(state), "nuisance translation")
        y00, y01, _, z0, z1 = observe(state)
        check(moved[2] == y01*z0/(y00*z1)*ratio(moved), "kernel recovery")
        tested += 1
    return dict(scope=coverage, assignments=states, readings=observe(a),
                ratios=[ratio(a), ratio(b)], q=[a[2], b[2]],
                finite_q_error=pooled["minimum_error"], checks=tested,
                common={k: v["common"] for k, v in reports.items()},
                tie_violations={k: v["findings"]["tie"]["family_counterexample"]
                                for k, v in reports.items()})


def sign_counts():
    # Two flavors, three radii. This enumerates the conjugation-compatible signs.
    choices = tuple(product((-1, 1), repeat=6))
    fixed = [row for row in choices if row[:2] == (1, 1)]
    check((len(choices), len(fixed)) == (64, 16), "pairing symmetry")
    return dict(signs=len(choices), fixed_first_radius=len(fixed))


def transport_test():
    from coretmd import audit

    def convert(x, inverse=False):
        f, g, d, e = x
        u = (1+(f*d)**2)/(1+(g*e)**2)
        if inverse:
            u = 1/u
        return (u*f, g/u, d/u, u*e)

    def products(x):
        f, g, d, e = x
        return f*g, f*d, g*e, d*e

    left = {str(d): tuple(map(Q, (1, 1, d, 1))) for d in (1, 2)}
    right = {i: convert(x) for i, x in left.items()}
    report = audit(left, right, convert, lambda x: convert(x, True), products, products,
                   left_coverage="finite pair", right_coverage="image pair")
    check(report["support"] == report["response"] == "verified", "joint map")
    nodes = {k: {i: x[0] for i, x in side.items()} for k, side in (("P", left), ("Q", right))}
    moves = {n: dict(source=p, target=q, inverse=back, map={i: i for i in left})
             for n, p, q, back in (("T", "P", "Q", "U"), ("U", "Q", "P", "T"))}
    result = refine(nodes, moves)
    check(result["counts"]["P"] == [1, 2] and right["2"][0] == Q(5, 2), "not tablewise")
    return dict(support=report["support"], response=report["response"], image=right,
                offending_route=result["witness"]["P"])


def summed_channels():
    # One flavor, two independent species, three fractions.
    # V = C = exchange, W = identity. The third proton column is redundant.
    p = [(2, 1), (3, 1), (5, 2)]
    d = [(1, 3), (2, 2)]
    def pair(a, b):
        return a[0]*b[1]+a[1]*b[0]
    y = [[pair(a, b) for b in p] for a in p]
    s = [[v[0]*a[0]+v[1]*a[1] for a in p] for v in d]
    left = Affine(y, [0]*3, [0]*3)
    x = []
    for col in s:
        point = Affine([[], [], []], col, [])
        sol = solve_mixed(left, point)
        check(sol.verify(left, point) and sol.status == "agree", "Y X = S")
        # The trace of the projector YG gives the rank, despite singular Y.
        rank = sum(y[j][k]*sol.G[k][j] for j in range(3) for k in range(3))
        check(rank == 2, "full species rank")
        x.append(sol.origin)
    a = [[sum(u*v for u, v in zip(row, col)) for col in x] for row in s]
    check(a == [[pair(i, j) for j in d] for i in d], "annihilation matrix")
    return dict(Y=y, S_transpose=s, X_transpose=x, A=a)


def charge_and_bins():
    def example(t):
        q = (3*t-1/t)/(2*(2*t-1/t))
        f = (33-25/q)/(4*t)
        u = f-2/(3*t-1/t)
        s = (33-(12*t+1)*f-(4/t+1)*u)/2
        check(min(q, f, u, s) > 0, "positive charge example")
        def pion(a, b, i):
            return (q if i == 0 else 1)*(((8+4*i)*t+1)*a+(4/t+1)*b+2*s)
        charges = tuple(pion(a,b,i) for a,b in ((f,u), (u,f)) for i in range(2))
        check(charges == (25, 33, 21, 25), "fixed charges")
        return (q, (1, 1, 1)+charges+(charges[0]*q,))
    first, second = [example(t) for t in (Q(1), Q(101,100))]
    check(first[0] != second[0], "kernel varies")
    # Bin weights 1 and 4. The last coordinate is at twice the SIDIS scale.
    # Swapping the blocks multiplies the new amplitudes by 2 and 1/2.
    def mix(a, b):
        return [x+4*y for x, y in zip(a,b)]
    before = mix(first[1], second[1])
    after = mix([4*y for y in second[1]], [x/4 for x in first[1]])
    check(before == after and first[1][-1] != second[1][-1], "common bin")
    return dict(q=[first[0],second[0]], bin=before)


def second_root(u, g, weights, center):
    # Rational binomial enclosures. The common normalization cancels.
    def enclosure(x, delta):
        t = x-1
        a = total = Q(1)
        for n in range(1, 97):
            a *= (delta-n+1)*t/n
            total += a
        tail = abs(t)**97/(1-abs(t))
        return total-tail, total+tail
    limits = []
    for sign in (-1,1):
        delta = Q(center)+sign*Q(1,10**7)
        bounds = [enclosure(x, delta) for x in u]
        lo = sum(w*y*b[int(w < 0)] for w,y,b in zip(weights,g,bounds))
        hi = sum(w*y*b[int(w > 0)] for w,y,b in zip(weights,g,bounds))
        check(hi < 0 if sign == -1 else lo > 0, "bracket sign")
        limits.append(delta)
    return limits


def flavor():
    weights = (1, -4, 6, -4, 1)
    readings = []
    centers = iter(("0.0824903","0.0185582","0.0045337"))
    for width in (Q(3,20), Q(3,40), Q(3,80)):
        u = [1+2*width*(i-2) for i in range(5)]
        for k in range(4):
            check(sum(w*x**k for w,x in zip(weights,u)) == 0, "fourth difference")
        g = [sum(x**k for k in range(4)) for x in u]
        # The constant term of a drops out for a common SIDIS scale.
        residual = sum(w*v*log(x) for w,v,x in zip(weights,g,u))
        kappa = abs(residual)/sqrt(sum(w*w for w in weights)*sum(v*v for v in g))
        readings.append(dict(half_span=float(width), kappa=kappa,
                             bracket=second_root(u, g, weights, next(centers))))
    check([format(r["kappa"],".2e") for r in readings] ==
          ["1.65e-04","2.41e-06","3.79e-08"], "flavor sensitivity")
    return readings


def simpson(fn, left, right, n=512):
    if n <= 0 or n % 2:
        raise ValueError("Use a positive even number of subintervals")
    step = (right-left)/n
    interior = sum((4 if j % 2 else 2)*fn(left+j*step) for j in range(1, n))
    return step*(fn(left)+interior+fn(right))/3


def reference(n=512):
    # Integration variable t=log(mu/M). The two routes use no common quadrature.
    mass, alpha = 91.1876, 0.118
    a0, d = 4*alpha/(3*pi), 23*alpha/(6*pi)
    lo, hi = log(5/mass), log(10/mass)

    def c(t):
        return a0/(1+d*t)

    def direct(start):
        # Analytic zeroth and first moments of a0 / (1 + d*t).
        diff = log1p(d*hi) - log1p(d*start)
        m0 = a0*diff/d
        m1 = a0*(hi-start-diff/d)/d
        return (1.5-2*hi)*m0 + 2*m1

    points = list(product((.1, .5), (0., .1))) + [(.25, .04)]
    errors = []
    for i in range(81):
        b = .05*exp(log(60)*i/80)
        star = b/sqrt(1+(b/.5)**2)
        start = log(2*exp(-.5772156649015329)/(star*mass))
        p10 = direct(start)
        p5 = simpson(lambda t: c(t)*(1.5-2*(lo-t)), start, lo, n)
        kin = -2*simpson(c, start, lo, n)
        step = simpson(lambda t: c(t)*(1.5-2*(hi-t)), lo, hi, n)
        for a, g in points:
            beta = a + g*log(2)
            at10 = exp(p10-b*b*(beta + g*(lo-start)))
            at5 = exp(p5-b*b*(a+g*(lo-start)))
            evolved = at5*exp((kin-g*b*b)*(hi-lo)+step)
            errors.append(abs(evolved-at10)/at10)
    worst = max(errors)
    check(len(errors) == 405 and worst < 1.e-8, "evolution paths")
    return dict(subintervals=n, comparisons=len(errors), max_relative_error=worst,
                transported_at_point_one=[a+.1*log(2) for a in (.1, .5)])


def common_affine(plans):
    """Find all common rows and intercepts, or a contradiction, for a finite list."""
    if not plans:
        raise ValueError("Expected at least one construction")
    width = len(plans[0].b)
    matrix, rhs = [], []
    for plan in plans:
        if len(plan.b) != width:
            raise ValueError("Observation dimension changed")
        for j, coefficient in enumerate(plan.m):
            matrix.append([v[j] for v in plan.B]+[0])
            rhs.append(coefficient)
        matrix.append(list(plan.b)+[1])
        rhs.append(plan.c)
    # Compare the image of the stacked linear map to the desired point.
    left = Affine(matrix, [0]*len(rhs), [0]*(width+1))
    point = Affine([[] for _ in rhs], rhs, [])
    result = solve_mixed(left, point)
    check(result.verify(left, point), "stacked certificate")
    return result


def gluing():
    # Two axes and their diagonal in a common prediction plane.
    a = Affine([[1], [0]], [0, 0], [0])
    b = Affine([[0], [1]], [0, 0], [0])
    c = Affine([[1], [1]], [0, 0], [1])
    rules = []
    for x, y in combinations((a, b, c), 2):
        sol = solve_mixed(x, y)
        check(sol.verify(x, y) and sol.status == "agree", "affine pair")
        rules.append([sol.dual, sol.intercept])
    all_three = common_affine([a, b, c])
    check(all_three.status == "empty", "no single affine extension")
    compatible = common_affine([a, b, Affine(c.B, c.b, [0])])
    check(compatible.status == "agree" and compatible.origin == (0, 0, 0), "common row")
    return dict(pairs=rules, joint_contradiction=all_three.dual, compatible=compatible.origin)


def run():
    return dict(transport_test=transport_test(), summed=summed_channels(), charge=charge_and_bins(),
                gluing=gluing(), records=records(), nearby=nearby(), joint=joint(), kernel=kernel(), signs=sign_counts(),
                flavor=flavor(), evolution=reference())


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, default=str))
