"""Exact comparisons of positive network profiles on the finite recoil operator."""
from fractions import Fraction as F
from math import comb, expm1, log, tanh
import json

from coretmd import Affine, solve_mixed
from coretmd import recoil as model

# Relative masses of the seven linear basis functions on the default grid.
# These are test inputs, not minima. Both legs are normalized separately.
TRIALS = (
    ((427354, 63586, 23604, 359622, 1, 1, 125832),
     (1, 356486, 270150, 303569, 69792, 1, 1)),
    ((344086, 1, 231979, 287849, 1, 1, 136083),
     (1, 389401, 286174, 288383, 36038, 1, 1)),
    ((5663, 2825, 5, 5, 5, 5, 1492), (5, 2597, 2298, 2716, 1555, 398, 431)),
    ((484656, 162286, 1, 97373, 148092, 47032, 60560),
     (1, 315735, 257201, 294804, 112711, 18814, 734)),
)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def encode(masses, unit):
    """Invert the seven-knot network once, then keep the weights on every grid."""
    wanted = [v/(sum(masses)*w) for v, w in zip(masses, unit)]
    slopes = [5.]*6 + [0., 0.]
    bias = [-5.*(.2+.4*k) for k in range(6)] + [0., 0.]
    matrix = [[F(tanh(5.*(.4*j)+b)) for b in bias[:6]]+[1] for j in range(7)]
    rhs = [F(log(expm1(z))) for z in wanted]
    check(min(rhs) > -50, "activation floor")
    left = Affine(matrix, [0]*7, [0]*7)
    point = Affine([[] for _ in rhs], rhs, [])
    cert = solve_mixed(left, point)
    check(cert.status == "agree" and cert.verify(left, point), "interpolation")
    x = list(map(float, cert.origin))
    params = slopes+bias+x[:-1]+[0., 0., x[-1]]
    got = model.profile(params, unit)
    check(max(abs(float(v)-w) for v, w in zip(got, wanted)) < 1.e-11, "network")
    return params


def normalized(params, unit):
    values = model.profile(params, unit)
    mass = sum(F(w)*v for w, v in zip(unit, values))
    check(min(values) > 0 and abs(mass-1) < F(1, 10**12), "positive normalized knots")
    return tuple(v/mass for v in values)


def controls(rows, rates):
    """Coefficients of W in the Bernstein basis of degree four."""
    ans = [F(0)]*5
    for (_, _, _, d, e, _), triplet in zip(rows, zip(*rates)):
        values = [(x-F(d))/F(e) for x in triplet]
        for j, x in enumerate(values):
            for k, y in enumerate(values):
                ans[j+k] += F(comb(2, j)*comb(2, k), comb(4, j+k))*x*y
    return ans


# Test vector in millionths, ordered by mass group and then by bin.
COUNTS = [
    [1207778, -780490, -11974, -1089421, 1027582, -498989, 382946, -138942, -283527, 162865],
    [2611862, -1463474, -144845, -2057843, 922025, -57153, -442539, 141, 938287, -501729, -109309],
    [1236001, -372506, -471009, -429748, 105980, 502443, -175907, -523735, 1048352, -1446694, 490112, 104843, -132972],
    [2140165, -867073, -1455192, 183909, -59918, 334065, 316587, -506677, -355107, 727934, -445720, 306238, -40642, -428918, 264635],
    [291090, 575287, -349854, -1511410, 1506643, -604263, 174751, -479834, 57589, 588454, -883989, 618741, -616091, 329327, -98463]
]


def common_bound(rows, matrices):
    """Check the common-profile lower bound with exact symmetric LDL pivots."""
    check(len(rows) == sum(map(len, COUNTS)), "certificate length")
    total = F(0)
    for mass, counts in enumerate(COUNTS):
        group = [row for row in rows if row[0] == mass]
        check(len(group) == len(counts), "certificate group")
        matrix = [[F(0)]*7 for _ in range(7)]
        for row, count in zip(group, counts):
            _, j, _, d, err, scale = row
            r = F(count, 10**6)
            total -= 2*r*F(d)/F(err)+r*r
            factor = r*F(scale)/F(err)
            for a in range(7):
                for b in range(7):
                    matrix[a][b] += factor*matrices[int(j)][a][b]
        check(matrix == list(map(list, zip(*matrix))), "matrix symmetry")
        lower = [[F(int(a == b)) for b in range(7)] for a in range(7)]
        pivots = []
        for a in range(7):
            for b in range(a+1):
                s = matrix[a][b]-sum(lower[a][k]*lower[b][k]*pivots[k] for k in range(b))
                if a == b:
                    check(s > 0, "nonpositive pivot")
                    pivots.append(s)
                else:
                    lower[a][b] = s/pivots[b]
    check(total > F(43231,1000), "common lower bound")
    return float(total)


# Shape of a positive reference spectrum. Its scale drops out on profiling.
CURVE = (100000000, 288029811, 439533971, 538809625, 580266972, 568282771,
         515229533, 437769139, 352714499, 273568772, 208218274, 158946713,
         123630117, 98295362, 78705611)


def pooled_bound(rows, matrices):
    """One common shape over all masses. Exact minor and positivity certificate."""
    t = {(int(m), int(j)): F(d)/F(e) for m,j,_,d,e,s in rows}
    scale = {(int(m), int(j)): F(s)/F(e) for m,j,_,d,e,s in rows}
    ref = 3
    check(len(t) == 64 and all((ref,j) in t for j in range(15)), "reference mass")
    groups = [[i for i in t if i[0] == m] for m in range(5)]
    p = {}
    for indices in groups:
        v = {i: scale[i]*CURVE[i[1]] for i in indices}
        norm = sum(x*t[i] for i,x in v.items())/sum(x*x for x in v.values())
        p.update({i: norm*x for i,x in v.items()})
    check(min(p.values()) > 0, "reference signs")
    # Each pair in a non-reference mass supplies a rectangular minor.
    B = {i: {} for i in t}
    for mass, indices in enumerate(groups):
        if mass == ref:
            continue
        norm = sum(p[i]**2 for i in indices)
        a = {i: p[i]*(t[i]-p[i]) for i in indices}
        w = {i: p[i]**2/norm for i in indices}
        check(sum(a.values()) == 0 and sum(w.values()) == 1, "projection")
        for k, i in enumerate(indices):
            for j in indices[k+1:]:
                I, J = (ref, i[1]), (ref, j[1])
                weight = a[i]*w[j]-a[j]*w[i]
                B[i][J] = B[J][i] = weight/(p[i]*p[J])
                B[j][I] = B[I][j] = -weight/(p[j]*p[I])
    radius = max(sum(map(abs,row.values())) for row in B.values())
    check(radius < 1 and all(B[j][i] == b for i in B for j,b in B[i].items()), "dominance")
    y = {i: p[i]-t[i]+sum(b*p[j] for j,b in B[i].items()) for i in t}
    check(not any(y[i] for i in t if i[0] != ref), "support")
    check(sum(p[i]*y[i] for i in t) == 0, "orthogonality")
    epsilon = F(1, 100000)
    y[ref, 0] += epsilon
    check(t[ref, 0] < 8, "first bin")
    h = [[sum(y[ref,j]*scale[ref,j]*M[k][l] for j,M in enumerate(matrices))
          for l in range(7)] for k in range(7)]
    check(h == list(map(list, zip(*h))), "symmetry")
    while h:
        check(h[0][0] > 0, "pooled pivot")
        h = [[x-u[0]*v/h[0][0] for x,v in zip(u[1:], h[0][1:])] for u in h[1:]]
    score = sum((p[i]-t[i])**2 for i in t)
    lower = score-32*epsilon
    check(F(57883,1000) < lower < 60, "pooled certificate")
    return dict(bound=float(lower), ref_score=float(score), radius=float(radius))


def stress():
    rows = model._read("e605_bins.csv", model.BINS)
    theta = model._read("n1_weights.csv", model.WEIGHTS)[0]
    out = {}
    for n in (40, 80, 160):
        op = model.plan(n)
        unit, matrices = op
        if n == 40:
            trials = [[encode(v, unit) for v in pair] for pair in TRIALS]
        a, b = [normalized(x, unit) for x in (theta[5:30], theta[30:])]

        def rates(g, h):
            return model.prediction(rows, op, theta[:5], model.Shape("p", "s", g),
                                    model.Shape("Cu", "s", h))[0]

        def targets(g):
            p = [model._bilinear(m, g, g) for m in matrices[:8]]
            return sum(p[:5]), sum(p[:5])/sum(p)

        base = rates(a, b)
        check(a[0] > b[0] and all(x > y for x, y in zip(targets(a), targets(b))), "base")
        def two_bins(shape):
            return model._bilinear(matrices[0],shape,shape)/model._bilinear(matrices[3],shape,shape)
        out[n] = dict(pp_ratio=float(two_bins(a)/two_bins(b)), common_lower=common_bound(rows, matrices),
                      pooled=pooled_bound(rows, matrices), pairs=[])
        for j, pair in enumerate(trials):
            g, h = [normalized(v, unit) for v in pair]
            end = rates(g, h)
            check(g[0] > h[0] and end == rates(h, g), "ordering and exchange")
            mixed = [(v+w)/2 for v, w in zip(rates(a, h), rates(g, b))]
            coeffs = controls(rows, (base, mixed, end))
            diff = [u-v for u, v in zip(targets(g), targets(h))]
            check(all(x < 0 if j < 2 else x > 0 for x in diff), "signed gaps")
            if j != 2:
                check(max(coeffs)-coeffs[0] < (F(8, 5) if j == 1 else F(3, 10)), "path excess")
            else:
                check(coeffs[-1]-coeffs[0] < 4 and diff[0] > F(42,100) and diff[1] > F(48,100),
                      "accepted exchange")
            def cuts(v):
                p = [model._bilinear(m, v, v) for m in matrices[:8]]
                return sum(p[:3]), sum(p[:4])/sum(p)
            selected = [abs(x-y) for x,y in zip(cuts(g), cuts(h))]
            if j == 1:
                check(max(selected) < (F(1, 10**7) if n == 40 else F(6, 10**5)), "selected cuts")
            out[n]['pairs'].append(dict(W=float(coeffs[-1]), coefficients=list(map(float, coeffs)),
                               upper_excess=float(max(coeffs)-coeffs[0]),
                               signed_gaps=list(map(float, diff)), cut_gaps=list(map(float, selected))))
    return out


if __name__ == "__main__":
    print(json.dumps(stress(), indent=2))
