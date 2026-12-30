"""Replay positive profile fits using only the standard library and archived inputs."""
import json
from fractions import Fraction as F
from math import acos, comb, exp, fsum, pi
from pathlib import Path

from coretmd import recoil as model

KINDS = ("free", "edge", "decreasing", "flat", "square", "cube", "exponential")
SCALES = (.8, 1.2, 1.6, 2., 2.4)
WIDTHS = (.2, .4, .8, 1.6, 3.2)


def basis(kind, r):
    """Unnormalized nonnegative generators, radii in GeV, truncated at 2.4."""
    if kind in ("square", "cube"):
        power = 2 if kind == "square" else 3
        return [max(1-(r/x)**2, 0.)**power for x in SCALES]
    if kind == "exponential":
        return [exp(-r*r/x)*max(1-(r/2.4)**2, 0.)**2 for x in WIDTHS]
    hats = [max(0., 1-abs(r/.4-i)) for i in range(7)]
    if kind == "free":
        return hats
    if kind == "edge":
        return hats[:6]
    if kind in ("decreasing", "flat"):
        return [sum(hats[:i]) for i in range(2 if kind == "flat" else 1, 7)]
    raise ValueError(kind)


def plan(kind, n):
    dr = .4/n
    radii = [(i+.5)*dr for i in range(6*n)]
    rows = [[2*pi*r*dr*x for x in basis(kind, r)] for r in radii]
    norms = [fsum(c) for c in zip(*rows)]
    return radii, norms, [[v/w for v, w in zip(row, norms)] for row in rows]


def curve(kind, mixture, norms, r):
    return sum(w*v/u for w, v, u in zip(mixture, basis(kind, r), norms))


def probabilities(radii, profiles):
    """Symmetric bin matrices on one basis, rationalized once for all mixtures."""
    pairs = [(u,v) for k,u in enumerate(profiles) for v in profiles[:k+1]]
    out = [[0.]*15 for _ in pairs]
    for i, r in enumerate(radii):
        for j in range(i+1):
            s = radii[j]
            masses = [(u[i]*v[j]+u[j]*v[i])*(.5 if i == j else 1.) for u, v in pairs]
            prev = pi
            for t in range(15):
                q = .2*(t+1)
                now = acos(min(1., max(-1., (q*q-r*r-s*s)/(2*r*s))))
                if now < prev:
                    angle = (prev-now)/pi
                    for row, mass in zip(out, masses):
                        row[t] += angle*mass
                if now == 0.:
                    break
                prev = now
    return [tuple(map(F, row)) for row in out]


def norms_and_score(rows, c):
    numerator, denominator = [F(0)]*5, [F(0)]*5
    for m, j, d, s in rows:
        p = c[j]*s
        numerator[m] += d*p
        denominator[m] += p*p
    norms = [a/b for a, b in zip(numerator, denominator)]
    cost = sum((c[j]*s*norms[m]-d)**2 for m, j, d, s in rows)
    return norms, cost


def path_bound(rows, ab, az, bz, zz, norms, tied):
    """Bound the objective on a simultaneous straight interpolation of
    the two profiles and mass normalizations to the fitted common solution.
    """
    controls = [[] for _ in range(4)]
    for m, j, d, s in rows:
        x, y = norms[m], tied[m]
        a, b, c = ab[j], (az[j]+bz[j])/2, zz[j]
        for col, v in zip(controls, (x*a, (y*a+2*x*b)/3, (2*y*b+x*c)/3, y*c)):
            col.append(s*v-d)

    # The degree-six Bernstein coefficients of the objective follow
    # from products of degree-three Bernstein polynomials.
    coefficients = [F(0)]*7
    for i, u in enumerate(controls):
        for j, v in enumerate(controls):
            scale = F(comb(3, i)*comb(3, j), comb(6, i+j))
            coefficients[i+j] += scale*sum(x*y for x, y in zip(u, v))

    def bound(values, depth):
        if depth == 0:
            return max(values)
        left, right = [], []
        while values:
            left.append(values[0])
            right.append(values[-1])
            values = [(x+y)/2 for x, y in zip(values, values[1:])]
        return max(bound(left, depth-1), bound(right[::-1], depth-1))

    return bound(coefficients, 4)


def report():
    stored = json.loads(Path(__file__).with_name("refits.json").read_text(encoding="utf-8"))
    rows = [(int(m), int(j), F(d)/F(e), F(s)/F(e)) for m, j, _, d, e, s in
            model._read("e605_bins.csv", model.BINS)]
    result = {}
    for kind in KINDS:
        fit = stored["40"][kind]
        r, u, hats = plan(kind, 40)
        profiles = []
        for w in fit["separate"]["mixtures"] + fit["common"]["mixtures"]:
            if len(w) != len(u) or min(w) < 0 or abs(sum(w)-1) > 1e-12:
                raise ArithmeticError("Invalid mixture")
            weights = list(map(F, w))
            profiles.append(tuple(v/sum(weights) for v in weights))
        # A generator pair already includes both radial orders.
        table = probabilities(r, list(zip(*hats)))
        def contract(x, y):
            coeff = [x[j]*y[k] if j == k else x[j]*y[k]+x[k]*y[j]
                     for j in range(len(x)) for k in range(j+1)]
            return [sum(v*w for v,w in zip(row, coeff)) for row in zip(*table)]
        a, b, z = profiles
        aa, ab, bb, az, bz, zz = [contract(x,y) for x,y in
                                  ((a,a),(a,b),(b,b),(a,z),(b,z),(z,z))]
        norms, cost = norms_and_score(rows, ab)
        tied, common = norms_and_score(rows, zz)
        for score, label in [(cost, "separate"), (common, "common")]:
            if abs(float(score)-fit[label]["score"]) > 1.e-7:
                raise ArithmeticError((kind, label))
        p = [sum(v[:5]) for v in (aa, bb, zz)]
        t = [x/sum(v[:8]) for x, v in zip(p, (aa, bb, zz))]
        excess = None
        if kind in ('cube', 'exponential'):
            excess = path_bound(rows, ab, az, bz, zz, norms, tied)-cost
            # The common fit lies on the path. Compare before rounding.
            lower, upper, cap = {
                "cube": (F("2.03600"), F("2.03602"), F("2.110")),
                "exponential": (F("0.70974047"), F("0.70974049"), F("0.709741")),
            }[kind]
            if not lower < common-cost < upper or not common-cost <= excess < cap:
                raise ArithmeticError((kind, "Common endpoint or full-path bound"))
        result[kind] = dict(score=float(cost), tied=float(common), difference=float(common-cost),
                            P=list(map(float, p)), R=list(map(float, t)),
                            gap_P=float(abs(p[0]-p[1])), gap_R=float(abs(t[0]-t[1])),
                            path_excess_bound=None if excess is None else float(excess))
    return result


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
