"""Diagnostics for the finite radial basis. Run with the archived CoreTMD on PYTHONPATH."""
from fractions import Fraction as F
from math import copysign, fsum, hypot, sqrt
import json
import sys
from coretmd import recoil as model
from regularity import curve, plan
from stress import stress
from pathlib import Path


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def rank(rows):
    """Echelon elimination on rational numbers. No magnitude threshold."""
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            u = row[j]
            if not u:
                continue
            if j not in pivots:
                pivots[j] = [v/u for v in row]
                break
            row = [v-u*w for v, w in zip(row, pivots[j])]
    return len(pivots)


def singular_values(rows):
    """One-sided Jacobi rotations of the columns of a full-rank matrix."""
    cols = [list(map(float, v)) for v in zip(*rows)]
    for sweep in range(100):
        changed = False
        for j in range(len(cols)):
            for i in range(j):
                p, q = cols[i], cols[j]
                a, b, r = dot(p, p), dot(q, q), dot(p, q)
                if abs(r) <= 1e-13*sqrt(a*b):
                    continue
                tau = (b-a)/(2*r)
                t = copysign(1/(abs(tau)+hypot(1, tau)), tau)
                c = 1/hypot(1, t)
                cols[i] = [c*(x-t*y) for x, y in zip(p, q)]
                cols[j] = [c*(y+t*x) for x, y in zip(p, q)]
                changed = True
        if not changed:
            return sorted(sqrt(dot(v, v)) for v in cols)
    raise ArithmeticError("Jacobi convergence")


def derivative(n):
    rows = model._read("e605_bins.csv", model.BINS)
    theta, tied = model._read("n1_weights.csv", model.WEIGHTS)
    unit, matrices = model.plan(n)
    u = tuple(map(F, unit))
    def normalized(weights):
        x = model.profile(weights, unit)
        size = dot(x, u)
        return [v/size for v in x], size
    a, alpha = normalized(theta[5:30])
    b, beta = normalized(theta[30:])
    common, _ = normalized(tied[5:30])
    if min(a+b+common) <= 0 or any(dot(x, u) != 1 for x in (a, b, common)):
        raise ArithmeticError("Positive normalized shapes required")
    def mv(m, x):
        return [dot(row, x) for row in m]
    def tangent(v):
        return [v[i]-u[i]*v[-1]/u[-1] for i in range(6)]
    unrestricted = [mv(m, b)+mv(m, a) for m in matrices]
    if rank(unrestricted) != 13:
        raise ArithmeticError("Bilinear rank")
    observed = {(int(m), int(j)) for m, j, *_ in rows}
    if ({j for m, j in observed} != set(range(15))
            or any((m, 0) not in observed for m in range(5))):
        raise ArithmeticError("Missing recoil or common normalization bin")
    jac = []
    for m, j, _, _, e, s in rows:
        m, j = int(m), int(j)
        scale = F(theta[m])*alpha*beta*F(s)/F(e)
        v, w = unrestricted[j][:7], unrestricted[j][7:]
        prob = dot(a, v)
        if not (scale > 0 and prob > 0):
            raise ArithmeticError("Nonpositive prediction")
        row = tangent(v)+tangent(w)+[prob*int(i == m) for i in range(5)]
        jac.append([scale*x for x in row])
    if rank(jac) != 17:
        raise ArithmeticError("Normalized response rank")
    return jac, [list(map(float, x)) for x in (a, b, common)]


def weights():
    rows = model.replay()["predictions"]
    def score(f, tag):
        total = 0.
        for m in range(5):
            group = [(r["observed"], r[tag], r["weight_error"]**2 +
                      (f*f-.05**2)*r["observed"]**2) for r in rows if r["mass"] == m]
            if any(v <= 0 for _, _, v in group):
                raise ArithmeticError("Nonpositive variance")
            norm = fsum(d*y/v for d, y, v in group)/fsum(y*y/v for d, y, v in group)
            total += fsum((d-norm*y)**2/v for d, y, v in group)
        return total
    return [[f, score(f, "neural"), score(f, "tied")] for f in (0, .025, .05, .075, .10)]


def report():
    out = dict(weights=weights(), grids=[], paths=stress(), shared={})
    predictions = model.replay()["predictions"]
    for tag, par in zip(("neural", "tied"), model._read("n1_weights.csv", model.WEIGHTS)):
        points = [(r[tag]/par[r["mass"]], r["observed"], r["weight_error"]) for r in predictions]
        norm = fsum(p*d/e**2 for p,d,e in points)/fsum((p/e)**2 for p,d,e in points)
        out["shared"][tag] = [norm, fsum(((norm*p-d)/e)**2 for p,d,e in points)]
    # Separate numerator and denominator of the conditional pp target.
    unit, matrices = model.plan(40)
    theta, tied = model._read("n1_weights.csv", model.WEIGHTS)
    out["pp"] = {}
    for tag, params in zip(("A", "B", "T"), (theta[5:30], theta[30:], tied[5:30])):
        x = model.profile(params, unit)
        masses = [model._bilinear(m, x, x) for m in matrices[:8]]
        top, bottom = sum(masses[:5]), sum(masses)
        if not 0 < top < bottom < 1:
            raise ArithmeticError("Expected interior probabilities")
        out["pp"][tag] = [float(top), float(bottom), float(top/bottom)]
    for n in (40, 80, 160):
        jac, shapes = derivative(n)
        if n == 40:
            out["shapes"] = shapes
        sv = singular_values(jac)
        out["grids"].append(dict(n=n, rank=17, unrestricted_rank=13,
                                 sigma_min=sv[0], sigma_max=sv[-1], condition=sv[-1]/sv[0]))
    return out


def plot(shapes):
    saved = json.loads(Path(__file__).with_name("refits.json").read_text(encoding="utf-8"))["40"]
    print(r"""\begin{figure*}[t]
\centering
\begin{tikzpicture}[font=\footnotesize]
\node[anchor=west] at (.1,5.3) {Full density};
\node[anchor=west] at (9,5.3) {Expanded vertical scale};""")
    for offset, top, tick, kind in [(0, 2.5, .5, None), (8.95, .36, .06, None),
                                     (0, .7, .14, 'cube'), (8.95, .7, .14, 'exponential')]:
        if kind:
            print(r"\begin{scope}[yshift=-7cm]")
            title = 'Cubic taper' if kind == 'cube' else 'Tapered exponentials'
            print(r"\node[anchor=west] at (%.2f,5.3) {%s};" % (offset, title))
            weights = saved[kind]['separate']['mixtures']+saved[kind]['common']['mixtures']
            norm = plan(kind, 40)[1]
            shapes = [[curve(kind, w, norm, i/50) for i in range(121)] for w in weights]
        print(r"\begin{scope}[xshift=%.2fcm]" % offset)
        for i in range(round(top/tick)+1):
            y = i*tick*4.4/top
            print(r"\draw[black!18] (0,%.5f)--(6.6,%.5f);" % (y, y))
            print(r"\node[left] at (0,%.5f) {%g};" % (y, tick*i))
        print(r"""\draw[black!65] (0,4.4)--(0,0)--(6.6,0);
\node[rotate=90] at (-1.2,2.2) {Density ($\mathrm{GeV}^{-2}$)};
\node at (3.3,-.79) {$k$ (GeV)};""")
        for i in range(7):
            print(r"\node[below] at (%.2f,0) {%.1f};" % (1.1*i, .4*i))
        colors = ["physics,thick", "reverse,thick,dashed", "black,semithick,dotted"]
        labels = ("$a$", "$b$", "T") if not kind else ("$g$", "$h$", "T")
        for trace, style, label, dx in zip(shapes, colors, labels, (1.55,3.1,4.65)):
            print(r"\draw[%s] (%.3f,4.78)--++(.8,0) node[right,black]{%s};" % (style,dx,label))
            print(r"\begin{scope}\clip (-.08,-.07) rectangle (6.68,4.4);")
            pts = ["(%.2f,%.7f)" % (6.6*i/(len(trace)-1), 4.4*d/top) for i, d in enumerate(trace)]
            print(r"\draw[%s] %s;" % (style, "--".join(pts)))
            for pt in ([] if kind else pts):
                print(r"\fill[%s] %s circle (1.4pt);" % (style.split(",")[0], pt))
            print(r"\end{scope}")
        print(r"\end{scope}")
        if kind:
            print(r"\end{scope}")
    print(r"""\end{tikzpicture}
\caption{Normalized densities on the default grid. Top, in A the proton has density $a$ and the copper nucleon $b$. B interchanges them. T uses one density for both. Points are the seven network outputs after normalization. Straight segments are the interpolation used in the convolution. The upper right panel clips the central peak of $a$. Bottom, two tapered refits with separate profiles $g,h$ and their corresponding common fit T. The densities vanish beyond $2.4\GeV$. The radial probability element includes $2\pi k\,dk$. \diagramnote}
\label{fig:profiles}
\end{figure*}""")


if __name__ == "__main__":
    if sys.argv[1:] == ["--figure"]:
        plot(json.load(sys.stdin)["shapes"])
    else:
        print(json.dumps(report(), indent=2))
