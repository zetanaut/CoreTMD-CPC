"""Regenerate plot.tex from standard input, the JSON output of coretmd recoil."""
import json
import sys
from pathlib import Path
from math import exp

data = json.load(sys.stdin)
rows = data["cuts"]
points = data["predictions"]
assert len(points)==64 and data["equal_bins"]==64
pp = json.loads(Path(__file__).with_name("diagnostics.json").read_text())["pp"]
for row in rows:
    x = row["cut"]**2/1.94665
    if abs(row["Gaussian_P"]-(exp(-x)-exp(-1.5*x))) > 1.e-10 or abs(
            row["neural_P"]-abs(row["A"]*pp["A"][1]-row["B"]*pp["B"][1])) > 1.e-10:
        raise ArithmeticError("Cumulative recoil gap")
for suffix, expected in [("_P", .6), ("", .8)]:
    best = max(rows, key=lambda r: min(r["Gaussian"+suffix], r["neural"+suffix]))
    if best["cut"] != expected:
        raise ArithmeticError("cut selection")
print(r"""\begin{figure*}[t]
\centering
\begin{tikzpicture}[x=.108cm,y=.545cm,font=\footnotesize]
\fill[physics!5] (10.5,-2.25) rectangle (21.5,3.65);
\fill[physics!5] (34.5,-2.25) rectangle (49.5,3.65);
\foreach \y in {-2,-1,0,1,2,3}{
\draw[black!17] (.5,\y) -- (64.5,\y);
\node[left] at (.5,\y){\y};}
\draw[black!60] (.5,3.65)--(.5,-2.25)--(64.5,-2.25);
\draw[black!55] (.5,0)--(64.5,0);
\foreach \x/\l in {5.5/7--8,16/8--9,28/10.5--11.5,42/11.5--13.5,57/13.5--18}
\node[below,font=\scriptsize] at (\x,-2.25){\l};
\node at (32.5,-3.45){Mass interval (GeV)};
\node[rotate=90] at (-8,.7){Weighted residual};
\fill[physics] (9,4.5) circle (1.55pt);
\node[right] at (11,4.5){A and B};
\draw[reverse,semithick] (41,4.5) circle (1.85pt);
\node[right] at (43,4.5){T};""")
for i, row in enumerate(points,1):
    print(r"\draw[reverse,semithick] (%d,%.7f) circle (1.85pt);"%(i,row["tied_residual"]))
    print(r"\fill[physics] (%d,%.7f) circle (1.25pt);"%(i,row["residual"]))
print(r"""\end{tikzpicture}\hspace{5mm}
\begin{tikzpicture}[x=1.02cm,y=.211cm,font=\footnotesize]
\foreach \y in {0,4,8,12,16}{
\draw[black!17] (.55,\y) -- (7.45,\y);
\node[left] at (.55,\y){\y};}
\node[rotate=90] at (-.30,8){Gap (percentage points)};
\foreach \x/\l in {1/0.2,2/0.4,3/0.6,4/0.8,5/1.0,6/1.2,7/1.4}
\node[below] at (\x,0){\l};
\draw[black!80] (.55,16)--(.55,0)--(7.45,0);
\draw[black!55,dashed] (.55,4)--(7.45,4);
\node at (4,-3.15){Upper cut $q$ (GeV)};""")
for key, color, shift, legend, label in [
        ("Gaussian_P","physics!25,draw=physics",-.306, .52, "$P$ Gauss"),
        ("neural_P","reverse!25,draw=reverse",-.103, 2.52, "$P$ A/B"),
        ("Gaussian","physics",.103, 4.15, "$R$ Gauss"),
        ("neural","reverse",.306, 6.09, "$R$ A/B")]:
    print(r"\fill[%s] (%.2f,18.3) rectangle +(0.2,1.1);"%(color,legend))
    print(r"\node[right,font=\scriptsize] at (%.2f,18.85){%s};"%(legend+.18,label))
    for i, row in enumerate(rows,1):
        print(r"\fill[%s] (%.3f,0) rectangle +(0.17,%.7f);"%(color,i+shift-.085,100*row[key]))
print(r"""\end{tikzpicture}
\caption{Measured bins and a change of target. Left, E605 residuals $(y_i-d_i)/\sigma_i$ in order of increasing recoil within each mass interval. A and B coincide. The open circles show the separately fitted common profile T. Right, absolute gaps between Gaussian shares and between stored assignments A and B. Light bars show gaps in $P_q$ and dark bars show gaps in $R(q)=P_q/P_{1.6}$. The dashed line marks twice the illustrative absolute error of two percentage points.}
\label{fig:cuts}
\end{figure*}""")
