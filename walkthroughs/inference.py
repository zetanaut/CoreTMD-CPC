from fractions import Fraction as Q
from coretmd import Case, Family, Scope, compare
s = Scope("pions", "one node", "reduced",
          "fixed proton rows", "B", "N")
x = (Case("left", Q("27.7"), "20.2"),
     Case("right", Q("27.7"), "21.8"))
f = Family("sample", s, x)
out = compare([f])["union"]["lookup"]
