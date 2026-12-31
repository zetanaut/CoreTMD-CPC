from fractions import Fraction as Q
from coretmd.affine import Affine, solve_mixed
B = ((1, 0), (0, 1), (1, 1))
plan = Affine(B, (0, 0, 0), (0, 0))
for a in (1, 2):
    y = (1, Q(2, a), Q(8, a*a))
    point = Affine(((), (), ()), y, ())
    r = solve_mixed(plan, point)
    assert r.verify(plan, point)
    print(a, r.status)
