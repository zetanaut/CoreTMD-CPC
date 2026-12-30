"""Pre-fit controls and the three-point relative shape test."""
from fractions import Fraction as F
from math import acosh, cosh, log2


def controls_extra():
    def split(a, b, initial=6):
        return initial, initial * F(a) / F(b)
    def product(*linear):
        c = [1]
        for k in linear:
            c = [x + k*y for x, y in zip(c+[0], [0]+c)]
        return c
    def merge(a, b):
        return (F(1, 10)*a + F(3, 10)*b)/(a+b)
    return dict(split=dict(common=split("1/2", "1/2"), doubled_A=split("1/4", "1/2"),
                           doubled_both=split("1/4", "1/4"), zero=split("1/4", "1/2", 0)),
                coefficients=dict(strict=[1, 10], product=product(2, 3, 5),
                                  doubled_hard=product(2, 2, 3, 5)),
                merged=[merge(1, 1), merge(3, 1)])


def profile_test():
    """Compute the minimax threshold for the specified three nodes only."""
    nodes = (0.1, 0.2, 0.4)
    b = 4.
    shift = log2(21/20)
    h = [(10*x)**(-shift)/cosh(b*(0.87*(1-x)+0.91*x)) for x in nodes]

    def angle(i, r):
        return acosh(1/(h[i]*(1+r)))

    def gap(r):
        return 3*angle(1, r) - 2*angle(0, -r) - angle(2, -r)

    lo, hi = 0., 0.1
    if not gap(lo) > 0 > gap(hi):
        raise ArithmeticError("Threshold outside the search interval")
    for _ in range(44):
        r = (lo+hi)/2
        if gap(r) > 0:
            lo = r
        else:
            hi = r
    r = (lo+hi)/2
    slope = (angle(2, -r)-angle(0, -r))/(b*(nodes[2]-nodes[0]))
    a = angle(0, -r)/b - slope*nodes[0]
    fitted = [1/cosh(b*(a+x*slope)) for x in nodes]
    endpoints = [1/cosh((2*angle(0, 0)+sign*angle(2, 0))/3) for sign in (1, -1)]
    return dict(x=nodes, b=b, shift=shift, required=h, middle_at_fixed_ends=endpoints,
                fixed_ends_error=min(abs(z/h[1]-1) for z in endpoints),
                minimax=r, parameters=[a, a+slope], attained=fitted,
                relative_errors=[y/z-1 for y, z in zip(fitted, h)])
