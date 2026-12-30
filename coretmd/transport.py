"""Compare the supports of finite constructions under a declared conversion.

The physical legitimacy of the conversion and the two coverage statements
are caller obligations. Each state includes all the shared inputs.
"""
from fractions import Fraction as F
from itertools import product
from .reuse import _key, _name, _number, _pair


def _index(rows):
    index = {}
    for identifier, state in rows.items():
        index.setdefault(_key(state), []).append(_name(identifier))
    return index


def _outcome(first, complete, size):
    if first is not None:
        return "refuted"
    return ("verified" if size else "vacuous") if complete else "unresolved"


def audit(left, right, forward, backward, observe_left, observe_right, *,
          left_coverage=None, right_coverage=None):
    """Check two inclusions and observation covariance on a common domain.

    left/right are dictionaries of id -> complete canonical state. The two
    conversions and responses must be total on the tested states and their
    mates, even if the fit excludes a mate. Supply a coverage reference for
    each exhaustive family. Values use exact nested tuple keys as in Case.
    """
    for source in (left_coverage, right_coverage):
        if source is not None:
            _name(source)
    a, b = _index(left), _index(right)
    pairs = {}
    for s in a:
        t = _key(forward(s))
        if _key(backward(t)) != s:
            raise ValueError("Round trip failed from left")
        pairs[s] = t
    for t in b:
        s = _key(backward(t))
        if _key(forward(s)) != t:
            raise ValueError("Round trip failed from right")
        if pairs.setdefault(s, t) != t:
            raise ValueError("Inconsistent conversion")
    omitted, added, disagree = [], [], []
    for s, t in pairs.items():
        test = dict(left=s, right=t, left_ids=a.get(s, []), right_ids=b.get(t, []))
        if t not in b:
            omitted.append(test)
        if s not in a:
            added.append(test)
        x, y = _key(observe_left(s)), _key(observe_right(t))
        if x != y:
            disagree.append(dict(test, observed_left=x, observed_right=y))
    complete = left_coverage is not None and right_coverage is not None
    def summary(rows):
        return dict(count=len(rows), example=rows[0] if rows else None)
    violation = ((omitted and right_coverage is not None)
                 or (added and left_coverage is not None))
    return dict(left_coverage=left_coverage, right_coverage=right_coverage,
                distinct=[len(a), len(b)], pairs_checked=len(pairs),
                support=_outcome(True if violation else None, complete, len(pairs)),
                response=_outcome(disagree[0] if disagree else None, complete, len(pairs)),
                absent_on_right=summary(omitted), absent_on_left=summary(added),
                response_conflicts=summary(disagree))


def kernel_moment(n):
    """Mellin moment of the illustrative finite mixing kernel 30z - 20."""
    if type(n) is not int or n <= 0:
        raise ValueError("Use a positive integer moment")
    return F(30, n+1)-F(20, n)


def _interval(lo, hi):
    return [lo, hi] if lo <= hi else None


def shear(x_bounds, y_bounds, step, observation):
    """u=x+y on a rectangular domain. Return a finite audit and analytic slices."""
    lo, hi = _pair(x_bounds)
    a, b = _pair(y_bounds)
    h, z = map(_number, (step, observation))
    if hi <= lo or a < 0 or b <= a or h <= 0 or not lo <= z <= hi:
        raise ValueError("Check ordered bounds, nonnegative y, step and observation")
    def grid(start, stop):
        m = (stop-start)/h
        if m.denominator != 1:
            raise ValueError("Step must divide both intervals")
        return [start+i*h for i in range(int(m)+1)]
    def forward(s):
        x, y = s
        return x+y, y
    def backward(t):
        u, y = t
        return u-y, y
    left = {str(i): p for i, p in enumerate(product(grid(lo, hi), grid(a, b)))}
    right = {k: forward(v) for k, v in left.items()}
    def check(target, response):
        return audit(left, target, forward, backward, lambda s: s[0], response,
                     left_coverage="all source grid nodes", right_coverage="all target grid nodes")
    nodes = [lo-b, lo-a, hi-b, hi-a, lo, hi, z]
    def clipped(x):
        return _interval(max(a, lo-x), min(b, hi-x))
    return dict(moment_2=kernel_moment(2), moment_4=kernel_moment(4),
                rectangle=[lo, hi, a, b], step=h,
                transported=check(right, lambda t: t[0]-t[1]),
                reset=check(left, lambda t: t[0]-t[1]),
                stale_coefficient=check(right, lambda t: t[0]),
                slice=dict(response=z, transported=[a, b], reset=clipped(z)),
                boundary=[[x, _interval(a, b) if lo <= x <= hi else None, clipped(x)]
                          for x in sorted(set(nodes))])
