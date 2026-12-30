"""Smallest uniform error when several channels share a free scalar residual."""
from itertools import combinations
from .reuse import _number, _name, _pair


def sharing(channels):
    """Input mapping name -> [target, coefficient]. Use common units and one node."""
    if not channels:
        raise ValueError("Supply at least one channel")
    values = {_name(k): _pair(pair) for k, pair in channels.items()}
    bounds = [(abs(f), (k,)) for k, (f, c) in values.items() if not c]
    for i, j in combinations(values, 2):
        u, a = values[i]
        v, b = values[j]
        if a and b:
            bounds.append((abs(b*u-a*v)/(abs(a)+abs(b)), (i, j)))
    error, binding = max(bounds, key=lambda b: b[0], default=(_number(0), ()))
    intervals = [sorted(((f-error)/c, (f+error)/c)) for f, c in values.values() if c]
    if intervals:
        lo = max(pair[0] for pair in intervals)
        hi = min(pair[1] for pair in intervals)
        if lo > hi:
            raise ArithmeticError("Empty optimal interval")
        witness = (lo+hi)/2
    else:
        lo = hi = None
        witness = _number(0)
    residuals = {k: f-c*witness for k, (f, c) in values.items()}
    if max(map(abs, residuals.values())) != error:
        raise ArithmeticError("Inconsistent optimality witness")
    return dict(minimum_error=error, obstruction=binding, optimum=[lo, hi],
                witness=witness, residuals=residuals)
