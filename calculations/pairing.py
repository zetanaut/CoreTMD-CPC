"""Exact affine conversion test for the fixed-weight pairing theorem.

The flavor pairs and each particle/antiparticle pair of external tags are
adjacent, starting at zero. Map keys are (kind, species, tag). Each map
is a list of rows of [matrix | offset], in radius-major order. A radius
has nx entries for each distribution or nz entries for each FF.
"""
from fractions import Fraction as F
from itertools import product
import json


def screen(maps, *, nq, nh, nd, nb, nx, nz, conjugation=False):
    """Check all real table inputs for rational affine maps in the specified diagram."""
    if any(type(n) is not int or n < 1 for n in (nq, nh, nd, nb, nx, nz)):
        raise ValueError("Positive integer dimensions required")
    if conjugation and (nh % 2 or nd % 2):
        raise ValueError("Supply conjugate tag pairs")
    size = {"F": nx, "D": nz}
    keys = [(kind, a, i) for kind, ntags in (("F", nh), ("D", nd))
            for a, i in product(range(2*nq), range(ntags))]
    if set(maps) != set(keys):
        raise ValueError("Expected one map per species, tag and kind")
    scales = {}
    for key in keys:
        kind, a, tag = key
        n = size[kind]*nb
        if len(maps[key]) != n or any(len(row) != n+1 for row in maps[key]):
            raise ValueError("Expected square matrix plus offset column")
        for i, row in enumerate(maps[key]):
            for j, v in enumerate(row):
                if type(v) not in (int, F):
                    raise TypeError("Use integers or fractions")
                if j != i and v:
                    return dict(reason="offset" if j == n else "mixing",
                                table=key, row=i, column=j, value=v)
            b = i//size[kind]
            val = F(row[i])
            if not val:
                return dict(reason="zero", table=key, row=i)
            q = a//2
            u = scales.setdefault((q, b), val)  # first encounter is always F_q on tag zero
            expected = 1/u if (a % 2) ^ (kind == "D") else u
            if val != expected:
                return dict(reason="scale", table=key, row=i, actual=val, expected=expected)
            if conjugation and u*u != 1:
                return dict(reason="conjugation", table=key, row=i, value=u)
    return dict(reason="preserved", multipliers=[[scales[q, b] for b in range(nb)]
                                                 for q in range(nq)])


def run():
    dims = dict(nq=1, nh=2, nd=2, nb=1, nx=2, nz=2)
    def make(u):
        v = F(1, u)
        maps = {}
        for kind, factors in [("F", (u, v)), ("D", (v, u))]:
            for a, t in enumerate(factors):
                for tag in range(2):
                    maps[kind, a, tag] = [[t, 0, 0], [0, t, 0]]
        return maps

    def test(label, reason, maps, **opts):
        result = screen(maps, **dims, **opts)
        if result["reason"] != reason:
            raise ArithmeticError(label)
        results[label] = result

    results = {}
    test("reciprocal", "preserved", make(2))
    test("with_conjugation", "conjugation", make(2), conjugation=True)
    test("sign", "preserved", make(-1), conjugation=True)
    for label, row, reason in [("offset", [1, 0, 1], "offset"),
                               ("zero", [0, 0, 0], "zero"),
                               ("single_fraction", [2, 0, 0], "scale")]:
        maps = make(1)
        maps["D", 1, 1][0] = row
        test(label, reason, maps)
    maps = make(1)
    maps["F", 0, 0].reverse()
    test("interchanged_fractions", "mixing", maps)
    # Unequal fraction grids, two flavors, three radii and both signs.
    dims = dict(nq=2, nh=2, nd=2, nb=3, nx=2, nz=3)
    maps = {}
    for kind, a, tag in product("FD", range(4), range(2)):
        step = dims["nx" if kind == "F" else "nz"]
        n = 3*step
        maps[kind, a, tag] = [[(-1)**(a//2+i//step) if i == j else 0
                               for j in range(n+1)] for i in range(n)]
    test("multiple_radii", "preserved", maps, conjugation=True)
    maps["D", 3, 1][7][7] *= -1
    test("one_wrong_sign", "scale", maps, conjugation=True)
    return results


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, default=str))
