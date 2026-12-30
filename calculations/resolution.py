"""Compare two positive pion families using two scales or two pion charges.

Usage from the article tree with the CoreTMD archive on PYTHONPATH:
python3 -BS resolution.py [--time]. No data files are accessed.
"""
from fractions import Fraction as Q
import argparse
import json
import platform
from statistics import median
from timeit import repeat

from coretmd import Case, Family, Scope, compare
from structure import check, contractions, observe, shift

RATIOS = (Q(33, 25), Q(33, 24))


def positive_lift(y, root, ratio, share):
    """Reconstruct a positive joint state given the exact positive root of Y00."""
    y00, y01, y11, z0, z1 = map(Q, y)
    r0, ratio, share = map(Q, (root, ratio, share))
    if min(y) <= 0 or r0 <= 0 or r0**2 != y00 or y01**2 != y00*y11:
        raise ValueError("Inconsistent reduced readings or root")
    if not (1 < ratio < Q(13, 9) and 0 < share < 1):
        raise ValueError("Outside the positive cone")
    q = ratio*y01*z0/(y00*z1)
    r1 = y01/(r0*q)
    l0, l1 = z0/(r0*q), z1/(r1*q)
    h = (13*l0-9*l1)/4
    d = (l1-l0)/4, share*h/5, (1-share)*h/2
    state = r0, r1, q, d
    check(min(d) > 0 and observe(state) == y, "positive reconstruction")
    return state


def boundaries():
    y = (1, 1, 1, 25, 33)
    for obs, root, ratio, share in [(y, 1, 1, Q(1, 2)), (y, 1, Q(13, 9), Q(1, 2)),
                                    (y, 1, RATIOS[0], 0), (y, 1, RATIOS[0], 1),
                                    ((1, 2, 1, 25, 33), 1, RATIOS[0], Q(1, 2)),
                                    (y, -1, RATIOS[0], Q(1, 2))]:
        try:
            positive_lift(obs, root, ratio, share)
        except ValueError:
            continue
        raise AssertionError("Accepted an invalid reconstruction")


def both_charges(state):
    r0, r1, q, (f, u, s) = state
    y = observe(state)
    minus = (q*r0*(5*f+9*u+2*s), q*r1*(5*f+13*u+2*s))
    d0, d1 = y[3]-minus[0], y[4]-minus[1]
    if f == u:
        check(d0 == d1 == 0, "charge blind spot")
    else:
        check(Q(2*y[1]*d0, y[0]*d1) == q, "charge difference ratio")
    return y+minus


def charges():
    a = (1, 1, 1, (1, 1, 2))
    b = (1, Q(24, 25), Q(25, 24), (Q(59, 50), Q(59, 50), Q(19, 50)))
    check(both_charges(a) == both_charges(b), "unresolved at F = U")
    return dict(shared=list(map(str, both_charges(a))), q=["1", "25/24"])


def cases(n):
    tables = {name: ([], []) for name in ("five", "scale", "charge")}
    for i in range(1, n+1):
        q = 1+Q(i, n)
        state = (1, 1, q, (2, 1, 1))
        second = shift(state, Q(25, 24))
        y = observe(state)
        # Split 5U+2S in the proportions of the two displayed assignments.
        for k, (original, share) in enumerate(((state, Q(5, 7)), (second, Q(7, 15)))):
            r0, r1, value, d = positive_lift(y, 1, RATIOS[k], share)
            check((r0, r1, value, d) == original, "direct versus shifted input")
            extra = r0*contractions(d)[0]   # Z0 at Q0
            check(y[3]/extra == value, "matched-scale ratio")
            both = both_charges(original)
            check((y[3]-both[5])/y[3] > (14*RATIOS[k]-18)/5, "relative contrast")
            plans = {"five": y, "scale": y+(extra,), "charge": both}
            for name, reading in plans.items():
                tables[name][k].append(Case(str(i), reading, value))
    result = {}
    plans = {"five": "2Q0", "scale": "2Q0 and Q0", "charge": "2Q0, both charges"}
    for mode, lists in tables.items():
        scale = plans[mode]
        scope = Scope("DY and SIDIS", "one radius", "reduced", "fixed mu",
                      "three DY rows and SIDIS at "+scale, "q = 4^K")
        result[mode] = tuple(Family(name, scope, tuple(rows),
                                        coverage=f"all {n} constructed grid points")
                                 for name, rows in zip(("A", "B"), lists))
    return result


def test(n, timed):
    tables = cases(n)
    result = {"per_family": n}
    for mode, pair in tables.items():
        extended = mode != "five"
        report = compare(pair)
        check(all(b["lookup"]["minimum_error"] == 0 for b in report["families"].values()),
              "separate recoveries")
        lookup = report["union"]["lookup"]
        error = lookup["minimum_error"]
        count = len({row["key"] for row in report["relation"]})
        check(count == n*(1+extended), "distinct readings")
        check(error == (0 if extended else Q(1, 24)), "pooled minimax error")
        if not extended:
            check({r["case"] for r in lookup["pair"]} == {str(n)}, "witness IDs")
        if n == 64:
            # Direct cross-family search as an independent check of grouping.
            gaps = [abs(a.target-b.target) for a in pair[0].cases
                    for b in pair[1].cases if a.reading == b.reading]
            check(len(gaps) == (0 if extended else n), "number of exact matches")
            check(max(gaps, default=Q(0))/2 == error, "direct error")
        summary = dict(keys=count, pooled_error=str(error), separate_error="0")
        if timed:
            times = repeat(lambda: compare(pair), repeat=11, number=1)
            summary["median_ms"] = round(1000*median(times), 3)
        result[mode] = summary
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", action="store_true", help="also measure warmed calls")
    args = parser.parse_args()
    boundaries()
    data = {"charge_degeneracy": charges(), "grids": [test(n, args.time) for n in (64, 512, 4096)]}
    if args.time:
        data["runtime"] = [platform.python_implementation(), platform.python_version(),
                           platform.system(), platform.machine()]
    print(json.dumps(data, indent=2))
