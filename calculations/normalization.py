"""Finite checks for the SIDIS to DY example. Run with CoreTMD 0.4.0rc2.

The grid is exhaustive only for the listed test inputs. The article proves
bounds on the continuous squares. All values here are exact fractions.
"""
from fractions import Fraction as Q
from itertools import product
import json
from coretmd import audit
from coretmd.assembly import Plan, Slot, Value


def check(ok, description):
    if not ok:
        raise AssertionError(description)


def leg(value, normalization, boundary, component, node):
    """Assemble a node using U = 2, B = 1/2 in the first convention.

    The second scheme multiplies B by the matching-scale factor and U by
    the ratio of final to matching-scale factors. The residual is unchanged.
    """
    slot = Slot(component, node, "common inputs", f"B*{boundary}",
                f"U*{normalization/boundary}", "one joint row")
    plan = Plan(slot, 2 * normalization / boundary, boundary / 2)
    return plan.assemble(Value(slot, value)).value


def convert(row, c):
    return tuple(c * x for x in row)


def predictions(row, c, stale_partner=False):
    """The same proton grid supplies both reactions in this convention."""
    u, v = row
    proton, pion = (c, u), (c, v)
    external = (Q(1), Q(1)) if stale_partner else (c, c)
    weight = 1 / (2 * c * c)
    return tuple(weight * sum(f * h for f, h in zip(proton, partner))
                 for partner in (pion, external))


def endpoints(rows, c, reading, eps):
    selected = []
    for name, row in rows.items():
        observed, target = predictions(row, c)
        if abs(observed - reading) <= eps:
            selected.append((target, name, row, observed))
    lo, hi = min(selected), max(selected)
    return dict(interval=(lo[0], hi[0]), rows=len(selected),
                witnesses=[dict(id=r[1], values=r[2], sidis=r[3], dy=r[0])
                           for r in (lo, hi)])


def run(c=Q(5, 4), eps=Q(1, 16)):
    if type(c) not in (int, Q) or type(eps) not in (int, Q):
        raise TypeError("Use integer or Fraction inputs")
    c, eps = Q(c), Q(eps)
    if c <= 1 or not 0 <= eps <= (c*c-1)/2:
        raise ValueError("Use c > 1 and 0 <= eps <= (c^2-1)/2")
    # Include the extremizers for both intervals, in the appropriate units.
    values = sorted({Q(1), c, c*c, c*c-2*eps})
    original = {f"P{i}": row for i, row in enumerate(product(values, repeat=2))}
    moved = {f"Q{i}": convert(row, c) for i, row in enumerate(original.values())}
    copied = {f"C{i}": row for i, row in enumerate(original.values())}
    # Check assembly of the proton, pion and external hadron in both nodes.
    for row in original.values():
        for component, value in zip(("proton", "pion", "external"), (*row, Q(1))):
            for node, full, boundary in (("short", Q(1), Q(7, 6)),
                                         ("large", value, Q(9, 8))):
                a = leg(full, Q(1), Q(1), component, node)
                b = leg(full, c, boundary, component, node)
                check(b == c*a == c*full, "Leg covariance")
        y, j = predictions(row, Q(1))
        check(predictions(convert(row, c), c, True) == (y, j/c),
              "Stale external member must affect only DY")

    def report(new, stale=False):
        return audit(original, new, lambda row: convert(row, c),
                     lambda row: convert(row, 1/c),
                     lambda row: predictions(row, Q(1)),
                     lambda row: predictions(row, c, stale),
                     left_coverage="listed finite input table only",
                     right_coverage="listed finite destination table only")

    reports = dict(transported=report(moved), copied=report(copied),
                   stale_external=report(moved, True))
    for key, support, response in (("transported", "verified", "verified"),
                                   ("copied", "refuted", "verified"),
                                   ("stale_external", "verified", "refuted")):
        test = reports[key]
        check((test["support"], test["response"]) == (support, response), key)
    y_star = (1+c*c)/2
    j_star = (1+c)/2
    ranges = {}
    for name, tol in (("exact", Q(0)), ("tolerance", eps)):
        ranges[name] = {}
        for which, rows, scale in (("original", original, Q(1)),
                                   ("transported", moved, c),
                                   ("copied", copied, c)):
            result = endpoints(rows, scale, y_star, tol)
            expected = ((j_star-tol/c, j_star) if which == "copied"
                        else (Q(1), y_star))
            check(result["interval"] == expected, f"{name}: {which} endpoints")
            ranges[name][which] = result
    return dict(c=c, epsilon=eps, sidis=y_star, grid=values, finite_tests=reports,
                dy=ranges)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, default=str))
