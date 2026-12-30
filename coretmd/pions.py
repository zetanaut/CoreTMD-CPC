"""Exact comparisons on supplied samples of the two-charge pion example."""
from fractions import Fraction as F
from .reuse import Case, Family, Scope, compare, _number


def reading(t):
    """Contract the two flavor rows and their partner at one aligned node."""
    t = _number(t)
    f, u, s = F(2), 1 + t, 1 - F(5, 2)*t
    pos, neg = (f, u, u, f, s, s), (u, f, f, u, s, s)
    weights = (4, 4, 1, 1, 1, 1)
    p0, p1 = (2, 1, 1, 1, 1, 1), (3, 1, 1, 1, 1, 1)

    def dot(p, d):
        return sum(w*a*b for w, a, b in zip(weights, p, d))

    pair = sum(w*pos[i]*neg[i ^ 1] for i, w in enumerate(weights))
    return dict(t=t, light=u, strange=s, positive=(dot(p0, pos), dot(p1, pos)),
                pair=pair, negative=dot(p0, neg))


def pions(nodes, slope, *, exhaustive=False):
    """Compare the supplied finite nodes. Coverage never refers to an interval."""
    if type(exhaustive) is not bool or not isinstance(nodes, (list, tuple)) or not nodes:
        raise ValueError("Supply nonempty nodes and a Boolean exhaustive flag")
    values = sorted(set(map(_number, nodes)))
    if not values[0] < 0 < values[-1] or max(map(abs, values)) > F(1, 5):
        raise ValueError("Use both signs in [-1/5,1/5]")
    rows = [reading(t) for t in values]
    coverage = "exactly the listed nodes of this sign" if exhaustive else None
    slope = _number(slope)

    def check(key, target, bound=None):
        scope = Scope("pion", "one node", "reduced", "fixed proton rows", key, target)
        families = []
        for name, sign in (("left", -1), ("right", 1)):
            cases = tuple(Case(str(r["t"]), r[key], r[target] if target != "magnitude"
                               else abs(r["t"])) for r in rows if sign*r["t"] >= 0)
            families.append(Family(name, scope, cases, coverage))
        metric = None if bound is None else (bound, lambda x, y: abs(x-y))
        report = compare(families, lipschitz=metric)
        def summarize(item):
            result = item["lookup"]
            return {k: result[k] for k in ("lower_bound", "minimum_error", "status")}
        return dict(left=summarize(report["families"]["left"]),
                    right=summarize(report["families"]["right"]),
                    union=summarize(report["union"]),
                    witness=report["union"]["lookup"]["pair"])

    return dict(rows=rows, coverage=coverage, slope=slope,
                negative_from_pair=check("pair", "negative"),
                signed_from_pair=check("pair", "t"),
                signed_from_negative=check("negative", "t"),
                magnitude_from_pair=check("pair", "magnitude", slope),
                magnitude_from_negative=check("negative", "magnitude", slope))
