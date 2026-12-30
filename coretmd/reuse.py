"""Finite comparisons of scalar answers under reuse of an exported key.

Each case is one witnessed joint assignment. Coverage and common coordinates
are supplied evidence, never inferred from the number of cases. The default
comparison is exact. The optional Lipschitz test uses direct pairs instead
of turning a tolerance into an equivalence relation.
"""
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import combinations
from typing import Callable, Optional, Tuple, Union



Reading = Union[str, int, Fraction, tuple]


def _name(value):
    if not isinstance(value, str) or not value.strip():
        raise ValueError("Supply a nonempty identifier or evidence reference")
    return value


def _number(value):
    if type(value) not in (int, Fraction, str):
        raise TypeError("Use an integer, Fraction or explicit decimal string")
    return Fraction(value)


def _pair(value):
    if not isinstance(value, (list, tuple)) or len(value) != 2:
        raise ValueError("Expected a pair of exact numbers")
    return tuple(_number(x) for x in value)


def _key(value):
    # In particular, exclude floats, NaNs and Boolean/integer aliases.
    if isinstance(value, tuple):
        return tuple(_key(x) for x in value)
    if isinstance(value, str):
        return _name(value)
    return _number(value)


@dataclass(frozen=True)
class Scope:
    """Identifiers for a common evaluation. Include units in the definitions."""
    situation: str
    frame: str
    accuracy: str
    convention: str
    response: str
    target: str

    def __post_init__(self):
        for value in asdict(self).values():
            _name(value)


@dataclass(frozen=True)
class Case:
    """The identifier must locate the complete input within the family."""
    identifier: str
    reading: Reading
    target: Fraction

    def __post_init__(self):
        _name(self.identifier)
        object.__setattr__(self, "reading", _key(self.reading))
        object.__setattr__(self, "target", _number(self.target))


@dataclass(frozen=True)
class Family:
    """A list of witnesses. Supply coverage only for a complete finite domain."""
    name: str
    scope: Scope
    cases: Tuple[Case, ...]
    coverage: Optional[str] = None

    def __post_init__(self):
        _name(self.name)
        if not isinstance(self.scope, Scope):
            raise TypeError("A comparison needs an explicit scope")
        if self.coverage is not None:
            _name(self.coverage)
        object.__setattr__(self, "cases", tuple(self.cases))
        if not all(isinstance(c, Case) for c in self.cases):
            raise TypeError("Expected cases")
        if len(set(c.identifier for c in self.cases)) != len(self.cases):
            raise ValueError("Duplicate case identifier")


@dataclass(frozen=True)
class Region:
    """A named predicate on original readings, independent of the lookup key."""
    name: str
    contains: Callable[[Reading], bool]

    def __post_init__(self):
        _name(self.name)
        if not callable(self.contains):
            raise TypeError("Expected a region predicate")


ALL = Region("all readings", lambda r: True)


def _feasibility(rows, complete):
    if rows:
        return {"status": "feasible", "witness": rows[0]}
    return {"status": "empty" if complete else "unresolved", "witness": None}


def _range(rows, complete):
    result = _feasibility(rows, complete)
    result.update(width=None, lower_bound=None, endpoints=None)
    if rows:
        lo = min(rows, key=lambda r: r["target"])
        hi = max(rows, key=lambda r: r["target"])
        span = hi["target"] - lo["target"]
        result.update(width=span if complete else None, lower_bound=span, endpoints=(lo, hi))
    return result


def _extremes(rows):
    """Keep the two scalar extrema at each key, including their provenance."""
    groups = {}
    for row in rows:
        lo, hi = groups.get(row["key"], (row, row))
        if row["target"] < lo["target"]:
            lo = row
        if row["target"] > hi["target"]:
            hi = row
        groups[row["key"]] = lo, hi
    return groups


def _risk(groups, complete, error, lipschitz):
    # For an unrestricted scalar answer, half the largest within-key
    # spread is sharp. With a slope constraint use the pair formula below.
    pairs = ((hi["target"] - lo["target"], lo, hi) for lo, hi in groups.values())
    gap, first, second = max(pairs, key=lambda x: x[0])
    if lipschitz is not None:
        slope, distance = lipschitz
        if any(_number(distance(k, k)) != 0 for k in groups):
            raise ValueError("A metric must vanish on the diagonal")
        for a, b in combinations(groups, 2):
            d = _number(distance(a, b))
            if d <= 0 or _number(distance(b, a)) != d:
                raise ValueError("Expected a symmetric positive distance on distinct keys")
            for lo, hi in ((groups[a][0], groups[b][1]), (groups[b][0], groups[a][1])):
                loss = hi["target"] - lo["target"] - slope*d
                if loss > gap:
                    gap, first, second = loss, lo, hi
    bound = gap / 2
    status = "refuted" if bound > error else "verified" if complete else "unresolved"
    rule = None
    if complete and lipschitz is not None:
        # Check the sharp error even if the requested tolerance fails.
        estimates = {
            k: max(hi["target"] - bound - slope*_number(distance(k, j))
                   for j, (_, hi) in groups.items()) for k in groups
        }
        for a, b in combinations(groups, 2):
            if abs(estimates[a]-estimates[b]) > slope*_number(distance(a, b)):
                raise ValueError("Supplied distance fails the metric test")
    if status == "verified":
        if lipschitz is None:
            estimates = {k: (lo["target"] + hi["target"])/2 for k, (lo, hi) in groups.items()}
        rule = [{"key": k, "answer": answer} for k, answer in estimates.items()]
    return {
        "status": status,
        "rule": rule,
        "minimum_error": bound if complete else None,
        "lower_bound": bound,
        "pair": (first, second),
    }


def _summary(rows, complete, error, lipschitz):
    inside = [row for row in rows if row["in_region"]]
    lookup = {"status": "vacuous" if complete else "unresolved",
              "minimum_error": None, "lower_bound": None, "pair": None, "rule": None}
    if rows:
        lookup = _risk(_extremes(rows), complete, error, lipschitz)
    return {"domain": _feasibility(rows, complete), "cases": len(rows),
            "lookup": lookup, "region": _range(inside, complete)}


def compare(families, *, region=ALL, key=None, error=0, lipschitz=None):
    """Test one rule on each family and their union, over the full domain.

    key is (name, function of family name and case), defaulting to the
    response. A region filters only the requested target range. An optional
    (slope, distance) assumes a metric on the keys. Without it, runtime is
    linear in the number of cases. All results are conditional on the supplied
    scope, witnesses, metric and evidence of finite coverage.
    """
    families = tuple(families)
    if not families or len({f.name for f in families}) != len(families):
        raise ValueError("Supply one or more distinctly named families")
    label, project = key if key is not None else ("response", lambda name, c: c.reading)
    error = _number(error)
    if lipschitz is not None:
        slope, distance = lipschitz
        lipschitz = (_number(slope), distance)
        if lipschitz[0] < 0 or not callable(distance):
            raise ValueError("Expected a nonnegative slope and a metric")
    if error < 0:
        raise ValueError("Negative target tolerance")
    result = {"key": _name(label), "region": region.name, "error": error,
              "slope": None if lipschitz is None else lipschitz[0], "families": {}}
    if len({f.scope for f in families}) != 1:
        # Even a region predicate may rely on the units/shape of the first plan.
        scopes = [asdict(f.scope) for f in families]
        differences = [field for field in scopes[0] if len({s[field] for s in scopes}) > 1]
        for f in families:
            result["families"][f.name] = {"scope": asdict(f.scope), "coverage": f.coverage}
        result["union"] = {"status": "unresolved", "scope_mismatch": differences}
        return result
    all_rows = []
    for family in families:
        rows = []
        for c in family.cases:
            inside = region.contains(c.reading)
            if type(inside) is not bool:
                raise TypeError("The region predicate must return a Boolean")
            rows.append({"family": family.name, "case": c.identifier, "reading": c.reading,
                         "key": _key(project(family.name, c)), "target": c.target,
                         "in_region": inside})
        branch = _summary(rows, family.coverage is not None, error, lipschitz)
        branch.update(scope=asdict(family.scope), coverage=family.coverage)
        result["families"][family.name] = branch
        all_rows.extend(rows)
    complete = all(f.coverage is not None for f in families)
    result["relation"] = all_rows
    result["union"] = _summary(all_rows, complete, error, lipschitz)
    return result
