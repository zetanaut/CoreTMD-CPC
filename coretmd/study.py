"""Finite, single quark, aligned DY/SIDIS products. Exact, dimensionless inputs."""
from copy import deepcopy
from dataclasses import asdict, dataclass
from .assembly import Plan, Slot, Value
from .component import bind, example
from .record import refine
from .reuse import Scope, Family, Case, compare, _name, _number


@dataclass(frozen=True)
class Construction:
    collinear: str
    matching: str
    evolution: str
    restrictions: str
    evidence: str
    selection: str

    def __post_init__(self):
        for v in asdict(self).values():
            _name(v)


def two_scales(states):
    """Each key is one joint state id. Its pair of readings is in reference order."""
    nodes = {"low": {}, "high": {}}
    changes = {}
    for name, (f, a) in states.items():
        f, a = _number(f), _number(a)
        if a <= 0:
            raise ValueError("Nonpositive rapidity multiplier")
        nodes["low"][name] = f
        nodes["high"][name] = a*f
    for name, source, target, back in (("up", "low", "high", "down"),
                                       ("down", "high", "low", "up")):
        changes[name] = dict(source=source, target=target, inverse=back,
                             map={s: s for s in states})
    return refine(nodes, changes)


def _products(c, identifier, U, B, G, a, partner, D):
    slot = Slot("proton u f1, DY past", "fixed x,b at reference", c.collinear,
                c.matching, c.evolution, identifier)
    f = Plan(slot, U, B).assemble(Value(slot, G)).value
    # The same matched scalar multiplier holds after a common linear transform.
    pt = example("f1")
    sign = bind(pt.past, pt.future, pt=pt)
    d = _number(D)
    return f, _number(a), (f*_number(partner), sign*f*d), d*d


def study(families, error=0):
    """Project each complete assignment, then compare with and without partner information."""
    scope = Scope("aligned one flavour", "one fixed node", "reduced products",
                  "common scalar normalization", "(DY, SIDIS)", "reference proton f1")
    states, branches, details, extra = {}, [], {}, {}
    for name, spec in families.items():
        if set(spec) - {"construction", "states", "coverage"}:
            raise ValueError("Unknown family field")
        c = Construction(**spec["construction"])
        details[_name(name)] = asdict(c)
        rows = []
        for sid, inputs in spec["states"].items():
            key = (name, _name(sid))
            label = str(len(states))
            f, a, y, d2 = _products(c, sid, **inputs)
            states[label] = (f, a)
            extra[key] = (label, d2)
            rows.append(Case(sid, y, f))
        branches.append(Family(name, scope, rows, spec.get("coverage")))
    return dict(inputs=deepcopy(families), constructions=details, index=[dict(family=k[0], case=k[1], id=i, D2=d)
                                            for k, (i, d) in extra.items()],
                records=two_scales(states),
                original=compare(branches, error=error),
                augmented=compare(branches, error=error, key=("rates and D squared",
                                  lambda n, row: row.reading+(extra[n, row.identifier][1],))))
