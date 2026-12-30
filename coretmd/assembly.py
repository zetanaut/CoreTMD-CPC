"""Exact scalar checks for assembly, before interpolation or integration."""
from dataclasses import asdict, dataclass, replace
from .reuse import _name, _number


@dataclass(frozen=True)
class Slot:
    component: str     # full operator definition including staple
    coordinate: str    # arguments, units and scale pair
    collinear: str     # set, species and member
    matching: str      # coefficients, truncation and large-b continuation
    evolution: str     # law, prescription and reference
    joint: str         # common assignment / replica
    role: str = "residual"

    def __post_init__(self):
        for x in asdict(self).values():
            _name(x)
        if self.role not in ("residual", "full"):
            raise ValueError("Unsupported role")


@dataclass(frozen=True)
class Value:
    slot: Slot
    value: object

    def __post_init__(self):
        if not isinstance(self.slot, Slot):
            raise TypeError("Expected a Slot")
        object.__setattr__(self, "value", _number(self.value))


@dataclass(frozen=True)
class Plan:
    """U and B are supplied for the declared slot at one node."""
    required: Slot
    U: object
    B: object

    def __post_init__(self):
        if self.required.role != "residual":
            raise ValueError("A plan requires a residual")
        for k in ("U", "B"):
            object.__setattr__(self, k, _number(getattr(self, k)))

    def assemble(self, G):
        if G.slot != self.required:
            fields = [k for k, x in asdict(self.required).items() if getattr(G.slot, k) != x]
            raise ValueError("Mismatched " + ", ".join(fields))
        return Value(replace(self.required, role="full"), self.U*self.B*G.value)


def compatible_residuals(full, plans):
    """Identifiers of complete candidate vectors preserving a list of full leg values.

    plans contains pairs (Plan, candidate row of Value objects). Coordinate
    identities are checked. Matching and collinear inputs may change.
    New U and B are fixed per coordinate across this candidate list.
    For member-dependent U or B call assemble with each member's own plan.
    """
    full, plans = tuple(full), tuple(plans)
    if not full or len(plans) != len(full):
        raise ValueError("Expected one plan per coordinate")
    allowed = None
    identifiers = None
    for old, (plan, candidates) in zip(full, plans):
        if (old.slot.role != "full" or old.slot.component != plan.required.component
                or old.slot.coordinate != plan.required.coordinate):
            raise ValueError("Align the full components and arguments first")
        row = {v.slot.joint: v for v in candidates}
        if len(row) != len(candidates) or (identifiers is not None and row.keys() != identifiers):
            raise ValueError("Supply the same distinct assignment identifiers at each coordinate")
        identifiers = row.keys()
        ok = set()
        for name, v in row.items():
            trial = replace(plan, required=replace(plan.required, joint=name))
            if trial.assemble(v).value == old.value:
                ok.add(name)
        allowed = ok if allowed is None else allowed & ok
    if len({v.slot.joint for v in full}) != 1:
        raise ValueError("Mixed old assignments")
    return sorted(allowed)


def pion_node(z, transverse, density, *, convention):
    """Return q_T and density per d^2 P_hT. The density is evaluated at that q_T."""
    z, p, d = map(_number, (z, transverse, density))
    if not 0 < z <= 1 or p < 0:
        raise ValueError("Require 0 < z <= 1 and P_hT >= 0")
    if convention == "D":
        return p/z, d/(z*z)
    if convention == "Dtilde":
        return p/z, d
    raise ValueError("Use D or Dtilde")


def contract(root_h, left, right, *, absorbed, external):
    """Single positive hard factor. Values in both legs already follow 'absorbed'."""
    h = _number(root_h)
    if h <= 0 or type(absorbed) is not bool or type(external) is not bool or absorbed == external:
        raise ValueError("Allocate the hard factor exactly once")
    return _number(left)*_number(right)*(h*h if external else 1)
