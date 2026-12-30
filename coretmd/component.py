"""Bind a scalar quark TMD PDF to two declared uses, conditional on a PT premise.

Scope: leading twist, standard past (DY) and future (current SIDIS) staples.
The scalar functions use the same spin, epsilon and k_T convention after the
spin transformation. Other gauge paths, FFs and full asymmetries are outside
the two projections implemented here. Physical inputs are supplied by the user.
"""
from dataclasses import dataclass, fields, replace
from math import isfinite


@dataclass(frozen=True)
class Component:
    hadron: str
    species: str
    projection: str
    link: str
    grid: str                # ordered (x, k_T) nodes, including units
    mu: float                # GeV
    zeta: float              # GeV^2
    regulator: str
    renormalization: str
    subtraction: str
    conventions: str         # spin, transverse momentum and epsilon_T

    def __post_init__(self):
        for f in fields(self):
            value = getattr(self, f.name)
            if f.name in ("mu", "zeta"):
                if type(value) not in (float, int) or not isfinite(value) or value <= 0:
                    raise ValueError("invalid scale " + f.name)
            elif not isinstance(value, str) or not value.strip():
                raise ValueError("missing " + f.name)
        if self.species not in "u d s c b t ubar dbar sbar cbar bbar tbar".split():
            raise ValueError("expected a quark or antiquark species")
        if self.projection not in ("f1", "f1Tperp") or self.link not in ("past", "future"):
            raise ValueError("unsupported scalar projection or staple")


@dataclass(frozen=True)
class MatchedPT:
    """The caller affirms the PT hypotheses for this particular matched pair."""
    past: Component
    future: Component
    basis: str

    def __post_init__(self):
        if not isinstance(self.basis, str) or not self.basis.strip():
            raise ValueError("supply the physical basis for the matched pair")
        if self.past.link != "past" or self.future.link != "future":
            raise ValueError("expected the corresponding past and future staples")
        for f in fields(Component):
            if f.name != "link" and getattr(self.past, f.name) != getattr(self.future, f.name):
                raise ValueError("different " + f.name)


def bind(source, target, *, pt=None):
    """Return the multiplier on each scalar value, with no implicit conversion."""
    if not isinstance(source, Component) or not isinstance(target, Component):
        raise TypeError("supply Component objects")
    if source == target:
        return 1
    if not isinstance(pt, MatchedPT) or (source, target) not in (
            (pt.past, pt.future), (pt.future, pt.past)):
        raise ValueError("no matching conversion for these components")
    return 1 if source.projection == "f1" else -1


def example(projection="f1"):
    past = Component("proton", "u", projection, "past", "same x and k_T grid in GeV",
                     2., 4., "R", "UV", "soft", "common spin, k_T and epsilon_T")
    future = replace(past, link="future")
    return MatchedPT(past, future, "PT in the declared matched prescription")
