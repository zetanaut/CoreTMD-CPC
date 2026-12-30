"""CoreTMD. Finite tests of component transport and reuse."""
from .affine import Affine, Mixed, solve_mixed
from .record import refine
from .reuse import Case, Family, Region, Scope, compare
from .study import study, two_scales

from .transport import audit, shear
from .sharing import sharing
from .catalogue import catalogue
from .spin import branches, numerators, spin

__version__ = "0.4.0rc2"
