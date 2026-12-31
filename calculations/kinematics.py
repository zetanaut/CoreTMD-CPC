"""Check the leading-power scale condition. Energies in GeV."""
import json
from math import sqrt


def coverage(dy=38.8, annihilation=10.58, x=0.1):
    """Kinematics only. No acceptance, nuclear or rank assumptions are tested."""
    product = dy * annihilation
    if not (0 < x < 1 and dy > 0 and annihilation > 0):
        raise ValueError("Use positive energies and 0 < x < 1")
    return {
        "product_GeV2": product,
        "Q_S_GeV": sqrt(x * product),
        "y_ep": {str(e): product / e**2 for e in (28.6, 140.7)},
        "y_fixed_target": {str(e): product / (2 * .938 * e) for e in (27.6, 160)},
    }


if __name__ == "__main__":
    print(json.dumps(coverage(), indent=2))
