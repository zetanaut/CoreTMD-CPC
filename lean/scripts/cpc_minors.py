"""Regenerate the exact rank witnesses for the three recoil grids.

Pass the root of a CoreTMD-CPC checkout. Only the inputs to the Lean check
use Python arithmetic. Each witness is a left inverse modulo 101.
"""
import argparse
from fractions import Fraction
from math import lcm
from pathlib import Path
import sys


def inverse(matrix, p=101):
    n = len(matrix)
    a = [[x % p for x in row] + [int(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[j], a[k] = a[k], a[j]
        a[j] = [x * pow(a[j][j], -1, p) % p for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [(x - a[i][j]*y) % p for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def minor(model, n):
    u, matrices = model.plan(n)
    theta, _ = model._read("n1_weights.csv", model.WEIGHTS)
    data = model._read("e605_bins.csv", model.BINS)

    # Verify the finite inputs to Recoil.rank_seventeen before exporting
    # the derivative. All checks after quadrature use exact fractions.
    if len(u) != 7 or len(matrices) != 15 or not all(x > 0 for x in u):
        raise ValueError("Expected seven positive area weights and fifteen bins")
    pairs = set()
    for m, j, _, _, sigma, scale in data:
        if m != int(m) or m not in range(5) or j != int(j) or j not in range(15):
            raise ValueError("Invalid mass or bin index")
        # The two further factors in diagnostics.py are the profile norms.
        # Both are checked strictly positive below.
        if sigma <= 0 or Fraction(scale)*Fraction(theta[int(m)])/Fraction(sigma) <= 0:
            raise ValueError("Undefined or nonpositive response weight")
        pairs.add((int(m), int(j)))
    if len(data) != 64 or len(pairs) != 64 or any((m, 0) not in pairs for m in range(5)):
        raise ValueError("Expected 64 distinct rows with a shared first bin")
    if {j for _, j in pairs} != set(range(15)):
        raise ValueError("An unobserved bin would invalidate the rank test")
    for matrix in matrices:
        if (len(matrix) != 7 or any(len(row) != 7 for row in matrix)
                or any(matrix[i][j] != matrix[j][i] for i in range(7) for j in range(7))):
            raise ValueError("Expected symmetric seven-knot matrices")

    def normalized(weights):
        x = model.profile(weights, u)
        norm = sum(a*Fraction(b) for a, b in zip(x, u))
        if len(x) != 7 or norm <= 0 or min(x) <= 0:
            raise ValueError("Invalid profile")
        y = [a/norm for a in x]
        if sum(a*Fraction(b) for a, b in zip(y, u)) != 1:
            raise ValueError("Normalization failed")
        return y
    a, b = normalized(theta[5:30]), normalized(theta[30:])
    if any(model._bilinear(matrices[0], x, y) <= 0 for x, y in ((a,a), (b,b), (a,b))):
        raise ValueError("First-bin positivity failed")
    basis = [[int(i == j) for j in range(7)] for i in range(7)]
    def mv(m, x):
        return [sum(w*v for w, v in zip(row, x)) for row in m]
    rows = []
    for m in matrices[:13]:
        row = mv(m, b) + mv(m, a)[:6]
        scale = lcm(*(x.denominator for x in row))
        scaled = [int(x*scale) for x in row]
        # Cross-check each column against C(e_i,b) or C(a,e_i), including
        # the orientation of the second leg. Drop its last column.
        direct = ([model._bilinear(m, e, b) for e in basis]
                  + [model._bilinear(m, a, e) for e in basis[:6]])
        if scaled != [x*scale for x in direct]:
            raise ValueError("Scaled columns do not match the bilinear differential")
        rows.append(scaled)
    return rows


def array(name, rows):
    return 'def ' + name + ' : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of ![\n  ' + ',\n  '.join(
        '![' + ', '.join(map(str, row)) + ']' for row in rows) + ']\n\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.checkout.resolve()))
    from coretmd import recoil
    print('''module
public import TypedCore.CPC.Minor
/-! First 13 bins, columns 0 through 12 of the unrestricted derivative.
Each row has been multiplied by the least common denominator of its entries. -/
@[expose] public section
namespace TypedCore.CPC.Recoil
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
''')
    for n in (40, 80, 160):
        rows = minor(recoil, n)
        print(array(f'grid{n}', rows) + array(f'inv{n}', inverse(rows)))
        print(f'''theorem nonsingular{n} : (grid{n}.map (Int.castRingHom ℝ)).det ≠ 0 :=
  certify grid{n} inv{n} (by decide +kernel)
''')
    print('end TypedCore.CPC.Recoil')


if __name__ == '__main__':
    main()
