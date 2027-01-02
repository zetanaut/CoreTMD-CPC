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
    def normalized(weights):
        x = model.profile(weights, u)
        norm = sum(a*Fraction(b) for a, b in zip(x, u))
        return [a/norm for a in x]
    a, b = normalized(theta[5:30]), normalized(theta[30:])
    def mv(m, x):
        return [sum(w*v for w, v in zip(row, x)) for row in m]
    rows = []
    for m in matrices[:13]:
        row = mv(m, b) + mv(m, a)[:6]
        scale = lcm(*(x.denominator for x in row))
        rows.append([int(x*scale) for x in row])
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
