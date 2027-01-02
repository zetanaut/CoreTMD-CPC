"""Turn exact solver outputs into Lean identities over the reals.

With no JSON argument, check the trial rates, two branch tests and the affine example.
An optional input file uses the same left/right schema as examples/affine.json.
"""
import argparse
from fractions import Fraction
import json
import re
from pathlib import Path
import sys


def number(q):
    q = Fraction(q)
    return f"({q.numerator} / {q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def dot(row, variables):
    if len(row) != len(variables):
        raise ValueError("Incorrect dimension")
    return '(' + (' + '.join(f'{number(a)} * {x}' for a, x in zip(row, variables) if a)
                  or '(0 : ℝ)') + ')'


def linear(matrix, variables):
    return [dot(row, variables) for row in matrix]


def assertion(name, equations, variables=()):
    if not equations:
        print(f'theorem {name} : True := by trivial\n')
        return
    used = set(re.findall(r'\bx[0-9]+\b', ' '.join(equations)))
    variables = [v for v in variables if v in used]
    bound = ' (' + ' '.join(variables) + ' : ℝ)' if variables else ''
    print(f'theorem {name}{bound} :')
    print('    ' + ' ∧\n    '.join(equations) + ' := by')
    if len(equations) > 1:
        print('  refine ⟨' + ','.join(['?_']*len(equations)) + '⟩')
    for eq in equations:
        tactic = 'ring' if re.search(r'\bx[0-9]+\b', eq) else 'norm_num'
        print(('  · ' if len(equations) > 1 else '  ') + tactic)
    print()


def equations(lhs, rhs):
    if len(lhs) != len(rhs):
        raise ValueError("Incomplete certificate")
    return [f'{a} = {b}' for a,b in zip(lhs,rhs)]


def emit(name, left, right, solve):
    result = solve(left, right)
    if not result.verify(left, right):
        raise ValueError("Python certificate failed")
    # Build the equations from the two public inputs, independently of _system.
    L = [x + tuple(-v for v in y) for x,y in zip(left.B, right.B)]
    d = [number(y-x) for x,y in zip(left.b, right.b)]
    m = left.m + tuple(-v for v in right.m)
    gamma = number(left.c-right.c)
    x = [f'x{i}' for i in range(len(m))]
    lx = linear(L, x)
    print(f'/- {name} — {result.status} -/')
    if result.status == 'empty':
        assertion(name+'_empty', [dot(result.dual,lx)+' = 0',dot(result.dual,d)+' = 1'], x)
        return
    assertion(name+'_origin', equations(linear(L,list(map(number,result.origin))), d))
    assertion(name+'_inverse', equations(linear(L,linear(result.G,lx)),lx),x)
    if result.status == 'agree':
        assertion(name+'_agree', [dot(result.dual,lx)+' = '+dot(m,x),
                  dot(result.dual,d)+' + '+gamma+' = 0',
                  number(result.intercept)+' = '+number(left.c)+' - '+
                  dot(result.dual,list(map(number,left.b)))],x)
    elif result.status == 'disagree':
        w = list(map(number,result.witness))
        assertion(name+'_disagree',equations(linear(L,w),d)+[dot(m,w)+' + '+gamma+' ≠ 0'])
    else:
        raise ValueError("Unknown status")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('json_file', type=Path, nargs='?')
    args = parser.parse_args()
    sys.path.insert(0, str(args.checkout.resolve()))
    from coretmd.affine import Affine, solve_mixed
    print('''module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
/-! Exact real identities for certificates returned by the Python solver. -/
@[expose] public section
namespace TypedCore.CPC.Examples
''')
    if not args.json_file:
        plan = Affine(((1,0),(0,1),(1,1)), (0,0,0), (0,0))
        for a in (1,2):
            point = Affine(((),(),()), (1,Fraction(2,a),Fraction(8,a*a)), ())
            emit(f'rate{a}',plan,point,solve_mixed)
        # Both targets equal 2y+1, despite different coordinates and offsets.
        left = Affine(((1,0),), (1,), (2,0), 3)
        right = Affine(((2,),), (0,), (4,), 1)
        emit('common_row',left,right,solve_mixed)
        # The target difference is zero at the solver's origin. An invisible
        # second coordinate supplies the counterexample to agreement.
        free = Affine(left.B, left.b, (2,1), left.c)
        emit('free_direction',free,right,solve_mixed)
    data = json.loads((args.json_file or args.checkout / 'examples/affine.json').read_text())
    emit('comparison',Affine(**data['left']),Affine(**data['right']),solve_mixed)
    print('end TypedCore.CPC.Examples')


if __name__ == '__main__':
    main()
