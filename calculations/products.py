"""Ordered products, missing channels and fixed coefficients. Exact rational examples."""
from collections import deque
from fractions import Fraction as F
from itertools import product
import json


def positive(value):
    if type(value) not in (str, int, F) or F(value) <= 0:
        raise ValueError("Expected an exact positive value")
    return F(value)


def missing(left, right, edges, start, end, coefficient=1):
    """An edge (i,j,y,k) means y = k*x[i]*x[j]. All labels are strings.
    Return the recovered target, or two assignments witnessing ambiguity.
    """
    left, right = set(left), set(right)
    if left & right or start not in left or end not in right:
        raise ValueError("Expected disjoint vertex sets and opposite endpoints")
    adjacency = {v: [] for v in sorted(left | right)}
    for i, j, y, k in edges:
        if i not in left or j not in right:
            raise ValueError("Bad edge")
        p = positive(y)/positive(k)
        adjacency[i].append((j, p))
        adjacency[j].append((i, p))
    component, values = {}, {}
    for root in adjacency:
        if root in component:
            continue
        component[root], values[root] = root, F(1)
        todo = deque([root])
        while todo:
            i = todo.popleft()
            for j, p in adjacency[i]:
                proposed = p/values[i]
                if j not in values:
                    values[j], component[j] = proposed, root
                    todo.append(j)
                elif values[j] != proposed:
                    raise ValueError("Inconsistent product at "+i+", "+j)
    coeff = positive(coefficient)
    value = coeff*values[start]*values[end]
    if component[start] == component[end]:
        return {"value": value}
    other = dict(values)
    for v in values:
        if component[v] == component[start]:
            other[v] *= F(2) if v in left else F(1, 2)
    return {"examples": [values, other], "targets": [value, coeff*other[start]*other[end]]}


def check(ok):
    if not ok:
        raise ArithmeticError("Product check failed")


def run():
    # Columns X+ = (f, dbar), X- = (fbar, d).
    left, right = ("f", "dbar"), ("fbar", "d")
    def infer(edges, coefficient=1):
        return missing(left, right, edges, "dbar", "d", coefficient)
    data = [("f", "d", 6, 1), ("f", "fbar", 10, 1), ("dbar", "fbar", 35, 1)]
    target = infer(data)["value"]
    check(target == 21)
    weights = [(i,j,y,k) for (i,j,y,_), k in zip(data, [4,1,16])]
    good, bad = [infer(weights, k)["value"] for k in (64, 32)]
    check((good, bad) == (21, F(21,2)))
    delete = infer(data[::2])
    check(delete["targets"][1] == 2*delete["targets"][0])
    for x in delete["examples"]:
        check(all(x[i]*x[j]*k == y for i, j, y, k in data[::2]))
    try:
        infer(data + [("dbar", "d", 20, 1)])
    except ValueError as exc:
        check("Inconsistent product" in str(exc))
    else:
        raise ArithmeticError("Missing cycle violation")
    # Follow the four joint assignments through all three quotients.
    inputs = [(1,1,1,3), (2,F(1,2),F(1,2),6), (1,1,3,1), (1,1,2,2)]
    inputs = [tuple(map(F, row)) for row in inputs]
    matrices = [(f*g,f*d,b*g,b*d) for f,g,d,b in inputs]
    sums = [(2*p,x+y,2*z) for p,x,y,z in matrices]
    fixed = [2*d+b for f,g,d,b in inputs]
    sizes = [len(set(rows)) for rows in (inputs, matrices, sums, [s[:2] for s in sums])]
    check(sizes == [4,3,2,1] and matrices[0] == matrices[1])
    check(sums == [(2,4,6)]*3+[(2,4,8)] and fixed == [5,7,7,6])
    # A finite fixed-partner test. The joint sign has five orbits,
    # whereas independent signs discard the sign of the mixed term.
    grid = list(product((-1,0,1), repeat=2))
    joint = {(x*x, x*y, y*y) for x,y in grid}
    independent = {(abs(x), abs(y)) for x,y in grid}
    check((len(joint), len(independent)) == (5,4))
    return dict(ordered=target, converted=good, inconsistent_normalization=bad,
                disconnected=delete, summed=sums, fixed=fixed, image_counts=sizes,
                joint=len(joint), independent=len(independent))


if __name__ == "__main__":
    print(json.dumps(run(), default=str, indent=2))
