"""Exact comparison of two affine observation plans on unrestricted real spaces.

Rational inputs. Columns can be different across plans. Observation rows
must be in the same order and units. No tolerances or inequality constraints.
"""
from dataclasses import dataclass, asdict
from fractions import Fraction as F
from typing import Optional


def _rational(x):
    if type(x) not in (int, str, F):
        raise TypeError("Use integers, rational strings or Fractions")
    return F(x)


def _row(row):
    if not isinstance(row, (list, tuple)):
        raise TypeError("Expected a list or tuple")
    return tuple(map(_rational, row))


def _dot(a, b):
    if len(a) != len(b):
        raise ValueError("Mismatched dimensions")
    return sum((x*y for x, y in zip(a, b)), F(0))


def _apply(A, x):
    return tuple(_dot(row, x) for row in A)


def _combine(w, A, n):
    """Linear combination of rows of A, including the empty sum in R^n."""
    return tuple(_dot(w, [row[j] for row in A]) for j in range(n))


def _subtract(a, b):
    return tuple(x-y for x, y in zip(a, b))


@dataclass(frozen=True)
class Affine:
    """Predictions Bz+b, scalar target mz+c. The length of m sets dim(z)."""
    B: tuple
    b: tuple
    m: tuple
    c: F = F(0)

    def __post_init__(self):
        if not isinstance(self.B, (list, tuple)):
            raise TypeError("Expected a matrix of rows")
        object.__setattr__(self, "B", tuple(map(_row, self.B)))
        object.__setattr__(self, "b", _row(self.b))
        object.__setattr__(self, "m", _row(self.m))
        object.__setattr__(self, "c", _rational(self.c))
        if len(self.B) != len(self.b) or any(len(r) != len(self.m) for r in self.B):
            raise ValueError("Expected B with len(b) rows of length len(m)")

    def evaluate(self, z):
        z = _row(z)
        return tuple(_dot(row, z)+k for row, k in zip(self.B, self.b)), _dot(self.m, z)+self.c


def _system(i, j):
    if len(i.b) != len(j.b):
        raise ValueError("Observation plans have different numbers of rows")
    L = tuple(a + tuple(-x for x in b) for a, b in zip(i.B, j.B))
    m = i.m + tuple(-x for x in j.m)
    return L, _subtract(j.b, i.b), m, i.c-j.c


@dataclass(frozen=True)
class Mixed:
    """For a nonempty overlap, all mixed lifts are origin + (I-G L)t.

    empty: dual annihilates L and sends d to 1.
    agree: dual is a common prediction row, with common intercept.
    disagree: witness concatenates two parameters with different targets.
    """
    status: str
    origin: Optional[tuple] = None
    G: Optional[tuple] = None
    dual: Optional[tuple] = None
    intercept: Optional[F] = None
    witness: Optional[tuple] = None

    def verify(self, i, j):
        """Check the identities in the certificate without repeating elimination."""
        L, d, m, c = _system(i, j)
        n, r = len(m), len(d)

        def row(v, size):
            return isinstance(v, tuple) and len(v) == size and all(type(x) is F for x in v)

        if self.status == "empty":
            return (self.origin is self.G is self.intercept is self.witness is None
                    and row(self.dual, r) and not any(_combine(self.dual, L, n))
                    and _dot(self.dual, d) == 1)
        if not (row(self.origin, n) and _apply(L, self.origin) == d
                and isinstance(self.G, tuple) and len(self.G) == n
                and all(row(g, r) for g in self.G)):
            return False
        # L G L = L implies im(I-G L) = ker L.
        if any(_combine(_combine(a, self.G, r), L, n) != a for a in L):
            return False
        if self.status == "agree":
            return (self.witness is None and row(self.dual, r)
                    and _combine(self.dual, L, n) == m and _dot(self.dual, d)+c == 0
                    and type(self.intercept) is F and self.intercept == i.c-_dot(self.dual, i.b))
        return (self.status == "disagree" and self.dual is self.intercept is None
                and row(self.witness, n) and _apply(L, self.witness) == d
                and _dot(m, self.witness)+c != 0)


def solve_mixed(i, j):
    """Solve equal-prediction equations and certify empty, agree or disagree."""
    L, d, m, c = _system(i, j)
    n, r = len(m), len(d)
    # Reduce [L | I] on the first n columns, retaining the row operations.
    a = [list(v) + [F(int(k == t)) for t in range(r)] for k, v in enumerate(L)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        p = next((s for s in range(k, r) if a[s][col]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        a[k] = [x/a[k][col] for x in a[k]]
        for s in range(r):
            if s != k and a[s][col]:
                scale = a[s][col]
                a[s] = [x-scale*y for x, y in zip(a[s], a[k])]
        pivots.append(col)
    U = [tuple(line[n:]) for line in a]
    for h in U[len(pivots):]:
        val = _dot(h, d)
        if val:
            return Mixed("empty", dual=tuple(x/val for x in h))

    G = [(F(0),)*r]*n
    for col, h in zip(pivots, U):
        G[col] = h
    G = tuple(G)
    z = _apply(G, d)
    if _dot(m, z)+c:
        return Mixed("disagree", z, G, witness=z)
    w = _combine(m, G, r)
    residual = _subtract(m, _combine(w, L, n))
    for k, value in enumerate(residual):
        if value:
            # Add column k of I-G L. The target difference changes by value.
            col = tuple(line[k] for line in L)
            witness = tuple(x+int(t == k)-_dot(g, col) for t, (x, g) in enumerate(zip(z, G)))
            return Mixed("disagree", z, G, witness=witness)
    return Mixed("agree", z, G, dual=w, intercept=i.c-_dot(w, i.b))


def affine(left, right):
    """JSON interface with a check of the returned certificate."""
    i, j = Affine(**left), Affine(**right)
    result = solve_mixed(i, j)
    if not result.verify(i, j):
        raise ArithmeticError("Mixed certificate failed")
    output = asdict(result)
    if result.witness is not None:
        k = len(i.m)
        y, x = i.evaluate(result.witness[:k])
        _, z = j.evaluate(result.witness[k:])
        output.update(predictions=y, targets=(x, z))
    return output
