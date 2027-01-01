"""Exact Clebsch–Gordan maps in the symmetric monomial basis.

The squared length of x^(n-i)y^i is 1/binomial(n,i). This retains the
Hilbert adjoints and projection weights without introducing square roots.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, prod


def _weight(labels, key):
    return Fraction(1, prod(comb(n, i) for n, i in zip(labels, key, strict=True)))


def inner(labels, left, right):
    return sum(value * right.get(key, 0) * _weight(labels, key) for key, value in left.items())


def lower_pair(a, b, coefficients):
    result = defaultdict(Fraction)
    for (i, j), coefficient in coefficients.items():
        if i < a:
            result[i+1, j] += (a-i)*coefficient
        if j < b:
            result[i, j+1] += (b-j)*coefficient
    return result


def cg_columns(a, b, root):
    """Intertwiner columns with scale fixed by the determinant highest weight."""
    depth = a+b-root
    if depth < 0 or depth % 2 or depth // 2 > min(a, b):
        raise ValueError("inadmissible output spin")
    depth //= 2
    current = {(i, depth-i): Fraction((-1)**i * comb(depth, i)) for i in range(depth+1)}
    for k in range(root + 1):
        yield dict(current)
        if k != root:
            current = {key: value/(root-k) for key, value in lower_pair(a, b, current).items()}


@dataclass(frozen=True)
class Branch:
    labels: tuple[int, ...]
    path: tuple
    root: int
    columns: tuple[dict, ...]

    def apply(self, vector):
        result = defaultdict(Fraction)
        for column in self.columns:
            coefficient = inner(self.labels, column, vector) / inner(self.labels, column, column)
            for key, value in column.items():
                result[key] += value * coefficient
        return {key: value for key, value in result.items() if value}

    def probability(self, vector):
        norm = inner(self.labels, vector, vector)
        if not norm:
            raise ValueError("the input state has zero norm")
        projected = self.apply(vector)
        return inner(self.labels, projected, projected) / norm


def _combine(left, right, coefficients):
    result = defaultdict(Fraction)
    for (i, j), coefficient in coefficients.items():
        for first, a in left.columns[i].items():
            for second, b in right.columns[j].items():
                result[first + second] += coefficient * a * b
    return {key: value for key, value in result.items() if value}


def tree_branches(tree):
    """A fixed binary shape, with doubled-spin natural numbers at its leaves."""
    if type(tree) is int and tree >= 0:
        return (Branch((tree,), (), tree, tuple({(i,): 1} for i in range(tree+1))),)
    if not isinstance(tree, tuple) or len(tree) != 2:
        raise ValueError("expected a nonnegative leaf or an ordered pair of subtrees")
    result = []
    for left, right in product(tree_branches(tree[0]), tree_branches(tree[1])):
        a, b = left.root, right.root
        for root in range(abs(a-b), a+b+1, 2):
            columns = tuple(_combine(left, right, c) for c in cg_columns(a, b, root))
            result.append(Branch(left.labels+right.labels, (left.path, right.path, root), root, columns))
    return tuple(result)


def input_basis(labels):
    return product(*(range(n+1) for n in labels))


def mixed_probability(branch):
    return Fraction(branch.root+1, prod(n+1 for n in branch.labels))
