"""Exact recoupling in the weighted monomial basis and independent Racah sums."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import factorial, isqrt, prod

from .spin_tree import inner, tree_branches


@dataclass(frozen=True)
class SignedRoot:
    """Keep the sign when representing a real value by its rational square."""

    sign: int
    square: Q

    @classmethod
    def from_product(cls, scale, radicand=1):
        scale = Q(scale)
        if radicand < 0:
            raise ValueError("the radicand must be nonnegative")
        square = scale**2*radicand
        return cls((1 if scale > 0 else -1) if square else 0, square)

    def rational(self):
        numerator = isqrt(self.square.numerator)
        denominator = isqrt(self.square.denominator)
        if numerator**2 != self.square.numerator or denominator**2 != self.square.denominator:
            raise ValueError("the result has no rational square root")
        return self.sign*Q(numerator,denominator)


def tetrahedral_faces(labels):
    a,b,c,d,e,f = labels
    return ((a,b,c),(a,e,f),(d,b,f),(d,e,c))


def triangle_admissible(a,b,c):
    return (a+b+c)%2 == 0 and abs(a-b) <= c <= a+b


def _validate_labels(labels):
    if len(labels) != 6 or any(type(a) is not int or a < 0 for a in labels):
        raise ValueError("six nonnegative doubled spin labels are required")


def six_j_admissible(labels):
    _validate_labels(labels)
    return all(triangle_admissible(*face) for face in tetrahedral_faces(labels))


def _triangle_factor_squared(a,b,c):
    triangle = ((a+b-c)//2,(a+c-b)//2,(b+c-a)//2)
    return Q(prod(map(factorial, triangle)),factorial((a+b+c)//2+1))


@cache
def wigner_six_j(labels):
    """Racah formula with doubled inputs. Forbidden triangles give zero."""
    if not six_j_admissible(labels):
        return SignedRoot.from_product(0)
    a,b,c,d,e,f = labels
    faces = tetrahedral_faces(labels)
    lower = [sum(face)//2 for face in faces]
    upper = ((a+b+d+e)//2,(a+c+d+f)//2,(b+c+e+f)//2)
    value = sum(Q((-1)**k*factorial(k+1),
                  prod(factorial(k-l) for l in lower)*prod(factorial(u-k) for u in upper))
                for k in range(max(lower), min(upper)+1))
    return SignedRoot.from_product(value, prod(_triangle_factor_squared(*face) for face in faces))


@cache
def sectors(tree):
    groups = {}
    for branch in tree_branches(tree):
        groups.setdefault(branch.root, []).append(branch)
    return {root:tuple(branches) for root,branches in groups.items()}


def overlap(target, source, weight=0):
    """Normalized real overlap of two columns of the same weight."""
    if target.labels != source.labels or target.root != source.root:
        raise ValueError("recoupling requires the same leaves and total spin")
    labels = target.labels
    left, right = target.columns[weight], source.columns[weight]
    norm_product = inner(labels,left,left)*inner(labels,right,right)
    return SignedRoot.from_product(inner(labels,left,right),1/norm_product)


def change_coordinates(target, source, weight=0):
    """Rational matrix from source to target in the unnormalized bases."""
    if not target or not source or len(target) != len(source):
        raise ValueError("recoupling requires complete bases of equal dimension")
    labels, root = target[0].labels, target[0].root
    if any(b.labels != labels or b.root != root for b in (*target,*source)):
        raise ValueError("recoupling requires the same leaves and total spin")
    rows = []
    for branch in target:
        v = branch.columns[weight]
        norm = inner(labels,v,v)
        rows.append(tuple(inner(labels,v,old.columns[weight])/norm for old in source))
    return tuple(rows)


def wigner_overlap(a,b,c,root,x,y):
    six = wigner_six_j((a,b,x,c,root,y))
    return SignedRoot(six.sign*(-1)**((a+b+c+root)//2),six.square*(x+1)*(y+1))
