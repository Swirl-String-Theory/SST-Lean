"""Coherent-probe and spin-dot reference calculations in rational arithmetic."""

from collections import defaultdict
from fractions import Fraction
from math import comb

from .spin_tree import tree_branches


def _overlap(q):
    q = Fraction(q)
    if not 0 <= q <= 1:
        raise ValueError("the squared overlap must be in [0,1]")
    return q


def probe_dicke(n, q):
    q = _overlap(q)
    return q + (1-q)*Fraction(1, n+1)


def probe_coset(n, q):
    q = _overlap(q)
    return sum((1, *(q for _ in range(n)))) / Fraction(n+1)


def probe_projector(n, q):
    q = _overlap(q)
    upper = next(branch for branch in tree_branches((n, 1)) if branch.root == n+1)
    return q*upper.probability({(0, 0): 1}) + (1-q)*upper.probability({(0, 1): 1})


def probe_mixed(n):
    upper = next(branch for branch in tree_branches((n, 1)) if branch.root == n+1)
    return sum(upper.probability({(i, 0): 1}) for i in range(n+1)) / (n+1)


def invert_probe(n, probability):
    if n <= 0 or not Fraction(1, n+1) <= probability <= 1:
        raise ValueError("the inversion requires positive spin and an admissible probability")
    return ((n+1)*probability - 1) / Fraction(n)


def spin_dot_column(a, b, i, j):
    """Column of L·K via LzKz + (L+K- + L-K+)/2."""
    column = {(i, j): Fraction((a-2*i)*(b-2*j), 4)}
    if i and j < b:
        column[i-1, j+1] = Fraction(i*(b-j), 2)
    if i < a and j:
        column[i+1, j-1] = Fraction((a-i)*j, 2)
    return column


def _matrix_diagonal_moments(a, b, weighted_indices):
    mean = second = Fraction()
    for (i, j), weight in weighted_indices:
        diagonal = spin_dot_column(a, b, i, j)
        mean += weight*diagonal[i, j]
        second += weight*sum(value*spin_dot_column(a, b, k, l).get((i, j), 0)
                             for (k, l), value in diagonal.items())
    return mean, second


def spin_dot_moments(a, b, t=None):
    """Mean and variance of the normalized spin-dot observable.

    The first coherent spin is highest weight. Conservation of total weight
    diagonalizes its matrix elements in the right magnetic index for C and C².
    The mean is returned as a rational numerator and squared denominator.
    """
    if min(a, b) <= 0:
        raise ValueError("both spins must be positive")
    if t is None:
        weights = (((i, j), Fraction(1, (a+1)*(b+1)))
                   for i in range(a+1) for j in range(b+1))
    else:
        q = _overlap((Fraction(t)+1)/2)
        weights = (((0, j), comb(b, j)*q**(b-j)*(1-q)**j) for j in range(b+1))
    mean, second = _matrix_diagonal_moments(a, b, weights)
    scale_sq = Fraction(a*(a+2)*b*(b+2), 16)
    return (mean, scale_sq), (second-mean**2)/scale_sq


def spin_dot_spectrum(a, b):
    """Eigenvalues of the unscaled spin-dot operator by root channel."""
    if min(a, b) <= 0:
        raise ValueError("both spins must be positive")
    return {r: Fraction(r*(r+2)-a*(a+2)-b*(b+2), 8)
            for r in range(abs(a-b), a+b+1, 2)}


def apply_spin_dot(a, b, vector):
    result = defaultdict(Fraction)
    for (i, j), coefficient in vector.items():
        for key, entry in spin_dot_column(a, b, i, j).items():
            result[key] += entry*coefficient
    return {key: value for key, value in result.items() if value}
