"""Exact certificates for Euclidean direction data."""

from fractions import Fraction


def gram_factor(entries):
    """Return weighted rank-one factors G = sum weight * row' * row.

    Eliminating a positive pivot takes a Schur complement by congruence.
    A zero diagonal in a PSD matrix forces the corresponding row to be zero.
    """
    matrix = tuple(tuple(map(Fraction, row)) for row in entries)
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("the Gram matrix must be square")
    if any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        raise ValueError("the Gram matrix must be symmetric")
    factors = []
    for i in range(n):
        pivot = matrix[i][i]
        if pivot < 0 or (not pivot and any(matrix[i])):
            raise ValueError("the Gram matrix must be positive semidefinite")
        if not pivot:
            continue
        row = tuple(entry/pivot for entry in matrix[i])
        factors.append((pivot, row))
        matrix = tuple(tuple(matrix[j][k]-pivot*row[j]*row[k] for k in range(n))
                       for j in range(n))
    return tuple(factors)


def direction_gram(entries):
    matrix = tuple(tuple(row) for row in entries)
    factors = gram_factor(matrix)
    if any(row[i] != 1 for i, row in enumerate(matrix)):
        raise ValueError("unit directions require diagonal one")
    if len(factors) > 3:
        raise ValueError("rank exceeds the three-dimensional direction bound")
    return factors
