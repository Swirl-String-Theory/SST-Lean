"""Casimir conventions and the four-site spin-geometry certificate."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb

from .network_norm import permutation_sign
from .spin_tree import tree_branches


def casimir(label):
    if type(label) is not int or label < 0:
        raise ValueError("the doubled spin label must be a natural number")
    return Q(label*(label+2), 4)


def dot_norm(first, second):
    casimir(first)
    casimir(second)
    a,b = sorted((Q(first,2), Q(second,2)))
    return a*(b+1)


def casimir_scale_squared(first, second):
    result = casimir(first)*casimir(second)
    if not result:
        raise ValueError("Casimir normalization needs two positive spin labels")
    return result


def twirled_root_weights(first, second, state):
    """Weights of the normalized irrep identities in the two-body twirl."""
    return {branch.root: branch.probability(state) for branch in tree_branches((first,second))}


def reorder_four_sites(perm, axes):
    """Move first factors left, then order second factors by their sites.

    The output records only swaps that may contribute a commutator.
    """
    swaps = 0
    for row, target in enumerate(perm):
        if target > row and axes[target] != axes[row]:
            swaps += 1
    second_axes = tuple(axes[perm.index(site)] for site in range(4))
    return (axes, second_axes), swaps


def determinant_cancellation():
    coefficients = Counter()
    largest = 0
    terms = 0
    for axes,perm in product(product(range(3),repeat=4), permutations(range(4))):
        reordered, swaps = reorder_four_sites(perm, axes)
        largest = max(largest, swaps)
        coefficients[reordered] += permutation_sign(perm)
        terms += 1
    return terms, largest, {key: value for key,value in coefficients.items() if value}


def minor_error(delta, least_scale):
    delta, least_scale = Q(delta), Q(least_scale)
    if delta < 0 or least_scale <= 0:
        raise ValueError("the uncertainty is nonnegative and spin scale is positive")
    return min(Q(1), 96*delta+7776/least_scale)


def fourth_eigenvalue_power_bound(sites, bound):
    """Upper bound on λ₄⁴ from a bound on each principal fourth minor."""
    if sites < 4:
        return Q(0)
    if not 0 <= bound <= 1:
        raise ValueError("the minor bound must lie in [0,1]")
    return comb(sites,4)*bound


def insertion_trace_scale(label):
    return casimir(label)*(label+1)


def signed_insertion_ratio(insertion, empty):
    if not empty:
        raise ValueError("an insertion ratio requires a nonzero closed amplitude")
    return Q(insertion)/Q(empty)
