"""Pairing evaluations and orientation checks in the P04 conventions."""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import factorial


def block_matchings(a, b, c):
    """Generate legal pairings by splitting each leg and bijecting the splits."""
    x, y, z = a + b - c, b + c - a, c + a - b
    if min(x, y, z) < 0 or any(v % 2 for v in (x, y, z)):
        return set()
    x, y, z = x // 2, y // 2, z // 2
    result = set()
    for first, second, third in product(permutations(range(a)),
                                       permutations(range(a, a+b)),
                                       permutations(range(a+b, a+b+c))):
        pairs = (*zip(first[:x], second[:x], strict=True),
                 *zip(second[x:], third[:y], strict=True),
                 *zip(first[x:], third[y:], strict=True))
        result.add(tuple(sorted(tuple(sorted(pair)) for pair in pairs)))
    return result


def matching_count(a, b, c):
    doubled = (a+b-c, b+c-a, c+a-b)
    if any(v < 0 or v % 2 for v in doubled):
        return 0
    x, y, z = (v // 2 for v in doubled)
    return factorial(a)*factorial(b)*factorial(c) // (factorial(x)*factorial(y)*factorial(z))


def alternating(i, j):
    return j - i


def pairing_component(pairing, word):
    value = 1
    for i, j in pairing:
        value *= alternating(word[i], word[j])
    return value


@cache
def noncrossing_expansion(pairing):
    """Resolve the first crossing by the alternating-form Plücker relation."""
    for (a, c), (b, d) in combinations(pairing, 2):
        if a < b < c < d:
            rest = tuple(pair for pair in pairing if pair not in ((a, c), (b, d)))
            coefficients = defaultdict(int)
            for resolution in (((a, b), (c, d)), ((a, d), (b, c))):
                for term, value in noncrossing_expansion(tuple(sorted(rest + resolution))):
                    coefficients[term] += value
            return tuple(sorted(coefficients.items()))
    return ((pairing, 1),)


def lower_pair_bar(l, r):
    """Two bent legs of the raw symmetric projector in the P04 loop convention."""
    a, b = l
    c, d = r
    return -(alternating(a,c)*alternating(b,d) + alternating(a,d)*alternating(b,c))


def pair_triangle(x, y, z):
    """Wire each right strand cyclically to the next left strand in (4.16)."""
    j = alternating
    return sum(lower_pair_bar(x,(a,b))*lower_pair_bar(y,(c,d))*lower_pair_bar(z,(e,f))*
               j(b,c)*j(d,e)*j(f,a) for a,b,c,d,e,f in product(range(2),repeat=6))


def rational_rank(rows):
    """Row rank using exact Gaussian elimination."""
    from fractions import Fraction

    pivot_rows = {}
    for row in rows:
        row = list(map(Fraction, row))
        for column in range(len(row)):
            value = row[column]
            if not value:
                continue
            if column not in pivot_rows:
                pivot_rows[column] = [entry / value for entry in row]
                break
            row = [a - value*b for a, b in zip(row, pivot_rows[column], strict=True)]
    return len(pivot_rows)
