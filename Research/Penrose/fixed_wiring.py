"""P05 fixed-wiring tensors and their relation to the P04 vertex sum."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

from .network_norm import couple


def strand_counts(a, b, c):
    doubled = (a+b-c, b+c-a, c+a-b)
    if any(n < 0 or n % 2 for n in doubled):
        raise ValueError("the vertex is not admissible")
    return tuple(n // 2 for n in doubled)


def fixed_theta(a, b, c):
    """Squared norm after applying the three normalized edge symmetrizers."""
    x, y, z = strand_counts(a, b, c)
    coefficients = defaultdict(int)
    for i, j, k in product(range(x+1), range(y+1), range(z+1)):
        weights = (i+z-k, x-i+j, y-j+k)
        coefficients[weights] += (-1)**(i+j+k)*comb(x,i)*comb(y,j)*comb(z,k)
    return sum(Fraction(value**2, comb(a,h)*comb(b,i)*comb(c,j))
               for (h,i,j), value in coefficients.items())


def theta_factorials(a, b, c):
    counts = strand_counts(a, b, c)
    return Fraction(prod(map(factorial, counts))*factorial(sum(counts)+1),
                    prod(map(factorial, (a,b,c))))


def fixed_network_norm(graph):
    """Use the verified scalar change of normalization on the P04 evaluator."""
    labels = graph.port_labels
    boundary = prod(factorial(labels[p]) for p in graph.boundary)
    try:
        stabilizers = prod(prod(map(factorial, strand_counts(*(labels[p] for p in v))))
                           for v in graph.vertices)
    except ValueError:
        return Fraction(0)
    return Fraction(stabilizers**2*boundary, graph.edge_factor**2)*graph.norm()


def fusion_probability(state, left, right, root):
    output, vertex = couple(state, left, right, root)
    denominator = fixed_network_norm(state)*fixed_network_norm(vertex)
    if not denominator:
        raise ValueError("the signed ratio requires nonzero admissible input and vertex norms")
    return (root+1)*fixed_network_norm(output)/denominator
