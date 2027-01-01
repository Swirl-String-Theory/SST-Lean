"""Exact reference and negative fixtures for the Penrose E1 research tranche."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod
import unittest

from Research.Penrose.matching_diagram import MatchingDiagram
from Research.Penrose.network_norm import Edge, SpinNetwork, couple, isolated, probability, vertex


def pairings(ports):
    if not ports:
        yield ()
        return
    a, *rest = ports
    for i, b in enumerate(rest):
        for tail in pairings(rest[:i] + rest[i + 1 :]):
            yield ((a, b), *tail)


def cycle_lengths(perm):
    """Independent trace reference that follows orbits rather than gluing matchings."""
    used = set()
    for start in range(len(perm)):
        if start in used:
            continue
        point = start
        length = 0
        while point not in used:
            used.add(point)
            point = perm[point]
            length += 1
        yield length


def swap_perm(n, left, right):
    perm = list(range(n))
    perm[left], perm[right] = perm[right], perm[left]
    return tuple(perm)


def convolution(a, b):
    result = defaultdict(int)
    for p, r in a.items():
        for q, s in b.items():
            result[tuple(p[i] for i in q)] += r * s
    return {p: r for p, r in result.items() if r}


def theta_component_norm(x, y, z):
    """Independent symmetric-tensor evaluation via Gaussian monomial weights."""
    terms = {(0,) * 6: 1}
    for degree, left, right in ((x, 0, 2), (y, 2, 4), (z, 4, 0)):
        expanded = defaultdict(int)
        for powers, coefficient in terms.items():
            for negative in range(degree + 1):
                positive = degree - negative
                p = list(powers)
                for i, exponent in ((left, positive), (right + 1, positive),
                                    (left + 1, negative), (right, negative)):
                    p[i] += exponent
                expanded[tuple(p)] += coefficient * (-1) ** negative * comb(degree, negative)
        terms = expanded

    squared_norm = sum(coefficient ** 2 * prod(map(factorial, powers))
                       for powers, coefficient in terms.items())
    return Fraction(squared_norm, prod(map(factorial, (x, y, z))) ** 2)


def matrix_mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True)) for col in zip(*b)) for row in a)


def casimir_reference(a, b):
    """Isolate the spectrum of 4J² on the tensor product of polynomial modules."""
    basis = tuple(product(range(a + 1), range(b + 1)))
    indices = {index: i for i, index in enumerate(basis)}
    dim = len(basis)
    casimir = [[0] * dim for _ in basis]
    for col, (i, j) in enumerate(basis):
        weight = a + b - 2 * (i + j)
        casimir[col][col] = weight ** 2 + 2 * (
            i * (a - i + 1) + (a - i) * (i + 1) + j * (b - j + 1) + (b - j) * (j + 1)
        )
        if i and j < b:
            casimir[indices[i - 1, j + 1]][col] = 4 * i * (b - j)
        if j and i < a:
            casimir[indices[i + 1, j - 1]][col] = 4 * (a - i) * j

    weights = Counter(a + b - 2 * (i + j) for i, j in basis)
    highest = sorted(w for w in weights if w >= 0 and weights[w] > weights[w + 2])
    eye = tuple(tuple(int(i == j) for j in range(dim)) for i in range(dim))
    projectors = {}
    for output in highest:
        eigenvalue = output * (output + 2)
        projector = eye
        for other in highest:
            if other == output:
                continue
            eigenvalue_other = other * (other + 2)
            shifted = tuple(
                tuple(Fraction(casimir[i][j] - eigenvalue_other * eye[i][j], eigenvalue - eigenvalue_other)
                      for j in range(dim)) for i in range(dim)
            )
            projector = matrix_mul(projector, shifted)
        projectors[output] = projector
    metric = tuple(Fraction(1, comb(a, i) * comb(b, j)) for i, j in basis)
    return projectors, tuple(map(tuple, casimir)), eye, metric


class NetworkFixtures(unittest.TestCase):
    def test_source_values(self):
        self.assertEqual(vertex(2, 1, 1).close().signed_value(), -6)
        self.assertEqual(vertex(1, 1, 0).norm(), 2)
        self.assertEqual(vertex(1, 1, 2).norm(), 6)
        for label in range(7):
            self.assertEqual(isolated(label).close().signed_value(), (-1) ** label * (label + 1))
        for x, y, z in product(range(3), repeat=3):
            if x + y + z <= 4:
                theta = vertex(x + z, x + y, y + z)
                self.assertEqual(theta.norm(), theta_component_norm(x, y, z))
        for x, y, z in product(range(5), repeat=3):
            expected = Fraction(factorial(x + y + z + 1), prod(map(factorial, (x, y, z))))
            self.assertEqual(theta_component_norm(x, y, z), expected)

    def test_graph_guards(self):
        bad = vertex(1, 1, 1)
        self.assertEqual(bad.norm(), 0)
        tadpole = SpinNetwork(((0, 1, 2),), (3,), (Edge(0, 1, 1), Edge(2, 3, 2)))
        self.assertEqual(tadpole.norm(), 0)
        self.assertEqual(SpinNetwork().norm(), 1)
        small = vertex(1, 1, 2)
        renamed = small.relabel({port: 200 - port for port in small.port_labels})
        self.assertEqual(renamed.norm(), small.norm())
        self.assertEqual(small.disjoint(isolated(2)).norm(), 18)
        zero = vertex(1, 1, 0).close()
        removable = next(edge for edge in zero.edges if not edge.label)
        self.assertEqual(abs(zero.signed_value()), abs(zero.remove_zero_unit(removable).signed_value()))
        with self.assertRaises(ValueError):
            small.glue(((3, 5),))
        with self.assertRaises(ValueError):
            probability(tadpole.disjoint(isolated(1)), 3, 4, 1)

    def test_raw_normalized_adapter_and_probability(self):
        for a, b, expected in ((1, 1, [Fraction(1, 4), Fraction(3, 4)]),
                               (2, 1, [Fraction(1, 3), Fraction(2, 3)]),
                               (2, 3, [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)])):
            alpha = isolated(a).disjoint(isolated(b))
            left, right = alpha.boundary[1:3]
            outputs = range(abs(a - b), a + b + 1, 2)
            observed = []
            for c in outputs:
                beta, gamma = couple(alpha, left, right, c)
                self.assertEqual(beta.norm(), gamma.norm())
                self.assertEqual(beta.edge_factor * factorial(a) * factorial(b),
                                 alpha.edge_factor * gamma.edge_factor)
                for network in (alpha, beta, gamma):
                    self.assertEqual(network.raw_norm(), network.edge_factor ** 2 * network.norm())
                p = probability(alpha, left, right, c)
                self.assertEqual(p, probability(alpha, left, right, c, raw=True))
                observed.append(p)
                uncorrected = Fraction(beta.raw_norm() * (c + 1), alpha.raw_norm() * gamma.raw_norm())
                self.assertEqual(uncorrected * (factorial(a) * factorial(b)) ** 2, p)
            self.assertEqual(observed, expected)
            self.assertEqual(sum(observed), 1)
        with self.assertRaises(ValueError):
            probability(isolated(1).disjoint(isolated(1)), 1, 2, 1)
        printed = [Fraction(2 * 1 * 2, 4), Fraction(6 * 3 * 6, 4)]
        self.assertEqual(printed, [1, 27])
        self.assertEqual(sum(printed), 28)


class DiagramFixtures(unittest.TestCase):
    def test_typed_gluing(self):
        def all_diagrams(m, n):
            return (MatchingDiagram(m, n, p) for p in pairings(range(m + n)))

        cup = MatchingDiagram(0, 2, ((0, 1),))
        cap = MatchingDiagram(2, 0, ((0, 1),))
        self.assertEqual(cup.then(cap).scalar(-2), -2)
        ident = MatchingDiagram.identity(1)
        self.assertEqual(cup.tensor(ident).then(ident.tensor(cap)), ident)
        self.assertEqual(ident.tensor(cup).then(cap.tensor(ident)), ident)
        with self.assertRaises(ValueError):
            cup.then(ident)
        for p, q in product(all_diagrams(0, 4), all_diagrams(4, 0)):
            self.assertEqual(p.then(q).loops, 2 if p.pairs == q.pairs else 1)
        for m, n, p, q in product(range(4), repeat=4):
            for a, b, c in product(all_diagrams(m, n), all_diagrams(n, p), all_diagrams(p, q)):
                self.assertEqual(a.then(b.then(c)), a.then(b).then(c))
                self.assertEqual(MatchingDiagram.identity(m).then(a), a)
                self.assertEqual(a.then(MatchingDiagram.identity(n)), a)
                self.assertEqual(a.tensor(cup).then(b.tensor(cap)), a.then(b).tensor(cup.then(cap)))

    def test_traces_and_young_word(self):
        for n in range(7):
            cycles = Counter(len(tuple(cycle_lengths(perm))) for perm in permutations(range(n)))
            for nu in (-2, 0, 3, 5):
                self.assertEqual(sum(mult * nu ** k for k, mult in cycles.items()),
                                 prod(nu + i for i in range(n)))
                self.assertEqual(sum(mult * (-1) ** (n - k) * nu ** k for k, mult in cycles.items()),
                                 prod(nu - i for i in range(n)))
        identity = tuple(range(4))
        word = {identity: 1}
        for a, b, sign in ((0, 2, 1), (1, 3, 1), (0, 1, -1), (2, 3, -1)):
            word = convolution(word, {identity: 1, swap_perm(4, a, b): sign})
        self.assertEqual(len(word), 16)
        self.assertEqual(convolution(word, word), {p: 12 * c for p, c in word.items()})


class IndependentHilbertFixtures(unittest.TestCase):
    def test_exact_casimir_projectors_and_graph_weights(self):
        for a, b in ((0, 2), (1, 1), (2, 1), (2, 3)):
            projectors, casimir, eye, metric = casimir_reference(a, b)
            dim = len(eye)
            zero = tuple(tuple(0 for _ in eye) for _ in eye)
            summed = tuple(tuple(sum(p[i][j] for p in projectors.values()) for j in range(dim)) for i in range(dim))
            self.assertEqual(summed, eye)
            alpha = isolated(a).disjoint(isolated(b))
            left, right = alpha.boundary[1:3]
            for c, p in projectors.items():
                self.assertEqual(matrix_mul(p, p), p)
                self.assertEqual(matrix_mul(casimir, p), tuple(tuple(c * (c + 2) * x for x in row) for row in p))
                for i, j in product(range(dim), repeat=2):
                    self.assertEqual(metric[i] * p[i][j], metric[j] * p[j][i])
                for d, q in projectors.items():
                    if c != d:
                        self.assertEqual(matrix_mul(p, q), zero)
                trace = sum(p[i][i] for i in range(dim))
                self.assertEqual(trace, c + 1)
                self.assertEqual(Fraction(trace, dim), probability(alpha, left, right, c))
        projectors, _, _, _ = casimir_reference(1, 1)
        singlet = projectors[0]
        self.assertEqual(sum(matrix_mul(singlet, singlet)[i][i] for i in range(4)), 1)
        self.assertEqual(sum(matrix_mul(projectors[2], singlet)[i][i] for i in range(4)), 0)


if __name__ == "__main__":
    unittest.main()
