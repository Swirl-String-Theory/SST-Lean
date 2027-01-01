"""Exact reference evaluator for Penrose's oriented trivalent spin networks."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod

from .matching_diagram import components


def permutation_sign(values: tuple[int, ...]) -> int:
    return (-1) ** sum(a > b for a, b in combinations(values, 2))


@cache
def _vertex_matchings(a: int, b: int, c: int) -> tuple:
    """Use a cyclic sequence of strand ends, with the three legs consecutive."""
    legs = tuple(leg for leg, size in enumerate((a, b, c)) for _ in range(size))

    def pair(remaining):
        if not remaining:
            yield ()
            return
        left, *tail = remaining
        for i, right in enumerate(tail):
            if legs[left] != legs[right]:
                for rest in pair(tail[:i] + tail[i + 1 :]):
                    yield ((left, right), *rest)

    def signed(pairs):
        crossings = sum(a < c < b < d for (a, b), (c, d) in combinations(pairs, 2))
        return (-1) ** crossings, pairs

    if max(a, b, c) * 2 > a + b + c or (a + b + c) % 2:
        return ()
    return tuple(signed(pairs) for pairs in pair(list(range(len(legs)))))


def _closed_permutation_cycles(perm: tuple[int, ...]) -> int:
    return sum(1 for _ in components(enumerate(perm)))


@cache
def _raw_circle(label: int) -> int:
    # P03's straight bar expands into the signed permutation sum. The cyclic
    # closures include fixed points, and the empty edge has value one.
    return sum(
        permutation_sign(perm) * (-2) ** _closed_permutation_cycles(perm)
        for perm in permutations(range(label))
    )


@dataclass(frozen=True)
class Edge:
    first: int
    second: int
    label: int


@dataclass(frozen=True)
class SpinNetwork:
    """A cyclically ordered multigraph with ordered boundary and isolated circles."""

    vertices: tuple[tuple[int, int, int], ...] = ()
    boundary: tuple[int, ...] = ()
    edges: tuple[Edge, ...] = ()
    circles: tuple[int, ...] = ()

    def __post_init__(self):
        vertex_ports = tuple(port for vertex in self.vertices for port in vertex)
        ports = vertex_ports + self.boundary
        ends = tuple(port for edge in self.edges for port in (edge.first, edge.second))
        if any(len(vertex) != 3 for vertex in self.vertices):
            raise ValueError("a vertex must have three ports")
        if len(set(ports)) != len(ports) or len(set(ends)) != len(ends) or set(ports) != set(ends):
            raise ValueError("each port must belong to exactly one edge and one vertex or boundary")
        if any(type(n) is not int or n < 0 for n in self.labels):
            raise ValueError("expected natural spin labels")

    @property
    def labels(self) -> tuple[int, ...]:
        return tuple(edge.label for edge in self.edges) + self.circles

    @property
    def edge_factor(self) -> int:
        return prod(map(factorial, self.labels))

    @property
    def port_labels(self) -> dict[int, int]:
        return {p: edge.label for edge in self.edges for p in (edge.first, edge.second)}

    def relabel(self, names: Mapping[int, int]) -> SpinNetwork:
        return SpinNetwork(
            tuple(tuple(names[p] for p in v) for v in self.vertices),
            tuple(names[p] for p in self.boundary),
            tuple(Edge(names[e.first], names[e.second], e.label) for e in self.edges),
            self.circles,
        )

    def disjoint(self, other: SpinNetwork) -> SpinNetwork:
        start = max(self.port_labels, default=-1) + 1
        renamed = other.relabel({port: start + i for i, port in enumerate(other.port_labels)})
        return SpinNetwork(
            self.vertices + renamed.vertices,
            self.boundary + renamed.boundary,
            self.edges + renamed.edges,
            self.circles + renamed.circles,
        )

    def glue(self, joins: tuple[tuple[int, int], ...]) -> SpinNetwork:
        """Join named free ports. Compose all projectors on each resulting edge."""
        return self._glue(joins)[0]

    def _glue(self, joins: tuple[tuple[int, int], ...]) -> tuple[SpinNetwork, int]:
        labels = self.port_labels
        boundary = set(self.boundary)
        joined = tuple(p for pair in joins for p in pair)
        if len(joined) != len(set(joined)) or not set(joined) <= boundary:
            raise ValueError("gluing requires distinct boundary ports")
        if any(labels[a] != labels[b] for a, b in joins):
            raise ValueError("gluing requires equal spin labels")

        # Use the input port order to name the effective edges deterministically.
        order = {p: i for i, p in enumerate(labels)}
        survivors = set(labels) - set(joined)
        edges = []
        circles = list(self.circles)
        raw_factor = 1
        links = [(e.first, e.second) for e in self.edges]
        for component in components([*links, *joins]):
            label = labels[next(iter(component))]
            # A component has one effective bar and one pair of ports per
            # original bar. Every composed raw bar contributes one factorial.
            raw_factor *= factorial(label) ** (len(component) // 2 - 1)
            live = sorted(component & survivors, key=order.__getitem__)
            if live:
                first, second = live
                edges.append(Edge(first, second, label))
            else:
                circles.append(label)
        edges.sort(key=lambda edge: order[edge.first])
        return SpinNetwork(
            self.vertices, tuple(p for p in self.boundary if p in survivors), tuple(edges),
            tuple(sorted(circles)),
        ), raw_factor

    def close(self) -> SpinNetwork:
        return self._close()[0]

    def _close(self) -> tuple[SpinNetwork, int]:
        other = self.disjoint(self)
        pairs = tuple(zip(self.boundary, other.boundary[len(self.boundary) :], strict=True))
        return other._glue(pairs)

    def remove_zero_unit(self, edge: Edge) -> SpinNetwork:
        """Delete an internal zero edge between two distinct vertices and splice both."""
        if edge not in self.edges or edge.label != 0:
            raise ValueError("expected an existing zero edge")
        at = {port: vertex for vertex in self.vertices for port in vertex}
        left, right = at.get(edge.first), at.get(edge.second)
        if left is None or right is None or left == right:
            raise ValueError("expected two distinct trivalent endpoints")
        joins = (tuple(p for p in left if p != edge.first), tuple(p for p in right if p != edge.second))
        opened = SpinNetwork(
            tuple(v for v in self.vertices if v not in (left, right)),
            self.boundary + joins[0] + joins[1],
            tuple(e for e in self.edges if e != edge),
            self.circles,
        )
        return opened.glue(joins)

    def _raw_value(self) -> int:
        if self.boundary:
            raise ValueError("evaluate a closed network or take the doubled norm")

        labels = self.port_labels
        edge_links = tuple(
            ((e.first, i), (e.second, e.label - 1 - i))
            for e in self.edges for i in range(e.label)
        )

        def vertex_terms(vertex) -> Iterator:
            strands = tuple((p, i) for p in vertex for i in range(labels[p]))
            for sign, pairs in _vertex_matchings(*(labels[p] for p in vertex)):
                yield sign, tuple((strands[a], strands[b]) for a, b in pairs)

        total = 0
        for term in product(*(vertex_terms(v) for v in self.vertices)):
            links = (*edge_links, *(pair for _, pairs in term for pair in pairs))
            loop_count = sum(1 for _ in components(links))
            total += prod(sign for sign, _ in term) * (-2) ** loop_count
        return total * prod(map(_raw_circle, self.circles))

    def signed_value(self) -> Fraction:
        return Fraction(self._raw_value(), self.edge_factor)

    def norm(self) -> Fraction:
        return abs(self.close().signed_value())

    def raw_norm(self) -> int:
        closed, factor = self._close()
        return abs(closed._raw_value() * factor)


def isolated(label: int) -> SpinNetwork:
    return SpinNetwork(boundary=(0, 1), edges=(Edge(0, 1, label),))


def vertex(a: int, b: int, c: int) -> SpinNetwork:
    return SpinNetwork(
        vertices=((0, 1, 2),), boundary=(3, 4, 5),
        edges=(Edge(0, 3, a), Edge(1, 4, b), Edge(2, 5, c)),
    )


def couple(alpha: SpinNetwork, left: int, right: int, output: int) -> tuple[SpinNetwork, SpinNetwork]:
    if left == right or left not in alpha.boundary or right not in alpha.boundary:
        raise ValueError("a coupling requires two distinct boundary legs")
    labels = alpha.port_labels
    gamma = vertex(labels[left], labels[right], output)
    combined = alpha.disjoint(gamma)
    a, b, _ = combined.boundary[len(alpha.boundary) :]
    return combined.glue(((left, a), (right, b))), gamma


def probability(alpha: SpinNetwork, left: int, right: int, output: int, *, raw: bool = False) -> Fraction:
    beta, gamma = couple(alpha, left, right, output)
    if raw:
        correction = prod(factorial(alpha.port_labels[p]) for p in (left, right))
        denominator = alpha.raw_norm() * gamma.raw_norm()
        numerator = beta.raw_norm() * isolated(output).norm() * correction ** 2
    else:
        denominator = alpha.norm() * gamma.norm()
        numerator = beta.norm() * isolated(output).norm()
    if not denominator:
        raise ValueError("the source ratio requires nonzero input and vertex norms")
    return Fraction(numerator, denominator)
