"""Independent exact contractions on cubic rotation graphs with explicit darts."""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from .matching_diagram import components


def _cycles(perm):
    unseen = set(range(len(perm)))
    while unseen:
        start = next(iter(unseen))
        cycle, dart = [], start
        while dart in unseen:
            unseen.remove(dart)
            cycle.append(dart)
            dart = perm[dart]
        yield cycle


def _epsilon(a, b, c):
    if a == b or b == c or c == a:
        return 0
    return 1 if (b - a) % 3 == 1 else -1


@dataclass(frozen=True)
class CubicRotationGraph:
    rotations: tuple[tuple[int, int, int], ...]
    circles: int = 0

    def __post_init__(self):
        counts = Counter(e for rotation in self.rotations for e in rotation)
        if self.circles < 0 or any(len(v) != 3 for v in self.rotations):
            raise ValueError("a cubic vertex requires exactly three darts")
        if any(n != 2 for n in counts.values()):
            raise ValueError("each edge must have exactly two darts")

    @property
    def edge_darts(self) -> tuple[tuple[int, int], ...]:
        darts = defaultdict(list)
        for i, e in enumerate(e for v in self.rotations for e in v):
            darts[e].append(i)
        return tuple(tuple(pair) for pair in darts.values())

    def _partners(self) -> list[int]:
        alpha = [0] * (3 * len(self.rotations))
        for a, b in self.edge_darts:
            alpha[a], alpha[b] = b, a
        return alpha

    @staticmethod
    def turn(dart: int, step: int = 1) -> int:
        vertex, local = divmod(dart, 3)
        return 3 * vertex + (local + step) % 3

    def euler_data(self) -> tuple[tuple[int, int, int], ...]:
        """The vertex, edge, face counts of each connected ribbon component."""
        alpha = self._partners()
        faces = tuple(_cycles([self.turn(b) for b in alpha]))
        links = [*self.edge_darts, *((i, self.turn(i)) for i in range(len(alpha)))]
        counts = ((len(block)//3, len(block)//2, sum(face[0] in block for face in faces))
                  for block in components(links))
        return tuple(sorted(counts))

    def spherical(self) -> bool:
        return all(v - e + f == 2 for v, e, f in self.euler_data())

    def coloring_count(self) -> int:
        used = [set() for _ in self.rotations]
        ends = tuple((a // 3, b // 3) for a, b in self.edge_darts)
        if any(a == b for a, b in ends):
            return 0

        def count(i):
            if i == len(ends):
                return 1
            a, b = ends[i]
            total = 0
            for color in {0, 1, 2} - used[a] - used[b]:
                used[a].add(color)
                used[b].add(color)
                total += count(i+1)
                used[a].remove(color)
                used[b].remove(color)
            return total

        return count(0) * 3 ** self.circles

    def epsilon_contributions(self) -> Counter:
        """Contract epsilon components independently of proper-color search."""
        edges = tuple(dict.fromkeys(e for v in self.rotations for e in v))
        index = {e: k for k, e in enumerate(edges)}
        triples = tuple(tuple(index[e] for e in v) for v in self.rotations)
        counts = Counter()
        vertex_phase = (-1) ** (len(triples)//2)
        for colors in product(range(3), repeat=len(edges)):
            sign = vertex_phase
            for a, b, c in triples:
                sign *= _epsilon(colors[a], colors[b], colors[c])
                if not sign:
                    break
            counts[sign] += 1
        return counts

    def epsilon_value(self) -> int:
        counts = self.epsilon_contributions()
        return 3 ** self.circles * (counts[1] - counts[-1])

    def edge_terms(self):
        edges = self.edge_darts
        corners = tuple(((d, 0), (self.turn(d), 1)) for d in range(3 * len(self.rotations)))
        for switches in product((False, True), repeat=len(edges)):
            joined = tuple(((a, t), (b, t ^ 1 ^ switch))
                           for (a, b), switch in zip(edges, switches, strict=True) for t in (0, 1))
            yield (-1) ** sum(switches), self.circles + sum(1 for _ in components((*corners, *joined)))

    def edge_polynomial(self) -> dict[int, int]:
        coefficients = defaultdict(int)
        for sign, power in self.edge_terms():
            coefficients[power] += sign
        return {power: sign for power, sign in coefficients.items() if sign}

    def cancellation_ratio(self, nu: int) -> Fraction | None:
        terms = [sign * nu ** power for sign, power in self.edge_terms()]
        value = sum(terms)
        return Fraction(sum(map(abs, terms)), abs(value)) if value else None

    def directed_terms(self):
        alpha = self._partners()
        for flips in product((False, True), repeat=len(self.rotations)):
            steps = [self.turn(d, -1 if flips[d//3] else 1) for d in alpha]
            yield (-1) ** sum(flips), sum(1 for _ in _cycles(steps))

    def directed_values(self) -> tuple[Fraction, Fraction]:
        positive = negative = 0
        for sign, cycles in self.directed_terms():
            positive += sign * 2 ** cycles
            negative += sign * (-2) ** cycles
        denominator = 2 ** (len(self.rotations)//2)
        circles = 3 ** self.circles
        # Isolated circles are handled as independent three-color factors. The
        # signed normalization here applies to the vertex-bearing part.
        return Fraction(circles * positive, denominator), Fraction(
            circles * (-1) ** (len(self.rotations)//2) * negative, denominator
        )
