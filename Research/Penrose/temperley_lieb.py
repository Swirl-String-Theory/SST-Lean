"""Planar matching basis on the shared typed ports from E1."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations

from .matching_diagram import MatchingDiagram, components


@dataclass(frozen=True)
class PlanarMatching:
    diagram: MatchingDiagram

    def __post_init__(self):
        d = self.diagram
        # Walk around the boundary of the rectangle: source, then reversed target.
        order = tuple(range(d.inputs)) + tuple(reversed(range(d.inputs, d.inputs + d.outputs)))
        rank = {p: i for i, p in enumerate(order)}
        chords = sorted(tuple(sorted((rank[a], rank[b]))) for a, b in d.pairs)
        if any(a < c < b < e for (a, b), (c, e) in combinations(chords, 2)):
            raise ValueError("alternating boundary endpoints are not a planar matching")

    @classmethod
    def identity(cls, width: int) -> PlanarMatching:
        return cls(MatchingDiagram.identity(width))

    @classmethod
    def cup(cls) -> PlanarMatching:
        return cls(MatchingDiagram(0, 2, ((0, 1),)))

    @classmethod
    def cap(cls) -> PlanarMatching:
        return cls(MatchingDiagram(2, 0, ((0, 1),)))

    @classmethod
    def generator(cls, width: int, index: int) -> PlanarMatching:
        if not 0 <= index < width - 1:
            raise ValueError("the generator requires adjacent strands")
        middle = cls.cap().then(cls.cup())
        return cls.identity(index).tensor(middle).tensor(cls.identity(width - index - 2))

    def then(self, other: PlanarMatching) -> PlanarMatching:
        return PlanarMatching(self.diagram.then(other.diagram))

    def tensor(self, other: PlanarMatching) -> PlanarMatching:
        return PlanarMatching(self.diagram.tensor(other.diagram))

    def trace_circles(self) -> int:
        d = self.diagram
        if d.inputs != d.outputs:
            raise ValueError("trace closure requires equal boundary widths")
        links = (*d.pairs, *((i, d.inputs + i) for i in range(d.inputs)))
        return d.loops + sum(1 for _ in components(links))
