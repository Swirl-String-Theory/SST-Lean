"""Finite matching diagrams with ordered source and target boundaries."""

from __future__ import annotations

from dataclasses import dataclass

def components(links):
    """Connected port sets. Parallel links still give just one component."""
    neighbors = {}
    for left, right in links:
        neighbors.setdefault(left, set()).add(right)
        neighbors.setdefault(right, set()).add(left)

    unseen = set(neighbors)
    while unseen:
        component = {unseen.pop()}
        queue = list(component)
        while queue:
            for peer in neighbors[queue.pop()] & unseen:
                unseen.remove(peer)
                component.add(peer)
                queue.append(peer)
        yield component


@dataclass(frozen=True)
class MatchingDiagram:
    inputs: int
    outputs: int
    pairs: tuple[tuple[int, int], ...]
    loops: int = 0

    def __post_init__(self):
        if min(self.inputs, self.outputs, self.loops) < 0:
            raise ValueError("negative diagram size")
        pairs = tuple(sorted(tuple(sorted(pair)) for pair in self.pairs))
        used = sorted(port for pair in pairs for port in pair)
        if any(len(pair) != 2 for pair in pairs) or used != list(range(self.inputs + self.outputs)):
            raise ValueError("each boundary port must appear in exactly one pair")
        object.__setattr__(self, "pairs", pairs)

    @classmethod
    def identity(cls, width: int) -> MatchingDiagram:
        return cls(width, width, tuple((i, width + i) for i in range(width)))

    def then(self, other: MatchingDiagram) -> MatchingDiagram:
        if self.outputs != other.inputs:
            raise ValueError("incompatible diagram boundaries")

        def place(i: int) -> int:
            if i < other.inputs:
                return self.inputs + i
            return self.inputs + self.outputs + (i - other.inputs)

        pairs = []
        loops = self.loops + other.loops
        second = tuple((place(a), place(b)) for a, b in other.pairs)
        internal = set(range(self.inputs, self.inputs + self.outputs))
        for component in components((*self.pairs, *second)):
            boundary = component - internal
            if boundary:
                pairs.append(tuple(p if p < self.inputs else p - self.outputs for p in boundary))
            else:
                loops += 1
        return MatchingDiagram(self.inputs, other.outputs, tuple(pairs), loops)

    def tensor(self, other: MatchingDiagram) -> MatchingDiagram:
        def place_left(i: int) -> int:
            return i if i < self.inputs else i + other.inputs

        def place_right(i: int) -> int:
            return i + self.inputs if i < other.inputs else i + self.inputs + self.outputs

        pairs = tuple((place_left(a), place_left(b)) for a, b in self.pairs) + tuple(
            (place_right(a), place_right(b)) for a, b in other.pairs
        )
        return MatchingDiagram(self.inputs + other.inputs, self.outputs + other.outputs, pairs,
                               self.loops + other.loops)

    def scalar(self, dimension: int) -> int:
        if self.inputs or self.outputs:
            raise ValueError("a scalar diagram must have empty boundary")
        return dimension ** self.loops
