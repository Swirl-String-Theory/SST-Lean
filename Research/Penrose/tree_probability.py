"""Penrose norm ratio for a typed one-output tree complement."""

from dataclasses import dataclass
from fractions import Fraction

from .network_norm import SpinNetwork
from .matching_diagram import components


@dataclass(frozen=True)
class TreeComplement:
    network: SpinNetwork
    inputs: tuple[int, ...]
    output: int

    def __post_init__(self):
        boundary = (*self.inputs, self.output)
        if len(set(boundary)) != len(boundary) or set(boundary) != set(self.network.boundary):
            raise ValueError("the complement requires one output and a complete input boundary")
        if self.network.circles:
            raise ValueError("the complement cannot have isolated circles")
        at = {port: i for i, vertex in enumerate(self.network.vertices) for port in vertex}
        if any(edge.first not in at and edge.second not in at for edge in self.network.edges):
            if not at and len(self.network.edges) == 1 and len(self.inputs) == 1:
                return
            raise ValueError("disconnected boundary-only edge")
        inner = [(at[e.first], at[e.second]) for e in self.network.edges if e.first in at and e.second in at]
        vertices = range(len(self.network.vertices))
        connected = tuple(components([*inner, *((v, v) for v in vertices)]))
        if len(connected) != 1 or len(inner) + 1 != len(vertices):
            raise ValueError("the complement must be connected and acyclic")

    def probability(self, state: SpinNetwork, selected: tuple[int, ...]) -> Fraction:
        if (len(selected) != len(self.inputs) or len(set(selected)) != len(selected)
                or not set(selected) <= set(state.boundary)):
            raise ValueError("input gluing requires a boundary bijection")
        union = state.disjoint(self.network)
        images = dict(zip(self.network.boundary, union.boundary[len(state.boundary):], strict=True))
        joined = union.glue(tuple((port, images[target])
                                  for port, target in zip(selected, self.inputs, strict=True)))
        denominator = state.norm() * self.network.norm()
        if not denominator:
            raise ValueError("state and complement must have nonzero norm")
        return (self.network.port_labels[self.output] + 1) * joined.norm() / denominator
