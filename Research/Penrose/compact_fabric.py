"""Finite tensor fabric contractions, with typed edges and ordered free ports."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod


@dataclass(frozen=True)
class Carrier:
    label: str
    dimension: int

    def __post_init__(self):
        if self.dimension < 1:
            raise ValueError("the carrier dimension must be positive")


@dataclass(frozen=True)
class Tensor:
    name: str
    carriers: tuple[Carrier, ...]
    entries: dict

    def __post_init__(self):
        if any(len(index) != len(self.carriers) or
               any(not 0 <= i < r.dimension for i,r in zip(index,self.carriers,strict=True))
               for index in self.entries):
            raise ValueError("a tensor index is outside its typed port")

    @property
    def ports(self):
        return tuple((self.name,i) for i in range(len(self.carriers)))


@dataclass(frozen=True)
class Wire:
    name: str
    first: tuple[str,int]
    second: tuple[str,int]


@dataclass(frozen=True)
class Fabric:
    vertices: tuple[Tensor, ...]
    wires: tuple[Wire, ...]
    boundary: tuple[tuple[str,int], ...] = ()
    circles: tuple[Carrier, ...] = ()

    def __post_init__(self):
        names = {v.name for v in self.vertices}
        ports = self.ports()
        used = (*self.boundary, *(p for wire in self.wires for p in (wire.first,wire.second)))
        if len(names) != len(self.vertices) or len({w.name for w in self.wires}) != len(self.wires):
            raise ValueError("vertex instances and wire instances require distinct names")
        if len(set(used)) != len(used) or set(used) != set(ports):
            raise ValueError("each port must be wired once or listed once on the boundary")
        if any(ports[w.first]!=ports[w.second] for w in self.wires):
            raise ValueError("a wire requires two ports of the same carrier")

    def ports(self):
        return {p:r for v in self.vertices for p,r in zip(v.ports,v.carriers,strict=True)}

    def contract(self):
        """One global sum, independent of the order of local reductions."""
        ports = self.ports()
        values = {}
        factor = prod(circle.dimension for circle in self.circles)
        wire_ranges = tuple(range(ports[w.first].dimension) for w in self.wires)
        for boundary_values in product(*(range(ports[p].dimension) for p in self.boundary)):
            free = dict(zip(self.boundary,boundary_values,strict=True))
            total = Q()
            for interior in product(*wire_ranges):
                assignments = dict(free)
                for wire,k in zip(self.wires,interior,strict=True):
                    assignments[wire.first] = assignments[wire.second] = k
                total += prod(v.entries.get(tuple(assignments[p] for p in v.ports),0)
                              for v in self.vertices)
            if total:
                values[boundary_values] = factor*total
        return values

    def contract_wire(self, name):
        selected = next(w for w in self.wires if w.name==name)
        owners = {selected.first[0],selected.second[0]}
        vertices = tuple(v for v in self.vertices if v.name in owners)
        removed = tuple(w for w in self.wires if w.first[0] in owners and w.second[0] in owners)
        internal = {p for w in removed for p in (w.first,w.second)}
        exposed = tuple(p for v in vertices for p in v.ports if p not in internal)
        partial = Fabric(vertices,removed,exposed)
        local_carriers = tuple(self.ports()[p] for p in exposed)
        merged = Tensor(vertices[0].name, local_carriers, partial.contract())
        translated = dict(zip(exposed,merged.ports,strict=True))
        boundary = tuple(translated.get(p,p) for p in self.boundary)
        wires = tuple(Wire(w.name,translated.get(w.first,w.first),translated.get(w.second,w.second))
                      for w in self.wires if w not in removed)
        vertices = tuple(v for v in self.vertices if v.name not in owners)+(merged,)
        return Fabric(vertices,wires,boundary,self.circles)

    def shortest_cycle(self):
        adjacency = {v.name:[] for v in self.vertices}
        for w in self.wires:
            a,b = w.first[0],w.second[0]
            adjacency[a].append((b,w.name))
            adjacency[b].append((a,w.name))
        best = ()
        for excluded in self.wires:
            start,target = excluded.first[0],excluded.second[0]
            queue = deque([(start,())])
            seen = {start}
            while queue:
                current,path = queue.popleft()
                if current==target:
                    cycle = (excluded.name,*path)
                    if not best or len(cycle)<len(best):
                        best = cycle
                    break
                for vertex,name in adjacency[current]:
                    if name!=excluded.name and vertex not in seen:
                        seen.add(vertex)
                        queue.append((vertex,(*path,name)))
        return best

    def cross_trivalent(self, name, first_pair):
        """Regroup a four-port tensor through its two-port product carrier."""
        selected = next(w for w in self.wires if w.name==name)
        owners = {selected.first[0],selected.second[0]}
        vertices = tuple(v for v in self.vertices if v.name in owners)
        internal = tuple(w for w in self.wires if w.first[0] in owners and w.second[0] in owners)
        if len(vertices)!=2 or any(len(v.ports)!=3 for v in vertices) or internal!=(selected,):
            raise ValueError("crossing requires two trivalent vertices joined by one wire")
        exposed = tuple(p for v in vertices for p in v.ports if p not in (selected.first,selected.second))
        if len(first_pair)!=2 or len(set(first_pair))!=2 or not set(first_pair)<=set(exposed):
            raise ValueError("crossing requires two distinct exposed ports on the first side")
        second_pair = tuple(p for p in exposed if p not in first_pair)
        ports = self.ports()
        a,b = (ports[p] for p in first_pair)
        c,d = (ports[p] for p in second_pair)
        composite = Carrier(f"{a.label} ⊗ {b.label}",a.dimension*b.dimension)
        left_entries = {(i,j,i*b.dimension+j):1
                        for i,j in product(range(a.dimension),range(b.dimension))}
        four_port = Fabric(vertices,internal,first_pair+second_pair).contract()
        right_entries = {(i*b.dimension+j,k,l):value for (i,j,k,l),value in four_port.items()}
        left = Tensor(vertices[0].name,(a,b,composite),left_entries)
        right = Tensor(vertices[1].name,(composite,c,d),right_entries)
        move = dict(zip(first_pair+second_pair,left.ports[:2]+right.ports[1:],strict=True))
        wires = tuple(Wire(w.name,move.get(w.first,w.first),move.get(w.second,w.second))
                      for w in self.wires if w!=selected)
        boundary = tuple(move.get(p,p) for p in self.boundary)
        new_wire = Wire(name,left.ports[2],right.ports[0])
        outer = tuple(v for v in self.vertices if v.name not in owners)
        return Fabric((*outer,left,right),(*wires,new_wire),boundary,self.circles)

    def _cross_cycle(self, cycle):
        by_name = {w.name:w for w in self.wires}
        selected = by_name[cycle[0]]
        owners = {selected.first[0],selected.second[0]}
        first_pair = tuple(p for name in (cycle[1],cycle[-1])
                           for p in (by_name[name].first,by_name[name].second) if p[0] in owners)
        try:
            crossed = self.cross_trivalent(selected.name, first_pair)
        except ValueError:
            return None
        if len(crossed.shortest_cycle()) >= len(cycle):
            return None
        return crossed

    def reduced(self):
        """Return the boundary tensor and the contraction certificate."""
        steps = []
        graph = self
        while graph.wires:
            cycle = graph.shortest_cycle()
            name = cycle[0] if cycle else graph.wires[0].name
            crossed = graph._cross_cycle(cycle) if len(cycle)>3 else None
            if crossed is not None:
                graph = crossed
                steps.append(("cross",name,len(cycle)))
                continue
            previous_size = len(graph.vertices),len(graph.wires)
            graph = graph.contract_wire(name)
            if not (len(graph.vertices),len(graph.wires)) < previous_size:
                raise AssertionError("a local contraction must decrease the fabric size")
            steps.append(("contract",name,len(cycle)))
        return graph.contract(),tuple(steps)


def spherical_cubic_dual(graph):
    """Face incidences for one supplied spherical rotation component."""
    from .cubic_states import _cycles

    if graph.circles or len(graph.euler_data()) != 1 or not graph.spherical():
        raise ValueError("the dual requires one spherical component with cubic vertices")
    faces = tuple(map(tuple,_cycles([graph.turn(d) for d in graph._partners()])))
    index = {d:i for i,face in enumerate(faces) for d in face}
    return faces,tuple((index[a],index[b]) for a,b in graph.edge_darts)
