"""Exact reference checks for P04 and the P01 finite direction criteria."""

import unittest
from dataclasses import replace
from fractions import Fraction as Q
from itertools import permutations, product

from Research.Penrose.coherent_directions import (
    apply_spin_dot, invert_probe, probe_coset, probe_dicke, probe_mixed, probe_projector,
    spin_dot_moments, spin_dot_spectrum,
)
from Research.Penrose.direction_diagrams import (
    block_matchings, lower_pair_bar, matching_count, noncrossing_expansion,
    pair_triangle, pairing_component, rational_rank,
)
from Research.Penrose.direction_gram import direction_gram
from Research.Penrose.network_norm import Edge, SpinNetwork, _vertex_matchings, isolated, vertex
from Research.Penrose.spin_tree import input_basis, inner, mixed_probability, tree_branches
from Research.Penrose.tree_probability import TreeComplement
from Verification.penrose_eg1 import pairings


def graph_theta(a, b, c):
    return SpinNetwork(vertices=((0, 1, 2), (3, 4, 5)),
                       edges=(Edge(0, 3, a), Edge(1, 4, b), Edge(2, 5, c)))


class DiagramStories(unittest.TestCase):
    def test_vertex_orientation_and_multiplicity(self):
        for labels in product(range(4), repeat=3):
            reference = block_matchings(*labels)
            self.assertEqual({m for _, m in _vertex_matchings(*labels)}, reference)
            self.assertEqual(len(reference), matching_count(*labels))
        graph = graph_theta(2, 1, 1)
        first, second = graph.vertices
        self.assertEqual(graph.signed_value(), -6)
        self.assertEqual(replace(graph, vertices=(first[1:]+first[:1], second)).signed_value(), -6)
        self.assertEqual(replace(graph, vertices=(first[::-1], second)).signed_value(), 6)
        self.assertEqual(replace(graph, vertices=(first[::-1], second[::-1])).signed_value(), -6)
        self.assertEqual(replace(graph, vertices=(second, first)).signed_value(), -6)
        self.assertEqual(graph.disjoint(graph).signed_value(), 36)
        self.assertEqual(graph_theta(0, 1, 1).signed_value(), -2)
        self.assertEqual(graph_theta(1, 1, 3).signed_value(), 0)
        for n in range(4):
            self.assertEqual(SpinNetwork(circles=(n,)).signed_value(), (-1)**n*(n+1))

    def test_pairing_quotient_and_norm(self):
        for width, rank in ((0, 1), (2, 1), (4, 2), (6, 5)):
            words = tuple(product(range(2), repeat=width))
            matching_vectors = [[pairing_component(p, word) for word in words]
                                for p in pairings(range(width))]
            self.assertEqual(rational_rank(matching_vectors), rank)
            normal_forms = [noncrossing_expansion(p) for p in pairings(range(width))]
            for vector, expansion in zip(matching_vectors, normal_forms, strict=True):
                self.assertEqual(vector, [sum(c*pairing_component(p, word) for p,c in expansion)
                                          for word in words])
        for word in product(range(2), repeat=4):
            a, b, c = (pairing_component(p, word) for p in
                       (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))))
            self.assertEqual(a-b+c, 0)
        free_relation = (1, -1, 1)
        self.assertNotEqual(free_relation, (0, 0, 0))
        self.assertEqual(1**2 + 1j**2, 0)
        self.assertEqual(abs(1)**2 + abs(1j)**2, 2)
        for n in range(4):
            self.assertEqual(isolated(n).norm(), n+1)
            self.assertEqual(isolated(n).disjoint(isolated(1)).norm(), 2*(n+1))

    def test_pair_index_determinants(self):
        basis = ((0,0), (0,1), (1,1))
        triples = tuple(product(basis, repeat=3))
        triangles = {args: pair_triangle(*args) for args in triples}
        self.assertEqual(triangles[basis], 4)
        self.assertEqual(triangles[(basis[1],basis[0],basis[2])], -4)
        for rows, columns in product(triples, repeat=2):
            determinant = 0
            for order in permutations(range(3)):
                a,b,c = order
                sign = 1 if (b-a)%3 == 1 else -1
                determinant += sign*lower_pair_bar(rows[0],columns[a])*lower_pair_bar(
                    rows[1],columns[b])*lower_pair_bar(rows[2],columns[c])
            self.assertEqual(4*determinant, -triangles[rows]*triangles[columns])

    def test_relative_error_controls(self):
        def distance_error(a, b):
            if not b:
                raise ValueError("the reference is zero")
            return abs(a-b)/abs(b)

        with self.assertRaises(ValueError):
            distance_error(Q(1), Q(0))
        self.assertEqual(distance_error(Q(1, 1000), Q(1, 100000)), 99)
        self.assertEqual(distance_error(Q(3, 2), Q(1)), Q(1, 2))
        self.assertEqual(distance_error(Q(9, 4), Q(3, 2)), Q(1, 2))
        self.assertEqual(distance_error(Q(9, 4), Q(1)), Q(5, 4))
        self.assertEqual(abs(1000*Q(1, 1000)), 1)
        with self.assertRaises(ValueError):
            distance_error(Q(1, 100), Q(1)-1)


class FixedTrees(unittest.TestCase):
    def test_complete_branch_resolutions(self):
        for tree in ((0, 3), (1, 1), (2, 1), (3, 2), (4, 3), ((1, 1), 1),
                     (1, (1, 1)), ((2, 1), (1, 0))):
            branches = tree_branches(tree)
            labels = branches[0].labels
            vectors = [(b, c) for b in branches for c in b.columns]
            for i, (branch, column) in enumerate(vectors):
                self.assertGreater(inner(labels, column, column), 0)
                self.assertEqual(branch.apply(column), column)
                for _, other in vectors[:i]:
                    self.assertEqual(inner(labels, column, other), 0)
            self.assertEqual(len(vectors), len(tuple(input_basis(labels))))
            for key in input_basis(labels):
                unit = {key: 1}
                total = {}
                for branch in branches:
                    for target, coefficient in branch.apply(unit).items():
                        total[target] = total.get(target, 0) + coefficient
                self.assertEqual({k: v for k, v in total.items() if v}, unit)
        three = tree_branches(((1, 1), 1))
        self.assertEqual([(b.root, len(b.columns)) for b in three], [(1, 2), (1, 2), (3, 4)])
        self.assertNotEqual(three[0].apply({(1, 0, 0): 1}),
                            tree_branches((1, (1, 1)))[0].apply({(1, 0, 0): 1}))

    def test_tree_born_and_graph_ratio(self):
        for a,b in ((1, 1), (2, 1), (2, 2)):
            state = isolated(a).disjoint(isolated(b))
            for branch in tree_branches((a, b)):
                r = branch.root
                complement = TreeComplement(vertex(a,b,r), (3,4), 5)
                self.assertEqual(complement.probability(state, (0,2)), mixed_probability(branch))
        singlet = {(0, 1): 1, (1, 0): -1}
        self.assertEqual([b.probability(singlet) for b in tree_branches((1, 1))], [1, 0])
        singlet_graph = vertex(1,1,0)
        self.assertEqual([TreeComplement(vertex(1,1,r), (3,4), 5).probability(singlet_graph, (3,4))
                          for r in (0, 2)], [1, 0])
        self.assertEqual([mixed_probability(b) for b in tree_branches(((1, 1), 1))],
                         [Q(1, 4), Q(1, 4), Q(1, 2)])
        state = isolated(1).disjoint(isolated(1)).disjoint(isolated(1))
        for branch in tree_branches(((1, 1), 1)):
            subtree_label = branch.path[0][2]
            network = SpinNetwork(vertices=((0,1,2),(3,4,5)), boundary=(6,7,8,9),
                                  edges=(Edge(0,6,1), Edge(1,7,1), Edge(2,3,subtree_label),
                                         Edge(4,8,1), Edge(5,9,branch.root)))
            complement = TreeComplement(network, (6,7,8), 9)
            self.assertEqual(complement.probability(state, (0,2,4)), mixed_probability(branch))
        with self.assertRaises(ValueError):
            TreeComplement(vertex(1, 1, 0), (3,), 5)
        cyclic = SpinNetwork(vertices=((0,1,2),), boundary=(3,),
                             edges=(Edge(0,1,1), Edge(2,3,0)))
        with self.assertRaises(ValueError):
            TreeComplement(cyclic, (), 3)
        with self.assertRaises(ValueError):
            TreeComplement(vertex(1,1,3), (3,4), 5).probability(
                isolated(1).disjoint(isolated(1)), (0,2))
        with self.assertRaises(ValueError):
            tree_branches((1, 1))[0].probability({})


class DirectionStories(unittest.TestCase):
    def test_probe(self):
        for n in (0, 1, 2, 8, 32):
            for q in (Q(0), Q(1,4), Q(1,2), Q(1)):
                p = (1+n*q)/(n+1)
                self.assertEqual((probe_coset(n,q), probe_dicke(n,q), probe_projector(n,q)), (p,p,p))
                self.assertEqual(p-q, (1-q)/(n+1))
                if n:
                    self.assertEqual(invert_probe(n,p), q)
            self.assertEqual(probe_mixed(n), Q(n+2, 2*(n+1)))
        for n, p in ((0, Q(1)), (1, Q(1, 3)), (4, Q(5, 4))):
            with self.assertRaises(ValueError):
                invert_probe(n,p)

    def test_spin_dot(self):
        for a, b in ((1,2), (2,3), (4,5), (8,6)):
            j, k = Q(a,2), Q(b,2)
            squared_attenuation = j*k/((j+1)*(k+1))
            for t in (Q(-1), Q(-1,2), Q(0), Q(1)):
                variance = ((j+k)*(1-t*t)/2 + (1-t)**2/4)/((j+1)*(k+1))
                (mean, scale_sq), computed_variance = spin_dot_moments(a,b,t)
                self.assertEqual(mean, j*k*t)
                self.assertEqual(mean**2/scale_sq, squared_attenuation*t*t)
                self.assertEqual(computed_variance, variance)
            (mean, _), variance = spin_dot_moments(a,b)
            self.assertEqual((mean, variance), (0, Q(1,3)))
            spectrum = spin_dot_spectrum(a,b)
            for branch in tree_branches((a,b)):
                for vector in branch.columns:
                    self.assertEqual(apply_spin_dot(a,b,vector),
                                     {s: spectrum[branch.root]*v for s,v in vector.items() if spectrum[branch.root]*v})
        (mean, scale_sq), _ = spin_dot_moments(1,80,1)
        self.assertLess(mean**2/scale_sq, Q(1,3))
        with self.assertRaises(ValueError):
            spin_dot_moments(0,1,0)

    def test_gram(self):
        for order, entry, rank in ((0,0,0), (3,0,3), (4,Q(-1,3),3), (3,1,1)):
            matrix = tuple(tuple(1 if i == j else entry for j in range(order)) for i in range(order))
            factors = direction_gram(matrix)
            self.assertEqual(len(factors), rank)
            for i,j in product(range(order), repeat=2):
                self.assertEqual(sum(pivot*row[i]*row[j] for pivot,row in factors), matrix[i][j])
        for matrix in (tuple(tuple(int(i == j) for j in range(4)) for i in range(4)),
                       ((1,-1,-1), (-1,1,-1), (-1,-1,1)), ((1,1),(0,1)), ((0,),)):
            with self.assertRaises(ValueError):
                direction_gram(matrix)
        basis = ((1,0,0), (0,1,0), (0,0,1))
        mirror = tuple((-a,b,c) for a,b,c in basis)

        def dot_products(vectors):
            return tuple(tuple(sum(a*b for a,b in zip(u,v,strict=True))
                               for v in vectors) for u in vectors)

        self.assertEqual(dot_products(basis), dot_products(mirror))
        self.assertEqual(basis[0][0]*basis[1][1]*basis[2][2], 1)
        self.assertEqual(mirror[0][0]*mirror[1][1]*mirror[2][2], -1)


if __name__ == "__main__":
    unittest.main()
