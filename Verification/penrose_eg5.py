"""Exact recoupling, metric and fabric checks, plus separate PR diagnostics."""

import unittest
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product

from Research.Penrose.coherent_directions import apply_spin_dot, spin_dot_moments, spin_dot_spectrum
from Research.Penrose.compact_fabric import Carrier, Fabric, Tensor, Wire, spherical_cubic_dual
from Research.Penrose.pr_state_sum import radial_term, zero_boundary_cutoff
from Research.Penrose.recoupling import (
    SignedRoot, change_coordinates, overlap, sectors, six_j_admissible, wigner_overlap, wigner_six_j,
)
from Research.Penrose.spin_geometry import (
    casimir_scale_squared, determinant_cancellation, dot_norm, fourth_eigenvalue_power_bound,
    insertion_trace_scale, minor_error, signed_insertion_ratio, twirled_root_weights,
)
from Research.Penrose.spin_tree import cg_columns, inner
from Research.Penrose.tetrahedral_geometry import (
    SIX_J_EDGES, Tetrahedron, determinant, ponzano_regge_diagnostic,
)
from Verification.penrose_eg1 import matrix_mul
from Verification.penrose_eg2 import THETA
from Verification.penrose_eg4 import X, Y, Z, combine, generator, pair_word, pauli_action


class SpinGeometry(unittest.TestCase):
    def test_operator_norm_and_twirled_triplet(self):
        self.assertEqual(spin_dot_spectrum(1,1), {0:Q(-3,4),2:Q(1,4)})
        self.assertEqual(dot_norm(1,1), Q(3,4))
        for a,b in product(range(1,5),repeat=2):
            spectrum = spin_dot_spectrum(a,b)
            self.assertEqual(max(map(abs,spectrum.values())),dot_norm(a,b))
            self.assertLessEqual(dot_norm(a,b)**2,casimir_scale_squared(a,b))
            for root,branches in sectors((a,b)).items():
                for vector in branches[0].columns:
                    self.assertEqual(apply_spin_dot(a,b,vector),combine((spectrum[root],vector)))
        self.assertEqual(twirled_root_weights(1,1,{(0,0):1}), {0:0,2:1})
        self.assertEqual(twirled_root_weights(1,1,{(0,1):1,(1,0):-1}), {0:1,2:0})
        with self.assertRaises(ValueError):
            casimir_scale_squared(0,1)
        gram = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
        self.assertEqual(determinant(gram),1)
        for a,b in ((1,1),(3,4),(12,18)):
            (mean,_),variance = spin_dot_moments(a,b)
            self.assertEqual((mean,variance),(0,Q(1,3)))

    def test_shared_middle_commutator(self):
        axes = (X,Y,Z)
        for bits in product(range(2),repeat=3):
            actual = defaultdict(int)
            for first,second,sign in (((0,1),(1,2),1),((1,2),(0,1),-1)):
                for a,b in product(axes,repeat=2):
                    mid,p = pauli_action(pair_word(*second,b),bits)
                    out,q = pauli_action(pair_word(*first,a),mid)
                    phase = (p+q)%4
                    actual[out,phase%2] += sign*(1 if phase<2 else -1)
            expected = defaultdict(int)
            for a,b,c in permutations(axes):
                sign = 1 if (b-a)%3==1 else -1
                out,phase = pauli_action((a,b,c),bits)
                phase = (phase+3)%4  # -2i in Pauli units
                expected[out,phase%2] += 2*sign*(1 if phase<2 else -1)
            self.assertEqual({k:v for k,v in actual.items() if v},
                             {k:v for k,v in expected.items() if v})

    def test_ordered_determinant_certificate(self):
        count, largest, residual = determinant_cancellation()
        self.assertEqual(count,24*3**4)
        self.assertLessEqual(largest,4)
        self.assertEqual(residual,{})
        self.assertEqual(minor_error(Q(0),100000), Q(7776,100000))
        self.assertEqual(minor_error(Q(1),1),1)
        self.assertEqual(fourth_eigenvalue_power_bound(3,Q(1,2)),0)
        self.assertEqual(fourth_eigenvalue_power_bound(5,Q(1,8)),Q(5,8))

    def test_interior_ward_and_phase(self):
        for a,b in product(range(4),repeat=2):
            for r in range(abs(a-b),a+b+1,2):
                frames = tuple(cg_columns(a,b,r))
                swapped = tuple(cg_columns(b,a,r))
                phase = (-1)**((a+b-r)//2)
                for h,v in enumerate(frames):
                    self.assertEqual(combine((phase,{(j,i):x for (i,j),x in v.items()})),
                                     combine((1,swapped[h])))
                    self.assertEqual(generator((a,b),"z",v),combine((Q(r,2)-h,v)))
                    self.assertEqual(generator((a,b),"up",v),combine((h,frames[h-1])) if h else {})
                    self.assertEqual(generator((a,b),"down",v),
                                     combine((r-h,frames[h+1])) if h<r else {})
        for n in range(9):
            self.assertEqual(insertion_trace_scale(n),3*sum((Q(n,2)-h)**2 for h in range(n+1)))
        self.assertEqual(signed_insertion_ratio(1,-2),Q(-1,2))
        with self.assertRaises(ValueError):
            signed_insertion_ratio(1,0)
        # Two balanced pairs attached by a zero-spin bridge can rotate
        # independently while preserving every within-component length.
        pair_left = ((1,0,0),(-1,0,0))
        options_right = (pair_left, ((0,1,0),(0,-1,0)))
        self.assertEqual([sum(a*b for a,b in zip(pair_left[0],right[0],strict=True))
                          for right in options_right], [1,0])
        for pair in (pair_left,*options_right):
            self.assertEqual(tuple(a+b for a,b in zip(*pair,strict=True)),(0,0,0))


class Recoupling(unittest.TestCase):
    def test_421_cg_overlaps_and_phase(self):
        count = 0
        for a,b,c in product(range(4),repeat=3):
            left = sectors(((a,b),c))
            right = sectors((a,(b,c)))
            for root,ls in left.items():
                for source,target in product(ls,right[root]):
                    x = source.path[0][2]
                    y = target.path[1][2]
                    expected = wigner_overlap(a,b,c,root,x,y)
                    self.assertEqual(overlap(target,source),expected)
                    self.assertEqual(overlap(target,source,root),expected)
                    count += 1
        self.assertEqual(count,421)

    def test_metric_inverse_and_two_pentagon_routes(self):
        tuples = ((1,1,1,1),(1,2,1,2),(2,2,2,1),(0,1,2,1),(2,2,2,2))
        count = 0
        for a,b,c,d in tuples:
            shapes = ((((a,b),c),d),((a,b),(c,d)),(a,(b,(c,d))),(a,((b,c),d)),((a,(b,c)),d))
            groups = tuple(map(sectors,shapes))
            for root in groups[0]:
                a_frame,b_frame,c_frame,d_frame,e_frame = (group[root] for group in groups)
                for h in range(root+1):
                    def transform(target, source):
                        return change_coordinates(target,source,h)

                    ca = transform(c_frame,a_frame)
                    ac = transform(a_frame,c_frame)
                    identity = tuple(tuple(int(i==j) for j in range(len(a_frame))) for i in range(len(a_frame)))
                    self.assertEqual(matrix_mul(ac,ca),identity)
                    self.assertEqual(matrix_mul(transform(c_frame,b_frame),transform(b_frame,a_frame)),ca)
                    long = matrix_mul(transform(c_frame,d_frame),
                                      matrix_mul(transform(d_frame,e_frame),transform(e_frame,a_frame)))
                    self.assertEqual(long,ca)
                    for j,source in enumerate(a_frame):
                        labels = source.labels
                        expected = inner(labels,source.columns[h],source.columns[h])
                        norm = sum(ca[i][j]**2*inner(labels,target.columns[h],target.columns[h])
                                   for i,target in enumerate(c_frame))
                        self.assertEqual(norm,expected)
                count += 1
        self.assertEqual(count,19)

    def test_signed_be_and_tetrahedral_symmetry(self):
        for j in range(5):
            n = 2*j
            left = wigner_six_j((n,)*6).square
            right = sum((-1)**(9*j+x)*(2*x+1)*wigner_six_j((n,n,2*x,n,n,n)).rational()**3
                        for x in range(2*j+1))
            self.assertEqual(left,right)
        self.assertTrue(six_j_admissible((2,3,3,7,6,6)))
        self.assertEqual(wigner_six_j((2,3,3,7,6,6)).sign,0)
        self.assertFalse(six_j_admissible((0,0,1,1,1,0)))
        self.assertEqual(wigner_six_j((0,0,1,1,1,0)).sign,0)
        labels = (2,3,5,7,4,6)
        lengths = dict(zip(SIX_J_EDGES,labels,strict=True))
        for p in permutations(range(4)):
            permuted = tuple(lengths[tuple(sorted((p[i],p[j])))] for i,j in SIX_J_EDGES)
            self.assertEqual(wigner_six_j(permuted),wigner_six_j(labels))
        a,b,c,d,e,f = labels
        s = (b+c+e+f)//2
        transformed = (a,s-b,s-c,d,s-e,s-f)
        self.assertNotEqual(transformed,labels)
        self.assertEqual(wigner_six_j(transformed),SignedRoot(1,Q(1,105)))
        self.assertEqual(wigner_six_j(transformed),wigner_six_j(labels))


class TetrahedralGeometry(unittest.TestCase):
    def test_exact_metric_and_forbidden_domain(self):
        equal = Tetrahedron.from_spins((4,)*6)
        self.assertEqual(equal.volume_squared(),Q(5,2)**6/72)
        self.assertEqual(equal.classical_status(),"euclidean")
        for shape in (Tetrahedron((3,5,4,3,5,4)), Tetrahedron((3,3,6,5,5,4))):
            self.assertEqual(shape.classical_status(),"degenerate")
            self.assertEqual(shape.volume_squared(),0)
            self.assertEqual(shape.cayley_menger(),0)
            with self.assertRaises(ValueError):
                shape.exterior_angles()
        labels = (24,24,24,13,13,13)
        forbidden = Tetrahedron.from_spins(labels)
        self.assertEqual(forbidden.classical_status(),"classical_forbidden")
        self.assertEqual(forbidden.volume_squared(),Q(-14453125,9216))
        self.assertEqual(forbidden.cayley_menger(),Q(-14453125,32))
        self.assertEqual(wigner_six_j(labels),SignedRoot.from_product(Q(3,1040060),7916594))
        with self.assertRaises(ValueError):
            ponzano_regge_diagnostic(labels)
        self.assertEqual(equal.cayley_menger(),288*equal.volume_squared())
        axes = ((1,0,0),(0,1,0),(0,0,1))
        reflected = tuple((-a,b,c) for a,b,c in axes)
        self.assertEqual(determinant(axes),1)
        self.assertEqual(determinant(reflected),-1)

    def test_regge_differential_diagnostic(self):
        base = tuple(map(Q,(3,4,4,4,3,4)))
        direction = tuple(map(Q,(1,-1,0,2,1,-1)))
        epsilon = Q(1,100000)
        before,after = (Tetrahedron(tuple(a+side*epsilon*b for a,b in zip(base,direction,strict=True)))
                        for side in (-1,1))
        alpha, beta = before.exterior_angles(),after.exterior_angles()
        slopes = tuple((b-a)/(2*float(epsilon)) for a,b in zip(alpha,beta,strict=True))
        self.assertLess(abs(sum(float(l)*s for l,s in zip(base,slopes,strict=True))),1e-8)
        def phase(geometry):
            return sum(float(l)*a for l,a in
                       zip(geometry.lengths,geometry.exterior_angles(),strict=True))

        actual = (phase(after)-phase(before))/(2*float(epsilon))
        expected = sum(float(l)*a for l,a in zip(direction,Tetrahedron(base).exterior_angles(),strict=True))
        self.assertAlmostEqual(actual,expected,places=7)

    def test_ponzano_regge_fixed_shape_diagnostics(self):
        for base in ((2,)*6,(4,6,6,6,4,6)):
            residuals = [ponzano_regge_diagnostic(tuple(k*n for n in base))[2] for k in (2,5,10,20,40)]
            self.assertGreater(max(residuals),0)
            self.assertLess(residuals[-1],0.002)
            self.assertLess(residuals[-1],residuals[0])
        exact,leading,residual = ponzano_regge_diagnostic((254,)*6)
        self.assertTrue(0 < abs(leading) < Q(1,100000))
        self.assertTrue(0 < abs(exact) < Q(1,100000))
        self.assertLess(residual,0.001)


class FabricStateSum(unittest.TestCase):
    def test_cycle_reductions_and_boundary_components(self):
        carrier = Carrier("spin half",2)
        entries = {(0,0):1,(0,1):2,(1,0):3,(1,1):4}
        for n in (1,2,3,5):
            vertices = tuple(Tensor(str(i),(carrier,carrier),entries) for i in range(n))
            edges = tuple(Wire(f"e{i}",(str(i),1),(str((i+1)%n),0)) for i in range(n))
            fabric = Fabric(vertices,edges)
            reduced,steps = fabric.reduced()
            self.assertEqual(steps[0][2],n)
            self.assertEqual(reduced,fabric.contract())
        n = 5
        trivalent = {(i,j,k): (2*i+1)*(j+k+1)-k for i,j,k in product(range(2),repeat=3)}
        ring_vertices = tuple(Tensor(str(i),(carrier,carrier,carrier),trivalent) for i in range(n))
        ring_wires = tuple(Wire(f"e{i}",(str(i),1),(str((i+1)%n),0)) for i in range(n))
        ring = Fabric(ring_vertices,ring_wires,tuple((str(i),2) for i in reversed(range(n))))
        reduced,steps = ring.reduced()
        self.assertEqual(steps[:2],(("cross","e0",5),("cross","e1",4)))
        self.assertEqual(reduced,ring.contract())
        vertices = tuple(Tensor(name,(carrier,carrier),entries) for name in ("left","right"))
        bridge = Wire("bridge",("left",1),("right",0))
        free = (("right",1),("left",0))
        fabric = Fabric(vertices,(bridge,),free,(carrier,))
        self.assertEqual(fabric.reduced(),(fabric.contract(),(("contract","bridge",0),)))
        self.assertEqual(Fabric((),(),(),(carrier,carrier)).reduced(),({():4},()))
        self.assertEqual(Fabric(vertices,(),tuple(p for v in vertices for p in v.ports)).reduced()[0],
                         Fabric(vertices,(),tuple(p for v in vertices for p in v.ports)).contract())
        # Two independent multiplicity channels in one label space.
        one = Tensor("one",(carrier,),{(0,):1})
        two = Tensor("two",(carrier,),{(1,):1})
        effects = {k:sum(v.entries.get((i,),0)*v.entries.get((j,),0) for v in (one,two))
                   for k in product(range(2),repeat=2) for i,j in (k,)}
        self.assertEqual(effects,{(i,j):int(i==j) for i,j in effects})
        wrong = Tensor("wrong",(Carrier("other",2),),{(0,):1})
        with self.assertRaises(ValueError):
            Fabric((one,wrong),(Wire("bad",("one",0),("wrong",0)),))
        faces,dual = spherical_cubic_dual(THETA)
        self.assertEqual((len(faces),len(dual)),(3,3))
        self.assertTrue(all(i!=j for i,j in dual))

    def test_zero_boundary_cutoff(self):
        for n in range(11):
            self.assertEqual(wigner_six_j((0,0,0,n,n,n)),SignedRoot((-1)**n,Q(1,n+1)))
            self.assertEqual(radial_term(n),(n+1)**2)
        expected = (1,14,55,506,3311,348551)
        for n,value in zip((0,2,4,10,20,100), expected, strict=True):
            self.assertEqual(zero_boundary_cutoff(n),value)
            self.assertEqual(value,Q((n+1)*(n+2)*(2*n+3),6))
        self.assertEqual(wigner_six_j((0,)*6).rational(),1)


if __name__ == "__main__":
    unittest.main()
