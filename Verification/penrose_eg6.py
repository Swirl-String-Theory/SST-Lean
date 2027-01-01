"""Independent exact controls for E6 plus named optical diagnostics."""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product

from Research.Penrose.direction_diagrams import rational_rank
from Research.Penrose.massive_kinematics import (
    SIGN, future_gram, gram, inertia, inner, matrix_product, matrix_vector, pair_invariant,
    pair_momentum_squared, pauli_lubanski, quarter_turn_wigner_d, relative_angle_cosine,
    relative_helicity, rest_projection, standard_boost, two_projections, wigner_rotation,
)
from Research.Penrose.operational_geometry import (
    IndependentReading, RadarReading, conformal_curvature, coordinate_light_speed, jacobi_axis,
    latent_moments, null_ray_slice, twistor_inner,
)


def diagonal(values):
    return tuple(tuple(value if i==j else 0 for j in range(len(values)))
                 for i,value in enumerate(values))


def dot(left,right):
    return sum(a*b for a,b in zip(left,right,strict=True))


def add(left,right):
    return tuple(a+b for a,b in zip(left,right,strict=True))


class RadarAndOptics(unittest.TestCase):
    def test_radar_and_independent_rod(self):
        rod = IndependentReading.from_patch(1,1,1,2)
        radar = RadarReading.from_clock(1,rod.clock_duration)
        self.assertEqual((radar.length,radar.speed(),rod.rod_length,rod.speed()),(Q(1,2),1,1,2))
        for lapse,rod_scale,light,sample in ((Q(1,2),1,3,7),(2,Q(4,5),11,3),(1,1,1,1)):
            u = coordinate_light_speed(light,lapse,rod_scale)
            self.assertEqual(IndependentReading.from_patch(lapse,rod_scale,sample,u).speed(),light)
            self.assertEqual(coordinate_light_speed(light,5*lapse,5*rod_scale),u)
        self.assertEqual(coordinate_light_speed(1,Q(1,2),1),Q(1,2))
        self.assertEqual(coordinate_light_speed(1,Q(1,2),Q(1,2)),1)
        with self.assertRaises(ValueError):
            coordinate_light_speed(1,0,1)
        with self.assertRaises(ValueError):
            RadarReading.from_clock(1,0)

    def test_clock_only_numeric_references(self):
        with localcontext() as context:
            context.prec = 55
            c, v = Decimal(299792458), Decimal("1093845.63")
            beta = v/c
            lapse = (1-beta*beta).sqrt()
            self.assertAlmostEqual(beta,Decimal("0.0036486762785740260350"),places=22)
            self.assertAlmostEqual(lapse,Decimal("0.99999334355855297923"),places=20)
            self.assertAlmostEqual(c*lapse,Decimal("299790462.4490570646"),places=10)
            self.assertEqual(c*lapse/lapse,c)
            self.assertAlmostEqual((1+beta*beta).sqrt()/lapse,
                                   Decimal("1.00001331292720284415"),places=20)
            self.assertEqual(coordinate_light_speed(299792458,1,1),299792458)

    def test_conformal_curvature_and_dual_cone(self):
        for slope in (Q(0), Q(2,3), Q(-3,2)):
            ricci, scalar, weyl = conformal_curvature(slope)
            self.assertEqual(ricci,diagonal((2*slope**2,0,-2*slope**2,-2*slope**2)))
            self.assertEqual(scalar,-6*slope**2)
            self.assertEqual(set(weyl),{0})
        omega = Q(3,2)
        for k in ((5,3,4,0),(2,1,0,0)):
            form = -inner(k,k)
            self.assertEqual(omega**2*form == 0,form == 0)
            self.assertEqual(form/omega**2 == 0,form == 0)
        # For f = κ x, Γ(k,k) is parallel to each null vector k.
        k = (5,3,4,0)
        dfk = Q(2,3)*k[1]
        self.assertEqual(tuple(2*dfk*x for x in k),(20,12,16,0))

    def test_weak_field_bound_and_independent_scale(self):
        with localcontext() as context:
            context.prec = 50
            for gamma in map(Decimal, ("-1","0","1","2.5")):
                delta = Decimal("0.01")
                d0 = 1-2*delta
                constant = 2*abs(1+gamma)/d0+2*(1+gamma)**2/d0**2
                for step in (-10,-7,0,4,10):
                    w = Decimal(step)/1000
                    index = ((1-2*gamma*w)/(1+2*w)).sqrt()
                    self.assertLessEqual(abs(index-(1-(1+gamma)*w)),constant*w*w)
        potential, c, velocity = Q(-9,2),Q(11),Q(3)
        self.assertEqual(1+2*potential/c**2,1-velocity**2/c**2)


class ReductionAndTwistors(unittest.TestCase):
    def test_symplectic_shears_and_tidal_dynamics(self):
        j = ((0,0,1,0),(0,0,0,1),(-1,0,0,0),(0,-1,0,0))
        for d in (1,2):
            transfer = ((1,0,1,0),(0,1,0,d),(0,0,1,0),(0,0,0,1))
            self.assertEqual(matrix_product(matrix_product(tuple(zip(*transfer)),j),transfer),j)
        flat = jacobi_axis(1,0)
        focusing, defocusing = jacobi_axis(1,1),jacobi_axis(1,-1)
        self.assertEqual(flat[0][1],1)
        self.assertAlmostEqual(focusing[0][1],0.8414709848078965)
        self.assertAlmostEqual(defocusing[0][1]/focusing[0][1],1.396603346827919)
        for m in (flat,focusing,defocusing):
            self.assertAlmostEqual(m[0][0]*m[1][1]-m[0][1]*m[1][0],1)
        for curvature in (0,1,-1):
            self.assertEqual(jacobi_axis(0,curvature),((1,0),(0,1)))

    def test_regular_flat_ray_slice_and_induced_form(self):
        x, p = (10,1,2,3),(5,3,4,0)
        generator = (-p[0],*p[1:])
        sliced = null_ray_slice(x,p)
        self.assertEqual(sliced[0],0)
        self.assertEqual(null_ray_slice(add(x,tuple(7*v for v in generator)),p),sliced)
        self.assertEqual(null_ray_slice(x,tuple(2*v for v in p)),sliced)
        with self.assertRaises(ValueError):
            null_ray_slice(x,(0,0,0,0))
        with self.assertRaises(ValueError):
            null_ray_slice(x,(5,0,0,0))

        def form(v,w):
            return dot(v[0],w[1])-dot(v[1],w[0])

        zero = (0,)*4
        positions = [((0,*(int(i==j) for j in range(1,4))),zero) for i in range(1,4)]
        momenta = [(zero,(Q(p[i],p[0]),*(int(i==j) for j in range(1,4)))) for i in range(1,4)]
        basis = positions+momenta
        for v in basis:
            self.assertEqual(form((generator,zero),v),0)
        restricted = tuple(tuple(form(v,w) for w in basis) for v in basis)
        self.assertEqual(rational_rank(restricted),6)

    def test_twistor_null_plane_and_phase(self):
        y = tuple((a,0) for a in (1,0,1,0))
        z = tuple((a,0) for a in (1,0,-1,0))
        q = tuple((a,0) for a in (0,1,0,1))
        summed = tuple((a+c,b+d) for (a,b),(c,d) in zip(y,z,strict=True))
        self.assertEqual(twistor_inner(y,y),(0,0))
        self.assertEqual(twistor_inner(z,z),(0,0))
        self.assertEqual(twistor_inner(y,z),(2,0))
        self.assertEqual(twistor_inner(summed,summed),(4,0))
        self.assertEqual(twistor_inner(y,q),(0,0))
        for a,b,c,d in product(range(-1,2),repeat=4):
            element = ((a,b),(c,d),(a,b),(c,d))
            self.assertEqual(twistor_inner(element,element),(0,0))
        twisted = tuple((-b,a) for a,b in summed)
        self.assertEqual(twistor_inner(twisted,twisted),(4,0))

    def test_latent_same_single_rate_different_joint(self):
        sharp = latent_moments(((1,Q(1,2)),))
        unresolved = latent_moments(((Q(1,2),0),(Q(1,2),1)))
        self.assertEqual(sharp,(Q(1,2),Q(1,4),0))
        self.assertEqual(unresolved,(Q(1,2),Q(1,2),Q(1,4)))
        with self.assertRaises(ValueError):
            latent_moments(((Q(1,2),0),))


P1,P2,P3 = (5,3,0,0),(5,0,3,0),(5,0,0,3)


class MassiveKinematics(unittest.TestCase):
    def test_gram_inertia_pair_mass_and_threshold(self):
        matrix = gram((P1,P2,P3))
        self.assertEqual(matrix,((16,25,25),(25,16,25),(25,25,16)))
        self.assertEqual(matrix_vector(matrix,(1,1,1)),(66,66,66))
        self.assertEqual(matrix_vector(matrix,(1,-1,0)),(-9,9,0))
        self.assertEqual(matrix_vector(matrix,(1,0,-1)),(-9,0,9))
        self.assertTrue(future_gram(matrix))
        self.assertEqual(inertia(((0,1),(1,0))),(1,1,0))
        invalid = tuple(tuple(1 if i==j else 2 for j in range(5)) for i in range(5))
        self.assertEqual(inertia(invalid),(1,4,0))
        self.assertFalse(future_gram(invalid))
        self.assertEqual(inner(add(P1,P2),add(P1,P2)),82)
        self.assertEqual((inner(P1,P2)**2-inner(P1,P1)*inner(P2,P2))/82,Q(9,2))
        self.assertEqual(pair_invariant(1,4,4,8),16)
        self.assertEqual(pair_momentum_squared(1,4,4,8),0)
        self.assertGreater(pair_momentum_squared(1,3,4,10),0)
        with self.assertRaises(ValueError):
            pair_momentum_squared(1,3,1,1)
        projected = rest_projection(P1,P2)
        self.assertEqual(inner(P1,projected),0)
        self.assertEqual(inner(projected,projected),Q(-369,16))

    def test_pauli_lubanski_and_signed_vertex(self):
        j = ((0,0,0,0),(0,0,-3,2),(0,3,0,-1),(0,-2,1,0))
        rest_w = pauli_lubanski((4,0,0,0),j)
        self.assertEqual(rest_w,(0,4,8,12))
        self.assertEqual(inner(rest_w,rest_w),-16*14)
        w = pauli_lubanski(P1,j)
        self.assertEqual(w,(3,5,10,15))
        self.assertEqual(inner(w,P1),0)
        x_lower = tuple(s*x for s,x in zip(SIGN,(2,3,4,5),strict=True))
        p_lower = tuple(s*p for s,p in zip(SIGN,P1,strict=True))
        orbital = tuple(tuple(x_lower[i]*p_lower[k]-x_lower[k]*p_lower[i] for k in range(4))
                        for i in range(4))
        self.assertEqual(pauli_lubanski(P1,orbital),(0,0,0,0))
        momenta = (P1,P2,tuple(-v for v in add(P1,P2)))
        tensors = (j,j,tuple(tuple(-2*v for v in row) for row in j))
        vectors = tuple(pauli_lubanski(p,J) for p,J in zip(momenta,tensors,strict=True))
        for k in range(3):
            self.assertEqual(sum(inner(vectors[k],momenta[l]) for l in range(3) if l!=k),0)
        self.assertEqual(sum(inner(vectors[k],momenta[(k+1)%3]) for k in range(3)),0)
        self.assertEqual(rational_rank(((1,1,0,0,0,0),(0,0,1,1,0,0),
                                       (0,0,0,0,1,1),(1,0,1,0,1,0))),4)

    def test_helicity_dilation_and_classically_forbidden_wigner_entry(self):
        j = ((0,0,0,0),(0,0,-1,0),(0,1,0,0),(0,0,0,0))
        w = pauli_lubanski(P1,j)
        a = Q(3,2)
        scaled = tuple(tuple(a*x for x in p) for p in (P1,P2,P3))
        beta = relative_angle_cosine(P1,P2,P3)
        self.assertEqual(beta.rational(),Q(25,41))
        self.assertEqual(relative_angle_cosine(*scaled),beta)
        self.assertEqual(relative_helicity(scaled[0],scaled[1],tuple(a*x for x in w)),
                         relative_helicity(P1,P2,w))
        with self.assertRaises(ValueError):
            relative_helicity(P1,P1,w)
        residual = two_projections(2,2,2,0)
        self.assertEqual((residual.status,residual.residual_squared),("forbidden",-4))
        self.assertEqual(quarter_turn_wigner_d(4,0,0).rational(),Q(1,4))
        self.assertEqual(two_projections(2,1,-1,-1).status,"collinear")
        self.assertEqual(two_projections(2,1,1,-1).status,"forbidden")
        self.assertEqual(two_projections(5,3,4,0).status,"planar")
        self.assertEqual(two_projections(6,3,4,0).status,"two_orientations")

    def test_wigner_section_and_cocycle(self):
        identity = diagonal((1,1,1,1))
        rest = (4,0,0,0)
        self.assertEqual(standard_boost(rest),identity)
        first,second = standard_boost(P1),standard_boost(P2)
        self.assertEqual(matrix_vector(first,rest),P1)
        rotation = wigner_rotation(second,P1)
        self.assertEqual(matrix_vector(rotation,rest),rest)
        self.assertEqual(rotation[0],(1,0,0,0))
        self.assertNotEqual(rotation,identity)
        self.assertEqual(wigner_rotation(matrix_product(second,first),P3),
                         matrix_product(wigner_rotation(second,matrix_vector(first,P3)),
                                        wigner_rotation(first,P3)))
        with self.assertRaises(ValueError):
            standard_boost((1,1,0,0))
        with self.assertRaises(ValueError):
            wigner_rotation(diagonal((1,-1,1,1)),P1)


if __name__ == "__main__":
    unittest.main()
