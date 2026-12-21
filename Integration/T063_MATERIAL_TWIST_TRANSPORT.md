# T063 · Material transport of twist

## What Lean proves

Let `X(t,x)` be a spatial motion with the identity as its initial slice.
Lean constructs the transported oriented core with position `X(t,C(s))`
and tangent `DₓX(t,C(s)) C'(s)`. A jointly `C²` motion on an open
connected time strip with injective spatial slices preserves the Gauss
linking of two initially disjoint cores by T013. For the T061 Ruban
tube, distinct supported planar labels start disjoint and their linking
is `m−6`, where the phase satisfies `χ(q+2π)=χ(q)+2πm`.

Kelvin (T009) conserves the circulation `Γ` around a smooth material
meridian in an unforced incompressible Euler solution. The initial
meridian is the oriented boundary of the T061/T062 normal disk, and
the initial velocity must agree with the certified Biot–Savart
velocity. Its circulation is supplied by the existing polar Stokes
theorem. The meridian is distinct from the longitudinal vortex strands.

The square of this circulation times the transported strand linking
is `Γ²(m−6)`, the actual **initial** total helicity from T061. The
comparison also holds for the initial velocity obtained by a T062
translation and positive circulation-normalized dilation. The geometric
and Kelvin lemmas give the two inputs to this comparison.

If a later normal ribbon represents the advected centerline and the
advected edge, and the T014 Călugăreanu–White identity holds for both
endpoint ribbons at the indicated widths, then

\[
\mathrm{Tw}_1-\mathrm{Tw}_0
  = -\bigl(\mathrm{Wr}_1-\mathrm{Wr}_0\bigr).
\]

Thus constancy of the geometric twist follows when writhe is also
constant. See [the main Lean module](../SST/FiniteCore/MaterialTwistTransport.lean).

## T049 on the constructed flow

The optional [EulerBridge module](../EulerBridge/SSTEulerBridge/MaterialTwistTransport.lean)
uses the finite-horizon Cauchy theorem on the actual constructed flow.
Both vorticity and the oriented strand tangent are pushed forward by
the **same** label derivative. For each interior profile sample the
signed initial factor `G/J` therefore satisfies
`(G/J) C_t'(s) = 2π curl(u)(t,C_t(s))`. The hypotheses are the pinned
smooth time-field and classical Euler conditions in the T049 bridge,
agreement of the initial velocity with the certified Biot–Savart
velocity, ambient differentiability at the curl evaluation points,
the coherent Ruban phase increment and an interior sample. The factor
in this statement is evaluated at the initial label.

## Open obligations

- For a specified nonzero Ruban state, supply a compatible Euler
  evolution in the stated class and the material-loop witnesses used
  by Kelvin. The main geometric theorem uses joint smoothness on an
  open time strip and injectivity there. The optional EulerBridge
  theorem discharges the pointwise Cauchy transport on the closed
  finite interval.
- Certify a later Euclidean normal framing of the advected edge, or a
  disjoint deformation to a suitable normal edge, and the applicable
  T014 endpoint identities. General transport can deform normal
  disks and change writhe.
- To identify the transported weight with the **later** volume
  helicity of the Euler solution, supply a compatible helicity
  conservation argument or a later strand-current realization with
  the required analytic hypotheses.
- Transport of a particular local phase derivative or proof of its
  constancy requires an evolution law and a specified framing gauge.
  Selection of an integer sector, equilibrium and stability are
  separate problems.
