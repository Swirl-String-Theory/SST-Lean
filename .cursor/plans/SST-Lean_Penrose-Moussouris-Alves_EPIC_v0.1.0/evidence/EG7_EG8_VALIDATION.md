# E7 validation — Euler potentials, Hopf initial fields and null electrodynamics

## Source witnesses and conventions

P07 is Alves, Hoyos, Nastase and Sonnenschein, *Knotted solutions for linear and nonlinear theories*, Physics Letters B 773 (2017), pp. 412–416, DOI `10.1016/j.physletb.2017.08.063`. EG0 recorded the original five-page PDF at 355,194 bytes with SHA-256 `83ffd8c0012ff180ffa9fc4defbdb4a0839e6c54148e85b1ecdc54d8254548ca`. E7 rechecked the printed formulas in the SCOAP3 publisher copy at 370,057 bytes, SHA-256 `68d10c86f5384fd8f70581a9d74fc2dff54c6deabc7c10602737ead49897d3b6`. That copy retains the same printed pagination. Both frozen SymPy scripts reproduce their recorded stdout with SymPy 1.14.0. [EG0](EG0_RECONCILIATION.md) · [P07 publisher copy](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf)

The derivations use right-handed Cartesian coordinates and Lorentz signature $(-,+,+,+)$. For the dimensionless Maxwell solution set $\mathbf x_{\rm SI}=L\mathbf x$, $t_{\rm SI}=Lt/c$ and divide $\mathbf E+i c\mathbf B$ by a freely chosen electric amplitude. The 3D Euler examples use head $h=p/\rho_f$ for constant fluid mass density $\rho_f$. The null field has a separate electromagnetic energy density $u_{\rm EM}$, with radiation mass-equivalent density $u_{\rm EM}/c^2$ when that conversion is needed.

## P07-S02 · SI potential mapping and independent obstructions

For smooth Euler velocity $v$, constant $\kappa$ and head $h$, set $A=\kappa v$, $\phi=\kappa h$, $B=\nabla\times A$ and $E=-\partial_t A-\nabla\phi$. In SI, $[\kappa]=\mathrm{kg/C}$, $[A]=\mathrm{kg\,m/(C\,s)}$, $[\phi]=\mathrm{kg\,m^2/(C\,s^2)}$, $[E]=\mathrm{kg\,m/(C\,s^2)}$ and $[B]=\mathrm{kg/(C\,s)}$. Euler gives $E=\kappa(v\cdot\nabla)v=\kappa[\omega\times v+\nabla(|v|^2/2)]$. Taking divergence of Euler gives $\Delta h=-\sum_{ij}\partial_i v_j\partial_j v_i$. Lean reuses the T073 potential theorem with $C^2$ hypotheses to obtain both $\nabla\cdot B=0$ and $\nabla\times E=-\partial_t B$ without an Euler assumption. The independent exact runner checks Euler, the dictionary and both homogeneous residuals before testing the vacuum obstructions.

| Euler field | Head | Vacuum Gauss residual | Vacuum Ampère residual |
| --- | --- | --- | --- |
| $(-\Omega y,\Omega x,0)$ | $\Omega^2(x^2+y^2)/2$ | $-2\kappa\Omega^2$ | zero |
| $(U\sin ky,0,0)$ | constant | zero | $(\kappa U k^2\sin ky,0,0)$ |
| zero | constant | zero | zero |

The rotation is a smooth local example. The shear is periodic, and $y=\pi/(2k)$ with $\kappa,U,k>0$ provides a nonzero exact Ampère value. A gauge change of $A$ alters the associated physical $v=A/\kappa$ for nonzero $\kappa$ unless the gradient vanishes. The map uses an independent coefficient and supplies no source or charge law. [T073](../../../../SST/ElectronClosure/ElectromagneticFieldBridge.lean) · [P07, pp. 414–415](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=3)

## P07-S03 · helicity flux, gauge boundary and Clebsch charts

T010 proves the local continuity equation for $q=v\cdot\omega$ under smooth incompressible Euler. The flux is $qv+(h-|v|^2/2)\omega$. Conservation of the spatial integral requires integrability and vanishing integrated boundary flux, for instance on a periodic domain or at infinity with suitable decay. The runner checks the Lamb identity, pressure Poisson identity and local flux on a steady screw with nonzero helicity density. [T010](../../../../SST/Vorticity/Helicity.lean)

With $\nabla\cdot B=0$, Lean verifies $\nabla\chi\cdot B=\nabla\cdot(\chi B)$. In the magnetic helicity difference, the divergence gives $\int_{\partial V}\chi B\cdot n\,dS$ for smooth data on a domain where the divergence theorem applies. On the unit cube, $A=(0,x,0)$ and $B=(0,0,1)$ give differences $1,0,-1$ for $\chi=z,z(1-z),-z$, while $B$ is identical in all three cases. For a global smooth Clebsch representation $v=\lambda\nabla\mu+\nabla\Phi$, the vorticity is $\nabla\lambda\times\nabla\mu$. The triple product in the helicity density reduces to $\nabla\Phi\cdot\omega=\nabla\cdot(\Phi\omega)$. This vanishes on integration under the same flux condition, and nonzero helicity then excludes a single global regular chart. Local charts, multivalued phases and interfaces need their own flux accounting.

Multiplying a velocity by a spatially constant $a$ multiplies helicity by $a^2$. A spatial orientation reversal flips its sign, as the exact reference with reflection $x\mapsto-x$ verifies. The dimensional integral has units $\mathrm{m^4/s^2}$. The normalized topological integral below uses a unit-area pullback. Neither scalar identifies a full knot type or certifies regular vortex-line transport. T013, T015 and T063 require smooth material transport and tube hypotheses for their own conclusions. [P07, Eqs. (7)–(14), (21)–(22)](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=2) · [EG2 knot-information controls](EG2_VALIDATION.md)

## P07-S04 · Bateman identities over the real spacetime domain

Write $R^2=x^2+y^2+z^2$ and $Q=1+R^2-t^2+2it$. The imaginary part of $Q=0$ would force $t=0$, where its real part is positive. Lean checks the denominator guard. For $\alpha=(R^2-t^2-1+2iz)/Q$ and $\beta=2(x-iy)/Q$, the exact rational check differentiates both expressions and obtains

$$F=\nabla\alpha\times\nabla\beta=i(\alpha_t\nabla\beta-\beta_t\nabla\alpha),\qquad
\nabla\cdot F=0,\qquad \nabla\times F=i\partial_t F,\qquad F\cdot F=0.$$

In the last equation the dot is complex bilinear. Lean proves nullity from the Bateman relation through cross-product orthogonality. The rational check also verifies $F\cdot\bar F/2=u$ with the density in S08. At the origin $F=(-4,4i,0)$, and at $(x,y,z,t)=(1,2,3,1)$ the field is $((31+17i)/2500,0,(-17+31i)/2500)$. These signs fix the real and imaginary field convention. The test $\alpha=x+iy$, $\beta=(1+t)z$ gives a null divergence-free gradient pair with nonzero Maxwell residual $(1,i,0)$. The Maxwell and density identities for the explicit Hopfion are symbolic certificates for all real coordinates. [P07, Eqs. (1)–(4)](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=2)

## P07-S05 · power maps and the unit Hopf certificate

For positive integers $m,n$, the chain rule gives $\nabla(\alpha^m)\times\nabla(\beta^n)=mn\alpha^{m-1}\beta^{n-1}F$. Holomorphic reparametrizations use $f'(\alpha)g'(\beta)$ and preserve the Bateman relation by the same products on both sides. Lean checks the cross-product step. The exact test uses $(m,n)=(2,3)$ and verifies the zero multiplier at the origin. For a complex multiplier $a+ib$, both the Poynting numerator and the energy scale by $a^2+b^2$. A nonzero multiplier preserves the normalized velocity wherever $F$ is nonzero. The normalized velocity is undefined at zeros, and the field-line geometry can carry information beyond that velocity.

For one explicit normalized Hopf certificate, at $t=0$ the pair $(\alpha,\beta)$ lies on $S^3$. For $\operatorname{Re}\alpha<1$, divide $(\operatorname{Re}\beta,-\operatorname{Im}\beta,\operatorname{Im}\alpha)$ by $1-\operatorname{Re}\alpha$ for the inverse stereographic map. Infinity maps to $(1,0)$. Use $H=(2\operatorname{Re}(\bar\alpha\beta),2\operatorname{Im}(\bar\alpha\beta),|\alpha|^2-|\beta|^2)$ and the outward orientation on the unit $S^2$. The north and south fibres are $\beta=0$ and $\alpha=0$, corresponding to the compactified $z$-axis and the unit $xy$ circle. Their base values are regular by the complex coordinates $\beta/\alpha$ and $\alpha/\beta$, respectively. With both fibres oriented by positive common phase, the circle is clockwise viewed from positive $z$ and the axis crosses its disk in the negative $z$ direction. The oriented intersection and linking are $+1$.

The exact check computes the pullback of the outward area form divided by $4\pi$ and verifies $d\theta=H^*\omega_{S^2}$ for $\theta=\operatorname{Im}(\bar\alpha\,d\alpha+\bar\beta\,d\beta)/(2\pi)$. With the right-handed spatial orientation the helicity density of $\theta$ is $4/(\pi^2(1+R^2)^3)$, of integral 1. This is a fixed map, normalization and regular-fibre certificate. The general topology theorem for arbitrary power maps, regular values and knot types is `DEFERRED` in Lean. In particular these data do not assign a knot type to every integral curve of a rescaled field. [P07, Eqs. (5)–(14)](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=2)

## P07-S06 · exact finite-energy incompressible initial data

Set $D=1+R^2$ at $t=0$. Differentiating $P=(\alpha\nabla\beta-\beta\nabla\alpha)/2$ gives $\nabla\times P=F$. For $A_0=\operatorname{Im}P$, the exact tests verify

$$A_0=D^{-2}(2(xy+z),1-x^2+y^2-z^2,-2(x-yz)),\qquad
B_0=\nabla\times A_0=4A_0/D,$$

$$|A_0|^2=D^{-2},\quad A_0\cdot B_0=4D^{-3},\quad \nabla\cdot A_0=2y/D^2.$$

Thus $A_0$ itself fails the divergence constraint, for instance by $1/2$ at $(0,1,0)$. Choose the alternative initial velocity $w_0=B_0/4$. It is a curl, hence solenoidal, and the rational formulas are smooth on all of $\mathbb R^3$. The scaled-field identity $w_0\cdot\nabla\times w_0=4D^{-5}$ uses $(\nabla D^{-1}\times A_0)\cdot A_0=0$ and is separately checked by exact differentiation. The energy integrand $|w_0|^2=D^{-4}$ is integrable. The reference checks $w_0\times\nabla\times w_0=(-1/16,0,0)$ at $(1,0,0)$, so vorticity-line identification from velocity streamlines fails there.

For these integrals use $4\pi\int_0^\infty r^2(1+r^2)^{-p}\,dr=2\pi B(3/2,p-3/2)$ for $p>3/2$. The exact totals are $H(A_0)=\pi^2$, $H(w_0)=5\pi^2/16$ and $\int|w_0|^2=\pi^2/8$. The total for $A_0$ is an unnormalized magnetic helicity for the stated field. For $v=U w_0(\mathbf x/L)$ the maximum magnitude is $U$ at the origin, $H(v)=(5\pi^2/16)U^2L^2$, and the kinetic energy is $(\pi^2/16)\rho_f U^2L^3$. Here $U,L,\rho_f$ are prescribed physical inputs. The smooth solenoidal example is initial data for local smooth Euler theory and supports no global evolution or stability claim.

The alternative Leray projection has its own analytic contract. Every derivative of $A_0$ of order $k$ decays as $O(r^{-2-k})$ and $A_0$ belongs to each integer $H^s$. The bounded Fourier multiplier $I-\xi\xi^T/|\xi|^2$ at $\xi\ne0$ preserves these spaces and the curl, and makes velocity solenoidal. Plancherel orthogonality to the divergence-free $B_0$ would preserve $H(A_0)$. The formal whole-space projection, executable reconstruction and evolution are `NOT_RUN`. The exact $B_0/4$ certificate supplies the finite witness for EG7. The compact support in the T015 Biot–Savart result does not apply directly to these fields.

## P07-S07 · SI null stress and source Eq. (36)

Use $u=\epsilon_0(|E|^2+c^2|B|^2)/2$ in $\mathrm{J/m^3}$ and $S=\epsilon_0c^2 E\times B$ in $\mathrm{W/m^2}$, with $\epsilon_0,c>0$ and $\epsilon_0\mu_0c^2=1$. Lean and the independent reference derive the exact gap

$$u^2-|S|^2/c^2=\tfrac{\epsilon_0^2}{4}\bigl[(|E|^2-c^2|B|^2)^2+4c^2(E\cdot B)^2\bigr].$$

For $u>0$, saturation is precisely the two null conditions. Then $n=S/(cu)$ has unit norm and $V=cn$. To verify the stress, write $b=cB$, $s=|E|^2=|b|^2$ and $E\cdot b=0$. The cross-product cofactor identity becomes $(E\times b)_i(E\times b)_j=s^2\delta_{ij}-s(E_iE_j+b_i b_j)$. Dividing by the nonzero $s$ gives the spatial entries of $T=u(1,n)\otimes(1,n)$ in $x^0=ct$, using $T^{ij}=-\sigma^{ij}$ from T089. The temporal entries are $u$ and $S/c$ and the propagation four-vector is null. At zero field the normalized vector is undefined. The directed spatial stress is nonzero for positive $u$. A plane wave with $E_x=cB_y=E_0\cos k(z-ct)$ has $V=c\,e_z$ and zero curl away from its nodes. A static crossed non-null control with $c=\epsilon_0=1$, $|E|=2$, $|B|=1$ and perpendicular axes gives a strict gap $9/4$. [T089](../../../../SST/Radiation/StressEnergyMomentum.lean)

For $F=E+i cB$, the two complex identities are $F\times\bar F=-2i E\times(cB)$ and $F\cdot\bar F=|E|^2+c^2|B|^2$. Both are checked in Lean. Therefore $n=iF\times\bar F/(F\cdot\bar F)$. At the Hopfion origin the correct vector is $(0,0,-1)$ with dimensionless density 16. The printed Eq. (36) gives norm 2. Eq. (35) supplies only $n_z^2$; the exact ratio has $n_z=-1$ at the origin and $n_z=3/5$ at $(x,y,z,t)=(2,0,0,0)$, so choosing the positive square root everywhere fails. [P07, Eqs. (33), (35)–(36), p. 415](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=4)

## P07-S08 · pressureless null flow and divergent helicity

Conservation of the source-free Maxwell stress gives $\partial_tu+\nabla\cdot(uV)=0$ and $\partial_t(uV)+\nabla\cdot(uV\otimes V)=0$. Subtracting $V$ times the first equation from the second leaves $u(\partial_t+V\cdot\nabla)V=0$. Lean checks this cancellation at positive density. It applies to energy transport on this null branch, with a convective velocity of magnitude $c$.

Set $\tau=t-z$, $D=1+x^2+y^2+\tau^2$ and $Q=1+R^2-t^2+2it$. The velocity direction and density from the Bateman field are

$$n=D^{-1}(2(y+\tau x),2(-x+\tau y),x^2+y^2-1-\tau^2),\qquad u=16D^2/(Q\bar Q)^3.$$

The exact check verifies unit speed, zero acceleration, energy continuity and each momentum residual by direct differentiation. It gives $\nabla\cdot n=4\tau/D$ and $n\cdot\operatorname{curl}n=4/D$. At $(t,x,y,z)=(1,0,0,0)$ the divergence is 2 in normalized units, or $2c/L$ for the physical velocity. This is an exact obstruction to constant-density incompressibility. At fixed time, a ball of radius $r$ centred at $(0,0,t)$ gives $16\pi(r-\arctan r)$ for the velocity helicity integral in normalized units. The derivative and zero lower endpoint are checked symbolically. Lean proves unboundedness from $\arctan r<\pi/2$. The SI helicity factor is $c^2L^2$. The electromagnetic energy is finite at fixed time, since $u=O(R^{-8})$, and its normalized integral at $t=0$ is $2\pi^2$. The divergent velocity helicity has no value assigned by subtraction in this dossier. [P07, pp. 415–416](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=4)

## P07-S09 · corrected light-cone reduction and steady slice

For $x^+=t+z$, the computed $n$ has $\partial_+n=0$, so advection becomes $(1-n_z)\partial_\tau n+n_\perp\cdot\nabla_\perp n$. On the branch $d=1-n_z>0$, both numerator and denominator of $\beta=n_\perp/d$ have zero material derivative. The quotient rule gives planar Burgers $\partial_\tau\beta+(\beta\cdot\nabla_\perp)\beta=0$. Lean verifies the quotient cancellation, the exact expression and branch positivity $d=2(1+\tau^2)/D$ for this solution. The exact reduced field is

$$\beta=\frac{(\tau x+y,\tau y-x)}{1+\tau^2}.$$

Its planar divergence is $2\tau/(1+\tau^2)$. With $J(x,y)=(y,-x)$ the characteristics are $X(\tau)=(I+\tau J)X(0)$ and the Jacobian determinant is $1+\tau^2>0$. Thus this smooth branch has no finite-time planar shock. A separate planar continuity equation with constant initial density gives $\rho_2(\tau)=\rho_2(0)/(1+\tau^2)$. This is independent of the three-dimensional Maxwell density. The differentiated Eq. (38) yields $\beta_y=+4/3$ at $x=1/2,y=\tau=0$ when evaluated as a rational expression, while the actual ratio gives $-1/2$. The printed logarithm itself is outside its real domain at this sample. At $x=2,y=\tau=0$, within its real log domain, the printed result is $-4/3$ and the exact ratio is $-2$. Its derivative has a pole at $x^2+y^2=1+\tau^2$, where the actual ratio is smooth. [P07, Eq. (38), p. 415](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=4)

At fixed $\tau$, let $w=n_\perp$ and $G=d\partial_\tau w$. The exact planar checks give $\operatorname{div}_\perp w=4\tau(1+\tau^2)/D^2$ and $\operatorname{curl}_\perp G=-16\tau(1+\tau^2)(2(x^2+y^2)-1-\tau^2)/D^4$. At generic $\tau$ these obstruct the proposed incompressibility and pressure identification. At $\tau=0$, $w=(2y,-2x)/(1+x^2+y^2)$ and $h_2=h_\infty-2/(1+x^2+y^2)$. Direct differentiation gives zero divergence and $(w\cdot\nabla_\perp)w+\nabla_\perp h_2=0$. The $z$-independent 3D lift has pointwise zero helicity. The lift extends uniformly along $z$, and the planar kinetic integral diverges logarithmically because $|w|\sim2/r$. The slice is a steady mathematical solution with its own dimensional amplitude.

For reverse data impose $|w|\le1$ and choose $n_z=\pm\sqrt{1-|w|^2}$ with $1-n_z\ne0$. At $x=1,y=\tau=0$, $|w|=1$, $n_z=0$ and the correct denominator for $\partial_\tau w=\nabla_\perp h_2/(1-n_z)$ is 1. The Eq. (43) denominator $1-|w|^2$ is zero there, with numerator $(1,0)$. The opposite branch choices generally have unequal denominators even with the same $w$. Gradient integrability and smooth branch compatibility are required for reverse initial data, and reconstruction of a Maxwell field is a further obligation. [P07, Eqs. (39)–(43), pp. 415–416](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=5)

## P07-S10 · null preservation for local invariant Lagrangians

With $\epsilon^{0123}=+1$, $\mathcal F_{0i}=-E_i$, $\mathcal F_{ij}=\epsilon_{ijk}B_k$ in normalized units and $*^2=-1$ on 2-forms, take $I=\mathcal F_{\mu\nu}\mathcal F^{\mu\nu}/2$ and $J=\mathcal F_{\mu\nu}(*\mathcal F)^{\mu\nu}/2$. Varying a differentiable local $L(I,J)$ multiplies $\delta\mathcal F$ by $G=L_I\mathcal F+L_J*\mathcal F$ after removing a common factor. Integration by parts with a compactly supported potential variation yields $\partial_\mu G^{\mu\nu}=0$. On a smooth null source-free solution, $I=J=0$ on a neighbourhood, so $L_I,L_J$ are constant and their derivative terms vanish. Lean proves the component product rule with locally constant invariants and cancellation after contraction. The nonzero $L_I(0,0)$ fixes the Maxwell limit up to the conventional overall scale. A linear $J$ term contributes the Bianchi identity. The exact checks include a Born–Infeld square-root representative on its smooth real branch and a local Euler–Heisenberg-type quartic invariant polynomial. [P07, Eqs. (16)–(18), pp. 413–414](https://scoap3-prod-backend.s3.cern.ch/media/files/21355/10.1016/j.physletb.2017.08.063.pdf#page=3)

For $L=-I/2+\gamma I^2+\delta J^2+\theta J$, the static non-null field $E=0$, $B=(x,-y,0)$ solves vacuum Maxwell locally but has $\nabla\times(L_I B)=(0,0,-8\gamma xy)$. Nullity alone also leaves derivative invariants unconstrained by this argument. For the Hopfion at the origin, the tensor $Q_{ab}=\partial_a E\cdot\partial_b E-\partial_a B\cdot\partial_b B$ equals $\operatorname{diag}(0,-64,64,0)$ in normalized coordinates. Its squared Lorentz contraction is 8192. Since $Q_{ab}=-\partial_a\mathcal F_{\mu\nu}\partial_b\mathcal F^{\mu\nu}/2$, this is a nonzero invariant constructed from derivatives despite $I=J=0$ everywhere. Derivative corrections, nonlocal actions, sources and quantum dynamics remain outside the local algebraic result.

## Reproducible checks and open scope

- `py -3.14 -B -m Verification.penrose_eg7 -v` executes 14 named exact reference groups with SymPy 1.14.0. The independent E1–E6 runners cover 55 earlier groups. The frozen P07 replay and new explicit tests use separate code.
- Compile the four `Research/Penrose` E7 modules with `lake env lean -DwarningAsError=true` into a separate object tree on `LEAN_PATH`. Audit `#print axioms` and replay their kernel declarations with `leanchecker`. The full-coordinate rational differentiations and radial integrals are checked by the independent symbolic runner. Lean covers the stated differential or algebraic implications and guards.
- `py -3.14 -B Verification/certify.py` checks the production modules and release-boundary examples separately, with evidence under `.lake/certification/penrose-eg7/`.
- The general topology proof, formal Leray projection and smooth Euler evolution remain outside the kernel checks. Independent physical normalization is `UNRESOLVED`. Independent review, Workbench parity and empirical validation are `NOT_RUN`.

## Gate outcome

| Gate | Result | Verified scope |
| --- | --- | --- |
| EG7 | `PASS` | P07-S02–S06. Both homogeneous Maxwell identities, independent Gauss and Ampère obstructions, helicity boundary, exact Bateman data, fixed unit Hopf certificate and the finite $B_0/4$ initial field. |
| EG8 | `PASS` | P07-S07–S10. SI null tensor and ratio, sign and branch controls, exact dust conservation and divergence obstruction, corrected light-cone reduction, steady planar slice and the local invariant NLED implication. |

All four research modules compiled with warnings treated as errors and passed kernel replay. The transitive audit covered 29 public theorems and found only `propext`, `Classical.choice` and `Quot.sound`. All 14 new exact test groups and 55 E1–E6 regression groups passed. The two frozen P07 output replays matched. The full topology theorem, formal Leray projection and experimental or physical gates retain the statuses above.

Production certification on the working tree at base `fd392495` passed G0–G6 with 159 replayed modules, 2,556 audited registrations and 237 passing regressions. The certificate records the final E7 reference runner fingerprint. The G5 audit passed and physical closure remains `UNRESOLVED`. Production G7–G9 were `NOT_RUN`.

All 19 frozen bundle fingerprints matched. The contents of the 115 paths with pre-existing local changes were preserved, including the complete previous contents of `VALIDATION.md` before adding the E7 entry.
