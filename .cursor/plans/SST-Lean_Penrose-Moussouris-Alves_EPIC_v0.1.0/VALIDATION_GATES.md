# Epic validation gates — planned, not certified

Status codes: SOURCE_CHECKED (metadata or source read); REFERENCE_PASS (exact external fixture only); DERIVED (draft mathematical reasoning); DEFERRED (explicitly excluded until prerequisites); BLOCKED (missing required independent physical input); NOT_RUN (no actual Lean/CPU/GPU or empirical session). None implies kernel proof. Gate IDs are local, separate from historical SST release gates.

| gate | minimum acceptance | source gates | draft status |
|---|---|---|---|
| EG0 frozen baseline | verify hashes/HEAD/toolchain/Canon/Rosetta and registry, current AGENTS and release constraints; source errata & missing scan pages tracked | all G0 | source+metadata checked; Lean baseline NOT_RUN |
| EG1 spin/diagram normalization | positivity, exact examples, independent signed and positive norm adapters; reciprocal witness | P01 G1–G3; P03 G1–G3 | reference fixtures in individual plans; Lean NOT_RUN |
| EG2 Reidemeister & topology | typed local equalities and generic/specialized distinction; unlink/trefoil/mirror collapse still negative control; scoped state sums | P03 G4–G5 + v0.2.0 gates | reference fixtures; Lean NOT_RUN |
| EG3 CG & directions | full tree projector proof; finite-spin moment/bias and PSD/rank criterion, malformed/zero denominator controls | P01 G4; P04 G1–G6/G8–G9 | derivations/reference checks; Lean NOT_RUN |
| EG4 exact measurement | actual transfer/backaction; two estimators; joint witness with common state; orientation negative controls | P04 G7; P05 G1–G8 | exact finite checks; general Lean NOT_RUN |
| EG5 recoupling/fabrics | pentagon; tetrahedron realizability control; regulated divergence; asymptotic separated from exact equality | P06 G1–G7 | P06 finite checks PASS as reported; general / asymptotic NOT_RUN |
| EG6 operational/relativistic | no circular radar metrology; conformal and symplectic guard; massive Lorentz domain and scale; continuum explicitly deferred unless proven | P02 G1–G5; P06 G8–G9 | derived & reference fixtures; Poincare continuum DEFERRED |
| EG7 EM/Euler & topology | both homogeneous Maxwell identities; Gauss/Ampère failures; gauge boundary; Bateman identities and exact finite initial vorticity; Hopf normalization distinct | P07 G1–G5 | P07 symbolic fixtures PASS; general/analytic topology or Leray proof NOT_RUN |
| EG8 null/NLED | units, rank-one stress, factor/branch checks, dust divergence/hel. divergence, corrected light-cone, restricted L(I,J) | P07 G6–G9 | exact symbolic residual checks PASS; Lean NOT_RUN |
| EG9 physical bridge | derive independent normalization and joint carrier/dynamics/readout/metrology; no fitted target leakage; T066–T068 scale obstructions | P01 G5/G9, P02 G9, P03 G9, P04 G10, P05 G9, P06 G10, P07 G10 | BLOCKED, empirical NOT_RUN |
| EG10 kernel+regression | clean targeted/full Lean builds with logs; #print axioms/transitive assumptions; no sorry/admit/unauthorized axioms; replay independent fixtures; no import cycle; immutable parents | P01 G6, P02 G6, P03 G6, P04 G11, P05 G10, P06 G11, P07 G11 | NOT_RUN |
| EG11 independent review & Workbench | authorized independent reviewer actually signs scope and proof audit; CPU/GPU parity only for applicable executed lanes; no simulated records | P01 G7/G8, P02 G7/G8, P03 G7/G8, later plan review gates | NOT_RUN; do not imply reviewer assigned |
| EG12 decision | record actual proof/physical/provenance/empirical status, open obligations, decision packet; no allocate/publish without separate authorization | all final review stories | VERIFY_ONLY, allocation NOT_AUTHORIZED |

## Evidence packet schema (suggested)

For every story record local ID, source locator + digest, pinned commit/toolchain and actual changed paths, mathematical statement and assumptions with units/domain, checks executed and exact command/output references, Lean proof status and transitive axiom footprint, independent reference result, numerical diagnostics and precision, physical applicability, provenance independence (calibrated vs derived), empirical status, reviewer record, blocking issues/next action. For each incorrect printed formula preserve original text locator, corrected candidate and executable negative witness; avoid assuming the authors agree.

## Independent tests to retain

- Graph sign, empty loop and zero labels; raw vs normalized factorial controls; Reidemeister RII/RIII vs RI framing, A=-1 vs generic.
- Orthogonality, probability sum and branch zero guards, transfer repeated not IID, negative Gram (rank >3), reflection and noncommutation.
- Exact CG finite overlap, pentagon, local admissibility/forbidden tetrahedron, finite state-sum gauge divergence (cutoff dependent), separately label semiclassical diagnostics.
- Radar length definition cannot test propagation; independent scale/clock/rod and conformal metric counterexamples, mass-scale nonselection; massive relative helicity domain.
- P07 symbolic files and logs in evidence/; rerun them and then independently prove statements in Lean. Check center velocity ratio, dust divergence, R³ helicity integral divergence, exact finite B0/4 field; no full PDE simulation. Cross-check signs and source corrections.
- Physical: independent κ, action scale, material vs propagation velocity, charge/source/energy-momentum, measured clock and dispersion; do not reuse calibrated canon parameters as validation targets.

No empirical or Workbench run is implied. A deferred branch is not a pass and should not block an explicitly scoped verified mathematical subset unless required for the proposed publication.
