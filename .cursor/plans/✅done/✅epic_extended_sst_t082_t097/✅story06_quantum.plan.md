---
name: Story 06 Quantum Mechanics (SST_T092-T093)
overview: Formalize Hilbert-space states, density matrices, purity, Born rule, Luders update, general Robertson uncertainty (SST_T092), plus unitary evolution exp(-i t H/hbar), Schrodinger-Heisenberg-Ehrenfest dynamics, Canon R<->T measurement-bridge rate equation, delay mode selection, and hbar->0 Madelung-Hamilton-Jacobi classical limit with Canon L7669 hbar dimensional audit (SST_T093).
todos:
  - id: s06-lean
    content: Implement SST/Quantum/HilbertStatesBornRule.lean, UnitaryEvolutionEhrenfest.lean, and ClassicalLimitMadelung.lean
    status: completed
  - id: s06-registry
    content: Wire SST.lean, register SST_T092 and SST_T093 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_quantum.py
    status: completed
  - id: s06-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 06 · Kwantummechanica (`SST_T092`, `SST_T093`)

## Deliverables

- `SST/Quantum/HilbertStatesBornRule.lean` (`SST_T092`): dichtheidsoperatoren, zuiverheid $\mathrm{Tr}(\rho^2)\le 1$, PVM Born-meetregel, Lüders-toestandsupdate en algemene Robertson-onzekerheidsrelatie.
- `SST/Quantum/UnitaryEvolutionEhrenfest.lean` (`SST_T093`): unitaire evolutiegroep $U(t)=\exp(-itH/\hbar)$, Schrödinger-ODE, Von Neumann, Schrödinger↔Heisenberg, Ehrenfest-stelling, Canon `R ↔ T` meetbrug-snelheidsvergelijking (`eq:rt_phase_rate_equation`), en vertraagde modeselectie (`L6707` / `A067`).
- `SST/Quantum/ClassicalLimitMadelung.lean` (`SST_T093`): Canon `Effective Quantum Bridge` (`eq:madelung_ansatz_appendix`–`eq:two_component_bridge`, ontologie $\rho_\psi \neq \rho_{\mathrm{sub}} \neq \rho_f$, dimensionele $\hbar\partial_t\theta$-audit op Canon L7669), uniforme `O(ħ²)` Bohm-kwantumdruk-limiet $\hbar\to 0$, en `A042`/Euler non-derivation guard.
- `Integration/T092_HILBERT_BORN_RULE.md`, `Integration/T093_UNITARY_EVOLUTION_CLASSICAL_LIMIT.md`, `Verification/test_extended_quantum.py`.

## Checklist

- [x] Lean-modules `SST/Quantum/*.lean` groen
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T092`, `SST_T093`), ledgers en `Verification/test_extended_quantum.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 06 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story06-windows/CERTIFICATE.json` (G0–G6 PASS, 90 families, 2483 declaraties, 153 modules)
- Commit: `git log -1 --format=%h -- Integration/T092_HILBERT_BORN_RULE.md`
