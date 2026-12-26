---
name: Story 07 Entanglement, Bell-CHSH and No-Signalling (SST_T094-T095)
overview: Formalize bipartite tensor states, partial trace, separability criterion, maximally entangled Bell states, SST-77 shared-circulation overlap/delay triad (SST_T094), plus measure-theoretic LHV Bell-CHSH bound |S|<=2, quantum singlet 2*sqrt(2) violation, SST-77 triangular-vs-cosine obstruction, SST-76 visibility threshold, SOS Tsirelson bound, and quantum no-signalling theorem (SST_T095).
todos:
  - id: s07-lean
    content: Implement SST/Entanglement/BipartiteStates.lean, BellCHSH.lean, and TsirelsonNoSignalling.lean
    status: completed
  - id: s07-registry
    content: Wire SST.lean, register SST_T094 and SST_T095 in THEOREM_REGISTRY.json, write ledgers and Verification/test_extended_entanglement.py
    status: completed
  - id: s07-certify
    content: Pass lake build, -DwarningAsError=true, and full G0-G6 certify.py; update ROADMAP/VALIDATION, check off, ✅-rename, and commit
    status: completed
isProject: true
---

# Story 07 · Verstrengeling, Bell-grenzen & No-Signalling (`SST_T094`, `SST_T095`)

## Deliverables

- `SST/Entanglement/BipartiteStates.lean` (`SST_T094`): bipartiete toestanden, Kronecker-product, partiële spoor `partialTraceB`, tweequbit-separabiliteitscriterium ($\det M_\Psi = 0 \iff \mathrm{Tr}(\rho_A^2)=1$), alle 4 Bell-toestanden (`T077` `spinSinglet`), en **SST-77 gedeelde-circulatie overlap- en vertragingstriade** (`|O_AB| ≤ 1`, `O_AB(α) = (r_c/L) cot α`, `2 κ_AB τ < π/2`).
- `SST/Entanglement/BellCHSH.lean` (`SST_T095`): maattheoretische LHV Bell–CHSH $|S| \le 2$, exacte singlet-correlatie $-\langle \hat{a}, \hat{b}\rangle$ en $2\sqrt{2}$-schending, **SST-77 Triangulaire-vs.-Cosinus-Obstructie** ($C_{\mathrm{tri}} \neq \cos$, $|S_{\mathrm{tri}}| \le 2$), en **SST-76 zichtbaarheidsdrempel** ($A_{\mathrm{SST}} > 1/\sqrt{2}$).
- `SST/Entanglement/TsirelsonNoSignalling.lean` (`SST_T095`): constructief SOS-bewijs van Tsirelson $|S_Q| \le 2\sqrt{2}$, **Kwantum No-Signalling-stelling**, SST-77 4-laags Bell-kloofcontract en Canon `eq:pauli_barrier_regularized`-scheiding.
- `Integration/T094_BIPARTITE_ENTANGLEMENT.md`, `Integration/T095_BELL_TSIRELSON_NOSIGNALLING.md`, `Verification/test_extended_entanglement.py`.

## Checklist

- [x] Lean-modules `SST/Entanglement/*.lean` groen
- [x] `SST.lean`, `THEOREM_REGISTRY.json` (`SST_T094`, `SST_T095`), ledgers en `Verification/test_extended_entanglement.py` bijgewerkt
- [x] `python -B Verification/certify.py` (`G0–G6 PASS`), `ROADMAP.md`/`VALIDATION.md` bijgewerkt, Story 07 afgevinkt, `✅`-hernoemd en gecommit

## Trace

- Certificaat: `.lake/certification/extended-story07-windows/CERTIFICATE.json` (G0–G6 PASS, 92 families, 2517 declaraties, 156 modules, 223 Python-tests)
- Commit: `git log -1 --format=%h -- Integration/T094_BIPARTITE_ENTANGLEMENT.md`
