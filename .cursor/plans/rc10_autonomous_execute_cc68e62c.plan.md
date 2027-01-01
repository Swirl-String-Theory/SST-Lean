---
name: RC10 Autonomous Execute
overview: Leg RC10_EXECUTE vast met jouw autonome beslisregels (alternatieve routes, PARTIAL/BLOCKED, dynamische scheduler, stop alleen bij Canon/axioma/release/git). Geen auto-commits/push; Lean S1–S9 pas na goedkeuring van dit plan.
todos:
  - id: write-rc10-execute-json
    content: Create Integration/Decisions/RC10_EXECUTE.json with autonomous policy + stop_only_for + scheduler
    status: pending
  - id: supersede-rc10-plan
    content: Annotate RC10_PLAN.json + Decisions README for RC10_EXECUTE
    status: pending
  - id: update-rc10-epic-policy
    content: Embed AUTHORIZE autonomous prompt + RC9 contrast into epic.plan.md Trace
    status: pending
  - id: seed-ledgers-queue
    content: Create RC10_DECISION_LOG, BLOCKER_LEDGER, PROOF_OBLIGATION_QUEUE skeletons
    status: pending
  - id: close-owner-review-gate
    content: Mark owner-review-gate completed in rc10 meta plan; do not archive epic
    status: pending
isProject: false
---

# RC10 Autonomous EXECUTE — beslisregels vastleggen

## Beslissingen (owner, locked)

- **Autonoom tussen stories:** geen herhaalde goedkeuring S0–S9; dynamische dependency graph; blocker isoleert alleen dependents.
- **Stop alleen voor:** Canon/constanten, nieuw fysisch postulaat, nieuwe axioma’s, destructieve rewrite van bewijzen/releases, CURRENT/releasepromotie, ongeautoriseerde commits/pushes/publicatie.
- **Bewijsbar ongewijzigd (1B):** Lean kernel + reproduceerbare numeriek; `FORMAL_COMPLETE` alleen met kernel-geverifieerde verplichte endpoints.
- **Git ongewijzigd:** **geen automatische commits/pushes** (expliciete owner-ask blijft vereist voor commits).
- **G7–G9:** uitgesteld tot v0.4.0; geen RC10-blokkade.
- **Status:** `EXPLORATORY_NOT_CERTIFIED`; CURRENT ongemoeid.

## Wat dit plan wél / niet doet bij EXECUTE

**Wel (na jouw plan-goedkeuring):** decision records + epic/policy-tekst bijwerken zodat agents de autonome modus volgen; blocker ledger + decision-log schemas; scheduler-prioriteit vastleggen; S1 als eerste uitvoerbare proof obligation markeren.

**Niet in deze planningsstap:** Lean-implementatie van S1–S9 (dat is de volgende EXECUTE-fase nadat `RC10_EXECUTE.json` bestaat). Dit plan is de autorisatie-en-policy write.

## Deliverables

1. **[`Integration/Decisions/RC10_EXECUTE.json`](Integration/Decisions/RC10_EXECUTE.json)** (nieuw)
   - `authorization: RC10_EXECUTE`
   - `mode: autonomous_proof_research`
   - `authorized_stories: S0–S9` (S0 al CONTRACT_COMPLETE)
   - `owner_reapproval_between_stories: false`
   - `autonomous_decision_policy`: jouw tabel 1 (Lean fail → alternative; Mathlib gap → supporting lemma; too general → restricted variant + keep obligation; counterexample → FALSIFIED; numeric fail → diagnose, no post-hoc threshold; physical missing → conditional; target-dep → independent route else UNRESOLVED; blocked story → block dependents only; T056 fail → keep T(2,3); new ID → overlap check + proposal only; certify fail → fix/retry; G7–G9 deferred)
   - `stop_only_for`: Canon, new physical postulate, new axioms, destructive proof/release edits, CURRENT/release, unauthorized commit/push/publish
   - `git_policy`: `automatic_commits: false`, `push: false`
   - `scheduler`: highest-priority executable obligation with satisfied prerequisites; revisit blockers after relevant wins; no endless same failed approach
   - `completion_vocabulary`: inclusief `FALSIFIED`
   - `supersedes`: [`RC10_PLAN.json`](Integration/Decisions/RC10_PLAN.json) scope for Lean execution (`s1_to_s9_lean_implementation` unlocked)

2. **Update [`Integration/Decisions/RC10_PLAN.json`](Integration/Decisions/RC10_PLAN.json)**
   - Annotatie: superseded for execution by `RC10_EXECUTE`; S0 audit remains valid baseline.

3. **Update [`Integration/Decisions/README.md`](Integration/Decisions/README.md)**
   - Rij voor `RC10_EXECUTE.json` (AUTHORIZED autonomous).

4. **Update epic [`epic_rc10_electron_closure_proof/epic.plan.md`](.cursor/plans/epic_rc10_electron_closure_proof/epic.plan.md)**
   - Sectie **AUTHORIZE RC10_EXECUTE — AUTONOMOUS PROOF RESEARCH MODE** (jouw prompt, compact maar volledig).
   - Execution policy: RC9-contrast tabel (contracts vs proofs; sequential checkoff vs dynamic obligations).
   - Trace: link naar `RC10_EXECUTE.json`; first runnable proof = S1 kinetic energy.
   - Hard rule: plan/contract ≠ `FORMAL_COMPLETE`.

5. **Operational ledgers (skeletons, ready for autonomous run)**
   - `Integration/RC10_DECISION_LOG.json` — append-only schema for autonomous choices
   - `Integration/RC10_BLOCKER_LEDGER.json` — blockers, attempted alternatives, dependent vs independent tasks
   - `Integration/RC10_PROOF_OBLIGATION_QUEUE.json` — prioritized queue seeded from S1–S9 + T056 opens + S0 audit roadmap

6. **Meta plan hygiene**
   - Mark owner-review-gate completed in [`.cursor/plans/rc10_electron_closure_proof.plan.md`](.cursor/plans/rc10_electron_closure_proof.plan.md) once EXECUTE record lands.
   - Do **not** ✅-rename whole epic (S1–S9 incomplete).

## Scheduler seed (concrete default)

Priority order for first autonomous selection after policy write:

1. S1 kinetic energy / T015 A5 (highest feasibility, RC8 reuse)
2. S2 T056 width/self-linking (blocks S3)
3. S6 T058 j_corr/g-criterion (independent of S2)
4. S4 momentum finiteness (independent of S2)
5. S3 helicity generalisation (depends on S2)
6. S5 Euler/twist (after S1)
7. S8 anomaly independence
8. S7 symplectic/spin (often DEFERRED)
9. S9 certification packaging (last)

## Explicit non-claims

- Autonomie lost open wiskunde/fysica niet automatisch op.
- Epic mag eindigen met PARTIAL/BLOCKED/FALSIFIED/PHYSICAL_UNRESOLVED — dat is **geen** Electron Closure proof.
- Geen silent registry ID allocation; geen sorry/admit; geen G7–G9 PASS.

## Na dit plan (aparte uitvoeringsfase)

Agent start S1 Lean onder `RC10_EXECUTE`, volgt autonome tabel, schrijft decision/blocker logs, pauzeert alleen op stop_only_for, vraagt commits expliciet.