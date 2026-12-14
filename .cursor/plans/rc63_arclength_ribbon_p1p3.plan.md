---
name: RC6.3 Final Acceptance Remediation P1-P3 (Arclength Ribbon)
overview: Add equal-arclength twisted Ribbon + twist + self-linking endpoints in the RC6-ruban campaign worktree, reusing existing angular machinery, without reopening meridional linking or full angular SL. Extend RubanFraming.lean, RubanFrameOrthonormal.lean, RubanTwistedRibbon.lean, RubanSelfLinkingIncrement.lean only.
todos:
  - id: p1-arclength-normal
    content: Add rubanTwistedNormal_arclength / rubanTwistedPushOff_arclength (RubanFraming.lean); orthonormal lemmas (RubanFrameOrthonormal.lean)
    status: pending
  - id: p1-arclength-ribbon
    content: Add periodicity/ContDiff lemmas + rubanTwistedRibbonArclength + geometry theorem (RubanTwistedRibbon.lean)
    status: pending
  - id: p2-arclength-twist
    content: Prove rubanTwistedRibbonArclength_twist_eq_native_add_winding via moving-frame connection + FTC integral of deriv(phaseHat)
    status: pending
  - id: p3-arclength-sl
    content: Prove rubanTwistedRibbonArclength_selfLinking_eq_winding_sub_six via rubanLk_path_homotopy + ribbon_pushOff_linking_eq_rubanLk
    status: pending
  - id: status-strings
    content: Update rubanRC63StoryStatus and twist/SL obligation strings to record arclength closure alongside angular history
    status: pending
  - id: verify-build
    content: lake build SST.FiniteCore.RubanSelfLinkingIncrement (and RubanTwistedRibbon) green, zero sorries on new endpoints
    status: pending
isProject: false
---

# RC6.3 Final Acceptance Remediation P1-P3 — Equal-Arclength Ribbon

Worktree: `c:\workspace\projects\SST-Lean-RC6-ruban-campaign` ONLY. No commit/push. No A008/Coupled
Twist Closure edits. No upstream Euler. No new theorem families — extend existing Ruban modules.
Scientific status: EXPLORATORY_NOT_CERTIFIED.

## Scope

- P1: `rubanTwistedNormal_arclength`, `rubanTwistedPushOff_arclength`, orthonormality, and a
  `rubanTwistedRibbonArclength` Ribbon instance with geometry theorem mirroring the angular one.
- P2: `rubanTwistedRibbonArclength_twist_eq_native_add_winding` — pointwise moving-frame identity
  with arclength phase rate, FTC integral over the label circle, `Tw_arc(m) = Tw_native + m`, and
  equality with the angular twist value.
- P3: `rubanTwistedRibbonArclength_selfLinking_eq_winding_sub_six` via the existing T013 homotopy
  (`rubanLk_path_homotopy`) connecting the arclength winding path to the angular one (same
  endpoints `(0,0)`, `(2π, 2π m)`), then `ribbon_pushOff_linking_eq_rubanLk` for the arclength
  normal field.
- Update `rubanRC63StoryStatus` + twist/SL obligation strings to reflect arclength closure without
  deleting angular history.

## Files touched

- `SST/FiniteCore/RubanFraming.lean`
- `SST/FiniteCore/RubanFrameOrthonormal.lean`
- `SST/FiniteCore/RubanTwistedRibbon.lean`
- `SST/FiniteCore/RubanSelfLinkingIncrement.lean`

No new files; no `SST.lean` changes expected (all four modules already imported).

## Verification

`lake build SST.FiniteCore.RubanSelfLinkingIncrement` (pulls in RubanTwistedRibbon,
RubanFrameOrthonormal, RubanFraming transitively). Zero sorries on new endpoints.
