---
name: Euler-impulsen en symplectische reductie
overview: Onderbouw behoud en reductie uit de bewezen P5-impulsidentiteiten binnen een expliciete Eulerklasse.
todos:
  - id: impulse-conservation
    content: Bewijs behoud van de hydrodynamische impulsen met expliciete randtermen
    status: completed
  - id: kks-reduction
    content: Bepaal de toegelaten quotiëntruimte en bewijs de geclaimde eigenschappen van de KKS-vorm
    status: completed
  - id: physical-action-readiness
    content: Sluit de voorwaarden voor een genormaliseerde actie en een controleerbare inertietest
    status: completed
isProject: true
---

# Story 04 · Euler-impulsen en symplectische reductie

[Epic](✅epic.plan.md) · [P5-impulsidentiteiten](../✅story05_impulse_action_spin.plan.md) · [RC10 S4](../✅epic_rc10_electron_closure_proof/✅story04_momentum_inertial_mass.plan.md) · [RC10 S7](../✅epic_rc10_electron_closure_proof/✅story07_symplectic_action_spin.plan.md)

- [x] Leg de gehele-ruimte Eulerklasse, tijdsdifferentiatie, verval en compensatie vast. Bewijs behoud van (P_{
m hd}) en (J_{
m hd}) onder die hypotheses. Controleer de benodigde sterkere vervalvoorwaarden vóór gebruik van absolute snelheidsmomenten.
- [x] Werk de volledige kernel van de tangentactie uit. Bewijs welke KKS-uitspraken naar het quotiënt afdalen en onder welke aannames geslotenheid en niet-degeneratie volgen.
- [x] Gebruik de oplossingsklasse uit Story 02 voor een eventuele dynamische toepassing. Leg oorsprong, actuatie, symmetrie en onafhankelijke normalisatie vast vóór een actie- of inertievergelijking.

Acceptatie voor de eerste tranche vraagt een Lean-impulsbehoudswet of een bewezen reductiestap. Een genormaliseerde actie en inertietoets kunnen wachten op de passende oplossing. [P5-rapport](../../../../Integration/RC10_P5_P6_IMPULSE_EM_AUDIT.md#5-story-p5--isovortical-impulse-and-the-story-p4-derivative)

## Trace

- **Lean-module:** [Verification/EulerImpulseReduction.lean](../../../../Verification/EulerImpulseReduction.lean) (2,336 regels; LF/raw SHA-256 `7b8d312f04f708a83588d06ca56e645f59edea80659b87d70d07e2ae6d27d11a`): `lean -DwarningAsError=true` `PASS`, `leanchecker Verification.EulerImpulseReduction --verbose` `PASS`, 42/42 publieke declaraties uitsluitend `[propext, Classical.choice, Quot.sound]` of `∅`.
- **Bewijsrapport:** [Integration/STORY04_EULER_IMPULSE_REDUCTION.md](../../../../Integration/STORY04_EULER_IMPULSE_REDUCTION.md)
- **Certificatie (`G0–G6`):** `PASS` ([CERTIFICATE.json](../../../../.lake/certification/story04-euler-impulse-reduction/CERTIFICATE.json), 64 ID's, 1,900 declaraties, 121 kernelmodules, 170/170 tests; `Releases/` ongewijzigd; `G7–G9`/Linux/EulerBridge `NOT_RUN`).
- **Open grenzen:** bestaan van een concrete niet-nul relatieve evenwichtstoestand (`OPEN`), onafhankelijke `ρ`/`m_e` (`UNRESOLVED`) en kwantumspin-½ (`Story 05`).
