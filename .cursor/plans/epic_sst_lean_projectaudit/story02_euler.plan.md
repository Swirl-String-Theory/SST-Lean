---
name: Story 02 Constructief Ruban Euler-evenwicht
overview: Reuse the constructive Euler epic, calibrate the ring benchmark and evaluate an exact relative-pressure criterion or bounded obstruction.
todos:
  - id: calibration
    content: Reuse the existing three-grid ring benchmark with frozen residual and convergence criteria.
    status: pending
  - id: candidate
    content: Evaluate one nonzero Ruban candidate class with the T064 pressure criterion.
    status: pending
  - id: material-and-stability
    content: Define the material-flow and stability handoff for a pressure-admissible reference state.
    status: pending
isProject: true
---

# Story 02 · Constructief Ruban Euler-evenwicht

[Epic](epic.plan.md) · [Bestaand constructief Euler-epic](../epic_constructive_euler_equilibrium/epic.plan.md)

- [ ] Begin bij de bestaande [Story 01 met ringbenchmark](../epic_constructive_euler_equilibrium/✅story01_witness_and_ring_benchmark.plan.md). Gebruik niet-nul-getuigen als positieve controles en de cirkelkern-ring met obstructie als negatieve controle. Leg residunormen, resolutieladder, drempels en interpretatie vooraf vast. Laat de ringpoort slagen vóór een kostbare zoektocht naar geknoopte kandidaten.
- [ ] Hergebruik de vrije-rand- en isovorticale stappen uit het bestaande epic voor een begrensde klasse met Ruban `T(2,3)` als eerste casus. Noteer profiel, winding, circulatie, drift en rotatie. Beoordeel de geslotenheid van de drukvorm tegen de daadwerkelijke Biot–Savart-snelheid met [T064](../../../Integration/T064_RELATIVE_EQUILIBRIUM.md). Hergebruik de eerdere P1/P2-obstructies als controles met hun oorspronkelijke toepassingsgebied. Bewaar ook het resolutieverloop, de gebruikte normen en onzekerheden.
- [ ] Leg de overdracht naar de bestaande tijdsevolutie- en stabiliteitsstory vast. Bij een analytisch of kernelgecontroleerd gesloten drukcriterium volgt verificatie van de geschikte Euler-klasse, T049-tijdveldcompatibiliteit en T063-materiële lussen. Gebruik daarna [T065](../../../Integration/T065_VORTEX_STABILITY.md) voor de toepasselijke eindige-tijdsschatting. Orbitale stabiliteit vraagt uniforme controle modulo rigide bewegingen en afzonderlijke controle van de materiaalgeometrie.

**Acceptatie.** De uitkomst benoemt de kandidaatklasse en het bewijsniveau. Mogelijke uitkomsten zijn bewezen drukcompatibiliteit, een gevalideerde obstructie voor de beschreven klasse, een numerieke kandidaat, of onvoldoende resolutie voor een beslissing. De bestaande vier numerieke statussen van het constructieve epic blijven daarbij leidend voor de numerieke runs.
