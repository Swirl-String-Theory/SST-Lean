---
name: P1 Concreet Ruban-drukresidu
overview: Toets een vaste Ruban-drager aan de volledige T064-voorwaarden voor relatief Euler-evenwicht.
todos:
  - id: carrier
    content: Leg één admissibele niet-nul genormaliseerde Ruban-toestand vast
    status: completed
  - id: residual
    content: Reduceer het T064-residu tot een stelsel in de bewegingsparameters
    status: completed
  - id: witness
    content: Toets stilstand, translatie en een begrensde rotklasse met gecontroleerde fouten
    status: completed
  - id: closure
    content: Certificeer de reikwijdte van het resultaat en de vervolgvoorwaarden voor T049
    status: completed
isProject: true
---

# Story P1 · Concreet Ruban-drukresidu

[Epic](../epic_rc10_ruban_dynamical_selection/epic.plan.md) · [T064](../../../SST/FiniteCore/RelativeEquilibrium.lean) · [T062](../../../Integration/T062_WHOLE_SPACE_BIOT_SAVART.md) · [T049-adapter](../../../EulerBridge/SSTEulerBridge/RelativeEquilibrium.lean)

## Doel

Toets het echte Biot–Savart-veld van één T061-certificaat. Gebruik in de eerste tranche de in de repository aanwezige genormaliseerde Ruban-geometrie, een positieve toegelaten steunradius en de native fase als eerste kandidaat. Leg de exacte radius- en fasekeuze vast vóór uitvoering. Gebruik dimensieloze eenheden, bijvoorbeeld `R₀ = 1` en `Γ = 1`, met expliciete verantwoording van de normalisatie. Onderscheid geometrieparameter `b` in T036 van de driftvector, hieronder `d`.

## Werk en acceptatie

- [x] Pin geometrie, profiel, fase, circulatie, oriëntatie, parameterconventies, bronhash en Lean-constructornamen. Leg de nulcirculatiecontrole vast. Definieer per getoetst geval de admissibele beweging en maak onderscheid tussen stilstand, uniforme translatie en rotatie met eventuele drift.
- [x] Koppel de componenten van het antisymmetrische deel van de afgeleide van de drukvorm aan T064. Voor vaste `v` is de lichaamsversnelling `Dv(v−d−By)+Bv` affien in `d,B`. Bewijs de overeenkomst met een eindig residustelsel op vooraf vastgelegde observatiepunten, met een scheefsymmetrische generator voor rotaties. Gebruik het stelsel als noodzakelijke toets. Voor een gevonden bewegingsgenerator moet de vereiste starre pose ook aan de T064-hypothesen voldoen.
- [x] Begin met stilstand. Probeer daarna translatie en één begrensde rotklasse. Leg vooraf punten, resoluties, rationalisatie en foutbegroting vast. Gebruik T062 om te differentiëren via de gladde bron en verantwoord de bijdrage van de singuliere omgeving, quadratuur en afronding. Bewaar de ruwe waarden en intervallen. Een interval dat nul uitsluit, telt als rigorueuze obstructie voor precies de vastgelegde toestand en beweging. Een onverenigbaar stelsel voor een hele klasse vereist een gecontroleerd rang- of intervalbewijs voor die klasse.
- [x] Bewijs voor een positieve kandidaat dat de drukvorm overal gesloten is. Koppel daarna de geconstrueerde druk aan Euler en specificeer de nog te bewijzen T049-klassevoorwaarden voor het materiaaltransport. Een klein residu op een rooster blijft een numerieke aanwijzing. Eindig bij een onbesliste toets met de beperkende foutschatting en de exacte eerstvolgende bewijsverplichting.

Een negatief resultaat voor de native fase kan tot een apart afgebakende toets van een andere fase leiden. Pas geometrie, fase en toleranties pas aan bij een nieuwe geregistreerde vergelijking.

## Trace

`PO-S5-EU-01` · **OBSTRUCTED over alle `EulerRigidMotion` in `SE(3)`** voor de native-fase (`χ ≡ 0`), cirkelvormige-kern (`aStar = 28077/800000`), `R₀ = 1`, `b = 77/500`, `Γ = 1` Ruban-drager.
- **Lean-bewijzen:** `lake env lean -DwarningAsError=true Verification/RubanPressureResidual.lean` PASS (exit `0`, nul waarschuwingen, SHA-256 `1FEE0A52DF8375D231E896037BB1013A039DC07C174AA24D6207D1EE82CF70A8`). Alle 17 publieke stellingen (incl. `zAxisRigidMotion`, `pressureForm_antisymm_eq_helmholtz`, `observationPoint_residual_eq_zero`, `radialBoundaryTangency_of_pressure`, `no_rigidMotion_pressure_of_antipodal_strain`, `carrier_velocity_coord_eq_periodDisk_integral`) gebruiken uitsluitend `[propext, Classical.choice, Quot.sound]`. De verzegelde T065 `SST/`-bibliotheek, `lean-toolchain` en `lake-manifest.json` zijn ongewijzigd.
- **Gevalideerde interval-obstructie:** `deno run --allow-run Verification/ruban_p1_interval_witness.mjs` (SHA-256 `F8877D5EDAECA17BB90D96A54858004865BB9649290220CD1E157C42A9FFE56F`) PASS (exit `0`, `118.72 s`), ruwe uitvoer opgeslagen in `Integration/RC10_RUBAN_P1_INTERVAL_WITNESS.json` (SHA-256 `0E378C05B712061A90AB15DD2D35B2055EEB1D0DA7A0E3657929829EBF6F5D0C`). Nulcontrole `[0, 0]`; stationaire witness `(π/3, π/2)` geeft `[+0.802601, +1.310211]`; twee onafhankelijke fijne (`900k` boxes) antipodale paren geven normale rek `[-0.251628, -0.040917]` bij `t = π/6` (genest in grove `120k`-run) en `[-0.244226, -0.030247]` bij `t = π/4` (buitenschilfout `5.78e-4`). Stilstand, alle uniforme translaties, de begrensde `z`-rotatieklasse, alle `z`-rotaties en alle `EulerRigidMotion` in `SE(3)` zijn gecertificeerd `OBSTRUCTED`.
- **Closure & T049:** Reikwijdte van de obstructie en de niet-getriggerde T049-hypothesen (`hClosed`, `hOrigin`, `hRotation`, `SmoothTimeField`) vastgelegd. `python -B Verification/certify.py` en G7–G9 zijn `NOT_RUN`.
[Resultaat en bewijsgrenzen](../../../Integration/RC10_RUBAN_P1_PRESSURE_RESIDUAL.md) · [Lean-fixture](../../../Verification/RubanPressureResidual.lean) · [Interval-witness](../../../Integration/RC10_RUBAN_P1_INTERVAL_WITNESS.json) · [Validatie](../../../VALIDATION.md)