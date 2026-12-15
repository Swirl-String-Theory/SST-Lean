# Route B publication blocker — RESOLVED by KEEP

## Current status (2026-12-15)

Status: **RESOLVED**  
Authorization: **KEEP** — [Decisions/ROUTE_B_INTEGRATION_KEEP.json](Decisions/ROUTE_B_INTEGRATION_KEEP.json)  
Decision source: explicit project-owner instruction  
Provenance: [RouteB_IntegrationProvenance.md](RouteB_IntegrationProvenance.md)

The three Route B endpoints inherited into `v0.3.1-RC6.5.2` are authorized
components of the unified SST-Lean mathematical library. Their mathematical
content is preserved unchanged. Route B expansion during RC7 remains
**not** authorized.

`RELEASE_QUALIFIED` remains `false`. Scientific status remains
`EXPLORATORY_NOT_CERTIFIED`. Physical closure remains `UNRESOLVED`.

## Affected declarations (authorized KEEP)

| Declaration | First frozen SOURCE presence | Classification | KEEP |
|---|---|---|---|
| `SST.FiniteCore.RouteB.sphericalLaplaceConstantTrace_eq` | RC6.4 | substantive_proof | **AUTHORIZED** |
| `SST.FiniteCore.RouteB.relativeRT_charpoly_congr` | RC6.4 | identity | **AUTHORIZED** |
| `SST.FiniteCore.RouteB.pair_subtraction_summable_iff_leading_coeff_eq` | RC6.5.1 | substantive_proof | **AUTHORIZED** |

## Historical record (compatibility — do not delete)

Prior to the 2026-12-15 KEEP decision, RC7-P0 recorded this item as an
**UNRESOLVED publication blocker** (no fabricated KEEP/STRIP). That unresolved
state correctly described the campaign through independent review of RC6.5.2.
Historical VALIDATION / campaign-summary language describing the discrepancy
is preserved as provenance narrative; active ledgers now point at the KEEP
decision above.

### Historical unresolved policy (superseded)

Until KEEP/STRIP was authorized, SST-Lean was not to claim full publication
clearance for a baseline inheriting these extras, and RC7 was not to expand
Route B or silently delete the results.
