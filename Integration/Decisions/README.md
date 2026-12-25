# Integration decisions

Persistent project-owner / integration authorization records for SST-Lean.

| Record | Decision | Status |
|---|---|---|
| [ROUTE_B_INTEGRATION_KEEP.json](ROUTE_B_INTEGRATION_KEEP.json) | KEEP Route B T038–T040 extras in RC6.5.2 | AUTHORIZED (2026-12-15) |
| [ITG_PLAN_ONLY.json](ITG_PLAN_ONLY.json) | ITG research PLAN_ONLY; post-RC7-freeze EXECUTE only; no blind RESEARCH_PATCH | LOCKED (2026-12-15; historical RC7 freeze) |
| [ITG_POST_RC7_EXECUTE.json](ITG_POST_RC7_EXECUTE.json) | Authorized post-RC7 ITG research T054–T060 (Stories 0–5) | AUTHORIZED (2026-12-15); inclusion decision updated 2026-12-16 |
| [RC8_KEEP_VERIFIED_EXECUTE.json](RC8_KEEP_VERIFIED_EXECUTE.json) | KEEP_VERIFIED ITG overlay + RC8 EXECUTE for Stories 6–11; series package `v0.3.1-RC8` allocated under `Releases/v0.3.1/RC8/` | AUTHORIZED (2026-12-16); series package allocated; CURRENT pointer not advanced |
| [RC9_EXECUTE.json](RC9_EXECUTE.json) | RC9 whole-epic EXECUTE (Stories 00–20 continuum); commit after each story; Story 20 close-out remains open until Stories 00–19 finish | AUTHORIZED (2026-12-16; amended whole-epic 2026-12-17). **Post-close annotation:** RC9 is CONTRACT_BASELINE_ONLY / CONTRACT_COMPLETE; proof execution moves to RC10. |
| [RC10_EXECUTE.json](RC10_EXECUTE.json) | RC10 autonomous proof research S0–S9; no inter-story owner gate; no auto-commits | AUTHORIZED (2026-12-17) |
| [RC10_PLAN.json](RC10_PLAN.json) | RC10 Phase-0 audit + epic scaffold (S0–S9). Lean S1–S9 not authorized until owner review / RC10_EXECUTE. No auto-commits/push/release. | Superseded for Lean execution by RC10_EXECUTE; S0 audit baseline retained |
| [EXTENDED_SST_T082_T097_EXECUTE.json](EXTENDED_SST_T082_T097_EXECUTE.json) | Extended SST formalization epic `SST_T082`–`SST_T097` (Waves 1–4, Stories 00–08) directly in `SST/` + 46 verified Canon v0.8.36 locators; commit after each G0–G6 certified story; no push | AUTHORIZED (2026-12-25) |

Historical discrepancy narrative (resolved): [../RouteB_PublicationBlocker.md](../RouteB_PublicationBlocker.md).  
Provenance findings: [../RouteB_IntegrationProvenance.md](../RouteB_IntegrationProvenance.md).  
ITG complementary ledger: [../RC7_ITG_ComplementaryLedger.json](../RC7_ITG_ComplementaryLedger.json) · [../ITG_ResearchLedger.md](../ITG_ResearchLedger.md).
