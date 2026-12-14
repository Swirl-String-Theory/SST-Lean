# RC6.3.1 rejected preflight candidate

The first candidate SOURCE SHA-256 was 0b7a35bb8f696165f712ca1d95f342b2fde664aeea95a29c586eefc48fed8d02.

- Linux built SST and replayed all 70 modules. Reverse register coverage rejected two generated congruence declarations missing from T036. The unmodified failing certificate, exit record and raw logs are retained here.
- The Windows runner for that superseded SOURCE was canceled during the Lake build after Linux identified the registry defect. Its available log is retained. It has no completed certification.

The final candidate registers both declarations. The accepted certification reports refer to the final SOURCE SHA-256 and remain separate from this preflight.
