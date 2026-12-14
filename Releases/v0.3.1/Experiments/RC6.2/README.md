# RC6.2 certification attempts

- windows-preflight retains the runner's execution metadata, failed certificate and full log. The Lake build passed and the Lean kernel process exited 1 when reading a Mathlib artifact. This run used earlier packaging snapshot SHA-256 95f2de7d4fd48eae35a9eb093429df2b2ad7cb5fffab3f8df2b31cf3d1e652e2.
- windows-sealed-first retains the actual certification log for interim SOURCE SHA-256 5b1828a2b06c5a4041b336a6d1f6dd01109f1795815ef50220f2942ff78cb668. It hit Python MemoryError while reading the registry. The exporter exited 1 with WinError 1455 before it could write execution metadata. Detailed resource measurements are unavailable.
