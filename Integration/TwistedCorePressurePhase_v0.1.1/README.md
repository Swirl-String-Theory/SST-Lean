# Coupled Twisted-Core & Pressure-Phase Closure v0.1.1

Status: **EXPLORATORY / NOT CERTIFIED**. Additive research follow-up to Ideal Trefoil Twist Closure v0.1.0; proposed B004/B007 cross-family consumer, not a registered Workbench release. No alpha or normalizer promotion.

## Start here (Windows CMD)

```cmd
python -m pip install -r requirements.txt
test.cmd
run_cpu.cmd smoke outputs\cpu_local_smoke
run_cpu.cmd refine outputs\cpu_local_bem --lane bem
run_cpu.cmd refine outputs\cpu_local_field --lane field
run_cpu.cmd refine outputs\cpu_local_b001 --lane b001
```

All output directories are create-only. Supply the actual original Ruban seed with `--ruban "C:\path\RUBAN_T23_B0_0p154_N2048_EQUAL_ARCLENGTH.xyz"`; SHA must match the SST-Lean record. Without it, Ruban is derived from the archived mirror and is a reference only. The original seed is NOT included. For CPU/GPU parity use same profile and lane and same seed:

```cmd
run_cpu.cmd smoke outputs\cpu_parity --lane bem
run_gpu.cmd xpu smoke outputs\xpu_parity --lane bem
python compare_backends.py outputs\cpu_parity outputs\xpu_parity --out outputs\parity_local.json
```

For XPU/CUDA install an appropriate device-enabled PyTorch separately; the native device must support FP64 FFT/eigensolvers. There is no CPU fallback for GPU kernels. B001 is CPU-only. Field sampling, rigid residual fit and kernel assembly are host side; GPU lane tests actual FFT and spectral algebra, not full native DD32. The Framework v1.1.2 and Euler Trajectory Generator v0.4.0 are not integrated in this package; integrate them using the task contract after local inspection. Full 160^3 grids use doubled FFT padding and can require several GiB; start with smoke and BEM-only. Exit 0 means no executed FAIL, not certification. Exit 1 indicates an executed FAIL; exit 2 indicates execution error/blocked. Interrupted runs retain INCOMPLETE.

## Lanes

- `field`: native B007 analytic T(2,3) control and conditional C2 spline extension of B007 closed two-form to the Gilbert ideal, mirrored Gilbert, Ruban, mirrored Ruban, unknot and figure-eight. q=-3..3, fixed dimensionless geometry and bump, no target. Free-space midpoint Biot-Savart FFT with 2N padding, finite-box energy, helicity, six-component rigid residual, div(omega) diagnostic and pressure Poisson source. Source sampling, inverse chart and midpoint errors remain open. No pressure Hessian or Euler time integration is claimed.
- `bem`: historical tube-only Laplace/Yukawa single-layer matrices, Schur-complement quotient in place of forming a projected inverse; explicit eigenvalue floor sweep. Exact permutation test, continuous frame-null obligation, raw mesh-induced spectral differences. This is NOT a v13 production DtN solver. Historical v0.1.0 failure is retained, no physical promotion.
- `b001`: actual vendored sphere/ellipsoid Cartesian quadrature and oscillator cycle-averaging functions; plus a NEW 2D GP longitudinal-phase-gradient proxy with a consistently masked discrete energy and gradient. Its independent k is NOT identified with the Euler twist q. The proxy uses fixed Dirichlet boundaries, phase winding 1, no alpha inputs. Do not equate its Hessian with B001's full physical pressure-phase Hessian. Historical GP script is preserved unmodified. No double-counting or combination of the separate alpha routes.

The full field results at smoke are severely underresolved (`a/dx=0.64` for spline geometries); the signs of changes are not converged. The earlier uniform-flux filament result cannot be compared directly to the new smooth-bump finite-box energy. See VALIDATION.md. The initial incomplete refine and the failed empty-unknot grid attempt are preserved under historical/ (not current evidence).

## Lean

Copy or point Cursor at `lean/CURSOR_TASK.md`; run its formal work in SST-Lean, not this directory. The proposed new families must not collide with T038–T045. Keep G7–G9 and all unsupported claims open. `lean/PROOF_OBLIGATIONS.md` contains mathematical statements and classification. No Lean compilation has been performed here.
