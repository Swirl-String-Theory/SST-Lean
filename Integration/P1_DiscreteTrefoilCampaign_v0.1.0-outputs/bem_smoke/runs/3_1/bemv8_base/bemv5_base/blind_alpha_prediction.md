# Blind Route-B BEMv5 alpha-prediction audit

## Status

This report is alpha-blind: it does not contain or compare against CODATA alpha.

BEMv5 separates the candidate action into

\[
S_{\rm total}=S_{\rm soft}+S_{\rm RT}^{\rm ren}.
\]

The provisional Route-B working map is

\[
\alpha_{\rm inv,pred}^{\rm blind}=\frac12 S_{\rm total}.
\]

This map is not yet a theorem.

## Provenance

- input path: `C:\workspace\projects\SST-Lean\Integration\P1_DiscreteTrefoilCampaign_v0.1.0-outputs\bem_smoke\runs\3_1\bemv8_base\bemv5_base\idealxml_sampled_ideal_used.txt`
- input sha256: `9738e97189e9d255c8ce65aec75621850b978d9d4466828eeba8e9c99d7ab97f`
- source: `XML/Fourier ideal.txt=C:\workspace\projects\SST-Lean\Integration\P1_DiscreteTrefoilCampaign_v0.1.0-outputs\bem_smoke\ideal.txt`
- target: `3_1`
- reference/vacuum subtraction: `0_1`
- backend: `BEM_V5_SOFT_INDEX_HEAT_KERNEL`
- scipy generalized eigensolver: `True`

## Soft-sector term

- `soft_index_count`: `4`
- `soft_volume_mode`: `unit_ball`
- `soft_volume_value`: `4.1887902047863905`
- `soft_action`: `16.755160819145562`
- `soft_alpha_inv_half`: `8.377580409572781`
- `status`: `EXPLICIT_SEPARATED_SOFT_TERM_NOT_ALPHA_FIT`

## Selected heat-kernel counterterm fit

- `counterterm_model`: `hk+inv_sqrt+inv`
- `status`: `PASS_FIT`
- `n_points`: `15`
- `M_min`: `5`
- `M_max`: `19`
- `rms`: `0.0008008164169703456`
- `S_ren`: `-130.71260556474908`
- `S_ren_se`: `50.322739829605794`
- `alpha_inv_half_RT_only`: `-65.35630278237454`
- `soft_action`: `16.755160819145562`
- `S_total_soft_plus_RT`: `-113.95744474560352`
- `alpha_inv_pred_blind_with_soft`: `-56.97872237280176`
- `a_M`: `0.9059130138391609`
- `a_M_se`: `0.36192631158967686`
- `a_sqrtM`: `-23.81588574739783`
- `a_sqrtM_se`: `9.268578876232034`
- `a_logM`: `57.01067762320424`
- `a_logM_se`: `21.97453629270128`
- `b_inv_sqrt`: `236.32338183261461`
- `b_inv_sqrt_se`: `91.43958354171276`
- `b_inv`: `-89.7421305336514`
- `b_inv_se`: `35.21151528846042`

## Legacy inverse-tail fit retained for comparison

- `model`: `sqrt+inv+threehalf`
- `status`: `PASS_FIT`
- `n_points`: `15`
- `M_min`: `5`
- `M_max`: `19`
- `rms`: `0.0014886042159144358`
- `S_inf`: `-0.6081925008903912`
- `S_inf_se`: `0.06921626147981048`
- `alpha_inv_pred_blind`: `-0.3040962504451956`

## Raw spectra saved

- `0_1`: `raw_spectrum_0_1.npy`, modes=19, Id=0:1:1, L=6.283185
- `3_1`: `raw_spectrum_3_1.npy`, modes=19, Id=3:1:1, L=16.371637

## Interpretation

A small RMS counterterm fit is not an alpha derivation. Route B still requires stability under mesh refinement, tube-radius extrapolation, outer-boundary extrapolation, and a theorem-level map from the R--T spectral action to fine structure.