# C4FreeVarianceCut

Lean 4.37.1 formalization and paper (`paper/main.pdf`) for **The C4-Free Variance-Cut Law on q^2 Vertices**.

- `C4FreeVarianceCut/Basic.lean`: `IsC4Free`, `missingPairGraph`, `missingPairGraph_isRegular`
- `C4FreeVarianceCut/VarianceCut.lean`: `variance_cut_int`, `modular_cut_lower_bound`, `component_quantization`
- `C4FreeVarianceCut/DefectSizeOne.lean`: `no_size_q_component` (even `q >= 4`)
- `C4FreeVarianceCut/Independence.lean`: `indep_bound`, `alpha_le_5_of_q4`, `alpha_le_17_of_q8`, `neighborFinset_indep_in_H`
- `C4FreeVarianceCut/Witness16.lean`: `G16` 4-regular C4-free witness (`alpha = 5`)
- `C4FreeVarianceCut/Order64.lean`: `not_bipartite_of_q_sq`, `cut_balance_32_32`, `bipartite_defect_c_ge_2`

Build & verify: `lake build && lake env lean Verify.lean`
