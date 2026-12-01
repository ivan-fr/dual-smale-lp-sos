/-
  DualSmaleLp/Degree6UnweightedL2Global.lean

  Unconditional Pure Algebraic Sum-of-Squares Proof of the Full UNWEIGHTED `L^2`
  Dual Smale Conjecture in Degree 6 (`Φ_{6,2}(P) ≥ 1` for EVERY complex sextic `P : ℂ[X]`),
  with strict uniqueness of the extremal sextic `P_6(z) = (1 - (1 - c*z)^6) / (6*c)`.

  Split across parallel sector modules (`Core`, `Sector51`, `Sector42`, `Sector33`) for
  multi-core verification inside Lean 4's kernel (pure kernel reduction, strictly
  `[propext, Classical.choice, Quot.sound]`).
-/

import DualSmaleLp.Degree6UnweightedL2.Core
import DualSmaleLp.Degree6UnweightedL2.Sector51
import DualSmaleLp.Degree6UnweightedL2.Sector42
import DualSmaleLp.Degree6UnweightedL2.Sector33

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleLp.Deg6UnwL2

set_option maxRecDepth 16384
set_option maxHeartbeats 800000
lemma certD_pos : 0 < certD := by decide +kernel
lemma certMlcm_pos : 0 < certMlcm := by decide +kernel

lemma master_vec_eq :
    checkMasterVecEq certD certMlcm lhsVec q0Vec_51 q0Vec_42 q0Vec_33 delVec_51_41 delVec_51_32 delVec_42_41 delVec_42_32 delVec_42_311 delVec_33_41 delVec_33_32 delVec_33_311 (List.replicate 333 0) = true := by decide +kernel

lemma rhs_total_re_nonneg (ζ : Fin 5 → ℂ) :
    0 ≤ ((certMlcm : ℂ) * (evalOrbVec orbReps9 q0Vec_51 ζ + evalOrbVec orbReps9 q0Vec_42 ζ + evalOrbVec orbReps9 q0Vec_33 ζ) +
      (24 : ℂ) * (evalOrbVec orbReps9 delVec_51_41 ζ + evalOrbVec orbReps9 delVec_51_32 ζ + evalOrbVec orbReps9 delVec_42_41 ζ + evalOrbVec orbReps9 delVec_42_32 ζ + evalOrbVec orbReps9 delVec_42_311 ζ + evalOrbVec orbReps9 delVec_33_41 ζ + evalOrbVec orbReps9 delVec_33_32 ζ + evalOrbVec orbReps9 delVec_33_311 ζ + evalOrbVec orbReps9 (List.replicate 333 0) ζ)).re := by
  have hpsd_51_5 := blockFormFull_re_nonneg 17 100000 certMlcm Q0_51_5 L_51_5 del_51_5 rm_51_5 v_51_5 dd_51_5_ok del_51_5_ok ζ
  have hddm_51_5 := checkBlockDD_Q0_meta dd_51_5_ok
  have hdelm_51_5 := checkBlockDeltas_meta del_51_5_ok
  have hsp_51_5 := blockFormFull_split 17 certMlcm hdelm_51_5.1 Q0_51_5 del_51_5 v_51_5 hdelm_51_5.2 ζ
  have hbas_51_5 := checkBasisRowsKron5_sound secOracle_51 secReps_51 M_orbs_51 youngOp_5 youngOp_5_isS5 tau_51_5 v_51_5 gen_51_5 y_51_5 rfl basis_51_5_ok
  have hdv_51_5 : blockDeltaInt del_51_5 v_51_5 ζ = 0 := rfl
  have hpsd_51_41 := blockFormFull_re_nonneg 41 1000 certMlcm Q0_51_41 L_51_41 del_51_41 rm_51_41 v_51_41 dd_51_41_ok del_51_41_ok ζ
  have hddm_51_41 := checkBlockDD_Q0_meta dd_51_41_ok
  have hdelm_51_41 := checkBlockDeltas_meta del_51_41_ok
  have hsp_51_41 := blockFormFull_split 41 certMlcm hdelm_51_41.1 Q0_51_41 del_51_41 v_51_41 hdelm_51_41.2 ζ
  have hbas_51_41 := checkBasisRowsKron_sound secOracle_51 secReps_51 M_orbs_51 youngOp_41 tau_51_41 v_51_41 gen_51_41 y_51_41 rfl basis_51_41_ok
  have hdv_51_41 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_51_41 del_51_41 delVec_51_41 delVec_51_41_ok ζ
  have hpsd_51_32 := blockFormFull_re_nonneg 32 1000 certMlcm Q0_51_32 L_51_32 del_51_32 rm_51_32 v_51_32 dd_51_32_ok del_51_32_ok ζ
  have hddm_51_32 := checkBlockDD_Q0_meta dd_51_32_ok
  have hdelm_51_32 := checkBlockDeltas_meta del_51_32_ok
  have hsp_51_32 := blockFormFull_split 32 certMlcm hdelm_51_32.1 Q0_51_32 del_51_32 v_51_32 hdelm_51_32.2 ζ
  have hbas_51_32 := checkBasisRowsKron_sound secOracle_51 secReps_51 M_orbs_51 youngOp_32 tau_51_32 v_51_32 gen_51_32 y_51_32 rfl basis_51_32_ok
  have hdv_51_32 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_51_32 del_51_32 delVec_51_32 delVec_51_32_ok ζ
  have hpsd_51_311 := blockFormFull_re_nonneg 30 1000 certMlcm Q0_51_311 L_51_311 del_51_311 rm_51_311 v_51_311 dd_51_311_ok del_51_311_ok ζ
  have hddm_51_311 := checkBlockDD_Q0_meta dd_51_311_ok
  have hdelm_51_311 := checkBlockDeltas_meta del_51_311_ok
  have hsp_51_311 := blockFormFull_split 30 certMlcm hdelm_51_311.1 Q0_51_311 del_51_311 v_51_311 hdelm_51_311.2 ζ
  have hbas_51_311 := checkBasisRowsKron_sound secOracle_51 secReps_51 M_orbs_51 youngOp_311 tau_51_311 v_51_311 gen_51_311 y_51_311 rfl basis_51_311_ok
  have hdv_51_311 : blockDeltaInt del_51_311 v_51_311 ζ = 0 := rfl
  have hpsd_42_5 := blockFormFull_re_nonneg 27 100000 certMlcm Q0_42_5 L_42_5 del_42_5 rm_42_5 v_42_5 dd_42_5_ok del_42_5_ok ζ
  have hddm_42_5 := checkBlockDD_Q0_meta dd_42_5_ok
  have hdelm_42_5 := checkBlockDeltas_meta del_42_5_ok
  have hsp_42_5 := blockFormFull_split 27 certMlcm hdelm_42_5.1 Q0_42_5 del_42_5 v_42_5 hdelm_42_5.2 ζ
  have hbas_42_5 := checkBasisRowsKron5_sound secOracle_42 secReps_42 M_orbs_42 youngOp_5 youngOp_5_isS5 tau_42_5 v_42_5 gen_42_5 y_42_5 rfl basis_42_5_ok
  have hdv_42_5 : blockDeltaInt del_42_5 v_42_5 ζ = 0 := rfl
  have hpsd_42_41 := blockFormFull_re_nonneg 64 10000 certMlcm Q0_42_41 L_42_41 del_42_41 rm_42_41 v_42_41 dd_42_41_ok del_42_41_ok ζ
  have hddm_42_41 := checkBlockDD_Q0_meta dd_42_41_ok
  have hdelm_42_41 := checkBlockDeltas_meta del_42_41_ok
  have hsp_42_41 := blockFormFull_split 64 certMlcm hdelm_42_41.1 Q0_42_41 del_42_41 v_42_41 hdelm_42_41.2 ζ
  have hbas_42_41 := checkBasisRowsKron_sound secOracle_42 secReps_42 M_orbs_42 youngOp_41 tau_42_41 v_42_41 gen_42_41 y_42_41 rfl basis_42_41_ok
  have hdv_42_41 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_42_41 del_42_41 delVec_42_41 delVec_42_41_ok ζ
  have hpsd_42_32 := blockFormFull_re_nonneg 55 1000 certMlcm Q0_42_32 L_42_32 del_42_32 rm_42_32 v_42_32 dd_42_32_ok del_42_32_ok ζ
  have hddm_42_32 := checkBlockDD_Q0_meta dd_42_32_ok
  have hdelm_42_32 := checkBlockDeltas_meta del_42_32_ok
  have hsp_42_32 := blockFormFull_split 55 certMlcm hdelm_42_32.1 Q0_42_32 del_42_32 v_42_32 hdelm_42_32.2 ζ
  have hbas_42_32 := checkBasisRowsKron_sound secOracle_42 secReps_42 M_orbs_42 youngOp_32 tau_42_32 v_42_32 gen_42_32 y_42_32 rfl basis_42_32_ok
  have hdv_42_32 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_42_32 del_42_32 delVec_42_32 delVec_42_32_ok ζ
  have hpsd_42_311 := blockFormFull_re_nonneg 48 1000 certMlcm Q0_42_311 L_42_311 del_42_311 rm_42_311 v_42_311 dd_42_311_ok del_42_311_ok ζ
  have hddm_42_311 := checkBlockDD_Q0_meta dd_42_311_ok
  have hdelm_42_311 := checkBlockDeltas_meta del_42_311_ok
  have hsp_42_311 := blockFormFull_split 48 certMlcm hdelm_42_311.1 Q0_42_311 del_42_311 v_42_311 hdelm_42_311.2 ζ
  have hbas_42_311 := checkBasisRowsKron_sound secOracle_42 secReps_42 M_orbs_42 youngOp_311 tau_42_311 v_42_311 gen_42_311 y_42_311 rfl basis_42_311_ok
  have hdv_42_311 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_42_311 del_42_311 delVec_42_311 delVec_42_311_ok ζ
  have hpsd_33_5 := blockFormFull_re_nonneg 29 100000 certMlcm Q0_33_5 L_33_5 del_33_5 rm_33_5 v_33_5 dd_33_5_ok del_33_5_ok ζ
  have hddm_33_5 := checkBlockDD_Q0_meta dd_33_5_ok
  have hdelm_33_5 := checkBlockDeltas_meta del_33_5_ok
  have hsp_33_5 := blockFormFull_split 29 certMlcm hdelm_33_5.1 Q0_33_5 del_33_5 v_33_5 hdelm_33_5.2 ζ
  have hbas_33_5 := checkBasisRowsKron5_sound secOracle_33 secReps_33 M_orbs_33 youngOp_5 youngOp_5_isS5 tau_33_5 v_33_5 gen_33_5 y_33_5 rfl basis_33_5_ok
  have hdv_33_5 : blockDeltaInt del_33_5 v_33_5 ζ = 0 := rfl
  have hpsd_33_41 := blockFormFull_re_nonneg 73 1000 certMlcm Q0_33_41 L_33_41 del_33_41 rm_33_41 v_33_41 dd_33_41_ok del_33_41_ok ζ
  have hddm_33_41 := checkBlockDD_Q0_meta dd_33_41_ok
  have hdelm_33_41 := checkBlockDeltas_meta del_33_41_ok
  have hsp_33_41 := blockFormFull_split 73 certMlcm hdelm_33_41.1 Q0_33_41 del_33_41 v_33_41 hdelm_33_41.2 ζ
  have hbas_33_41 := checkBasisRowsKron_sound secOracle_33 secReps_33 M_orbs_33 youngOp_41 tau_33_41 v_33_41 gen_33_41 y_33_41 rfl basis_33_41_ok
  have hdv_33_41 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_33_41 del_33_41 delVec_33_41 delVec_33_41_ok ζ
  have hpsd_33_32 := blockFormFull_re_nonneg 62 1000 certMlcm Q0_33_32 L_33_32 del_33_32 rm_33_32 v_33_32 dd_33_32_ok del_33_32_ok ζ
  have hddm_33_32 := checkBlockDD_Q0_meta dd_33_32_ok
  have hdelm_33_32 := checkBlockDeltas_meta del_33_32_ok
  have hsp_33_32 := blockFormFull_split 62 certMlcm hdelm_33_32.1 Q0_33_32 del_33_32 v_33_32 hdelm_33_32.2 ζ
  have hbas_33_32 := checkBasisRowsKron_sound secOracle_33 secReps_33 M_orbs_33 youngOp_32 tau_33_32 v_33_32 gen_33_32 y_33_32 rfl basis_33_32_ok
  have hdv_33_32 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_33_32 del_33_32 delVec_33_32 delVec_33_32_ok ζ
  have hpsd_33_311 := blockFormFull_re_nonneg 59 1000 certMlcm Q0_33_311 L_33_311 del_33_311 rm_33_311 v_33_311 dd_33_311_ok del_33_311_ok ζ
  have hddm_33_311 := checkBlockDD_Q0_meta dd_33_311_ok
  have hdelm_33_311 := checkBlockDeltas_meta del_33_311_ok
  have hsp_33_311 := blockFormFull_split 59 certMlcm hdelm_33_311.1 Q0_33_311 del_33_311 v_33_311 hdelm_33_311.2 ζ
  have hbas_33_311 := checkBasisRowsKron_sound secOracle_33 secReps_33 M_orbs_33 youngOp_311 tau_33_311 v_33_311 gen_33_311 y_33_311 rfl basis_33_311_ok
  have hdv_33_311 := eval_checkBlockDeltasKron orbOracle9 orbReps9 v_33_311 del_33_311 delVec_33_311 delVec_33_311_ok ζ
  have hq0_51 := eval_checkSectorQ0Kron (d0 := 17) (d1 := 41) (d2 := 32) (d3 := 30) (secLen := 630)
    orbOracle9 orbReps9 secOracle_51 secReps_51 M_orbs_51
    youngOp_5 youngOp_41 youngOp_32 youngOp_311
    youngOp_5_valid youngOp_41_valid youngOp_32_valid youngOp_311_valid
    tau_51_5 tau_51_41 tau_51_32 tau_51_311
    Q0_51_5 Q0_51_41 Q0_51_32 Q0_51_311
    v_51_5 v_51_41 v_51_32 v_51_311
    gen_51_5 gen_51_41 gen_51_32 gen_51_311
    y_51_5 y_51_41 y_51_32 y_51_311 q0Vec_51
    hddm_51_5.1 hddm_51_5.2 hbas_51_5.1 hbas_51_5.2.1 hbas_51_5.2.2.1 hbas_51_5.2.2.2.1 hbas_51_5.2.2.2.2
    hddm_51_41.1 hddm_51_41.2 hbas_51_41.1 hbas_51_41.2.1 hbas_51_41.2.2.1 hbas_51_41.2.2.2.1 hbas_51_41.2.2.2.2
    hddm_51_32.1 hddm_51_32.2 hbas_51_32.1 hbas_51_32.2.1 hbas_51_32.2.2.1 hbas_51_32.2.2.2.1 hbas_51_32.2.2.2.2
    hddm_51_311.1 hddm_51_311.2 hbas_51_311.1 hbas_51_311.2.1 hbas_51_311.2.2.1 hbas_51_311.2.2.2.1 hbas_51_311.2.2.2.2
    q0Vec_51_ok ζ
  have hq0_42 := eval_checkSectorQ0Kron (d0 := 27) (d1 := 64) (d2 := 55) (d3 := 48) (secLen := 1050)
    orbOracle9 orbReps9 secOracle_42 secReps_42 M_orbs_42
    youngOp_5 youngOp_41 youngOp_32 youngOp_311
    youngOp_5_valid youngOp_41_valid youngOp_32_valid youngOp_311_valid
    tau_42_5 tau_42_41 tau_42_32 tau_42_311
    Q0_42_5 Q0_42_41 Q0_42_32 Q0_42_311
    v_42_5 v_42_41 v_42_32 v_42_311
    gen_42_5 gen_42_41 gen_42_32 gen_42_311
    y_42_5 y_42_41 y_42_32 y_42_311 q0Vec_42
    hddm_42_5.1 hddm_42_5.2 hbas_42_5.1 hbas_42_5.2.1 hbas_42_5.2.2.1 hbas_42_5.2.2.2.1 hbas_42_5.2.2.2.2
    hddm_42_41.1 hddm_42_41.2 hbas_42_41.1 hbas_42_41.2.1 hbas_42_41.2.2.1 hbas_42_41.2.2.2.1 hbas_42_41.2.2.2.2
    hddm_42_32.1 hddm_42_32.2 hbas_42_32.1 hbas_42_32.2.1 hbas_42_32.2.2.1 hbas_42_32.2.2.2.1 hbas_42_32.2.2.2.2
    hddm_42_311.1 hddm_42_311.2 hbas_42_311.1 hbas_42_311.2.1 hbas_42_311.2.2.1 hbas_42_311.2.2.2.1 hbas_42_311.2.2.2.2
    q0Vec_42_ok ζ
  have hq0_33 := eval_checkSectorQ0Kron (d0 := 29) (d1 := 73) (d2 := 62) (d3 := 59) (secLen := 1225)
    orbOracle9 orbReps9 secOracle_33 secReps_33 M_orbs_33
    youngOp_5 youngOp_41 youngOp_32 youngOp_311
    youngOp_5_valid youngOp_41_valid youngOp_32_valid youngOp_311_valid
    tau_33_5 tau_33_41 tau_33_32 tau_33_311
    Q0_33_5 Q0_33_41 Q0_33_32 Q0_33_311
    v_33_5 v_33_41 v_33_32 v_33_311
    gen_33_5 gen_33_41 gen_33_32 gen_33_311
    y_33_5 y_33_41 y_33_32 y_33_311 q0Vec_33
    hddm_33_5.1 hddm_33_5.2 hbas_33_5.1 hbas_33_5.2.1 hbas_33_5.2.2.1 hbas_33_5.2.2.2.1 hbas_33_5.2.2.2.2
    hddm_33_41.1 hddm_33_41.2 hbas_33_41.1 hbas_33_41.2.1 hbas_33_41.2.2.1 hbas_33_41.2.2.2.1 hbas_33_41.2.2.2.2
    hddm_33_32.1 hddm_33_32.2 hbas_33_32.1 hbas_33_32.2.1 hbas_33_32.2.2.1 hbas_33_32.2.2.2.1 hbas_33_32.2.2.2.2
    hddm_33_311.1 hddm_33_311.2 hbas_33_311.1 hbas_33_311.2.1 hbas_33_311.2.2.1 hbas_33_311.2.2.2.1 hbas_33_311.2.2.2.2
    q0Vec_33_ok ζ
  exact combine_12_blocks_nonneg certMlcm certMlcm_pos
    hq0_51 hq0_42 hq0_33 hdv_51_5 hdv_51_311 hdv_42_5 hdv_33_5 (evalOrbVec_zero orbReps9 ζ)
    hdv_51_41 hdv_51_32 hdv_42_41 hdv_42_32 hdv_42_311 hdv_33_41 hdv_33_32 hdv_33_311
    hsp_51_5 hsp_51_41 hsp_51_32 hsp_51_311 hsp_42_5 hsp_42_41 hsp_42_32 hsp_42_311 hsp_33_5 hsp_33_41 hsp_33_32 hsp_33_311
    hpsd_51_5 hpsd_51_41 hpsd_51_32 hpsd_51_311 hpsd_42_5 hpsd_42_41 hpsd_42_32 hpsd_42_311 hpsd_33_5 hpsd_33_41 hpsd_33_32 hpsd_33_311

theorem master_unweighted_u6_ineq (ζ : Fin 5 → ℂ) :
    WuniqZeta ζ ≤ 2400 * p11Zeta ζ * U6Zeta ζ :=
  master_ineq_of_vec_eq orbReps9 certD certMlcm certD_pos certMlcm_pos lhsVec q0Vec_51 q0Vec_42 q0Vec_33 delVec_51_41 delVec_51_32 delVec_42_41 delVec_42_32 delVec_42_311 delVec_33_41 delVec_33_32 delVec_33_311 (List.replicate 333 0)
    master_vec_eq (eval_checkLHSKron orbOracle9 orbReps9 lhsVec lhsVec_ok) rhs_total_re_nonneg ζ

end DualSmaleLp.Deg6UnwL2

namespace DualSmaleLp

/-- **Global Unweighted `L^2` Dual Smale Theorem in Degree 6 (inverse critical points)**:
    For every `w : Fin 5 → ℂ` with all `w j ≠ 0`, `1 ≤ Φ_{6,2}(w)`, with equality
    if and only if all five critical points coincide (`w i = w j`). -/
theorem degree6_unweighted_L2_global (w : Fin 5 → ℂ) (hw : ∀ j : Fin 5, w j ≠ 0) :
    1 ≤ phiL2 6 w ∧ (phiL2 6 w = 1 ↔ ∀ i j : Fin 5, w i = w j) :=
  Deg6UnwL2.degree6_unweighted_L2_global_of_master Deg6UnwL2.master_unweighted_u6_ineq w hw

/-- **Global Unweighted `L^2` Dual Smale Theorem in Degree 6 (literal `P : ℂ[X]`)**:
    For every degree-6 polynomial `P : ℂ[X]` with `P(0) = 0` and `P'(0) = 1`,
    `1 ≤ polyPhiLp 6 2 P`, with equality if and only if `P` is a nonzero scaling of
    the extremal polynomial `P_6(z) = (1 - (1 - z)^6) / 6`. -/
theorem degree6_unweighted_L2_global_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 6) (hP0 : P.eval 0 = 0) (hP'0 : (derivative P).eval 0 = 1) :
    1 ≤ polyPhiLp 6 2 P ∧
      (polyPhiLp 6 2 P = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 6) / (6 * c)) :=
  Deg6UnwL2.degree6_unweighted_L2_global_poly_of_master Deg6UnwL2.master_unweighted_u6_ineq P hdeg hP0 hP'0

end DualSmaleLp
