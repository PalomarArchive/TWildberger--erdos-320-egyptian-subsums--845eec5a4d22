/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos320Proofs.Basic
public import Erdos320Proofs.UpperBound
public import Erdos320Proofs.LowerBound
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Top-Level Proof Module for Erdős Problem #320 (`Erdos320Proofs.lean`)

Combines the Bleicher–Erdős (1976) / Bloom upper bound (`UpperBound.lean`) and the
unconditional Bettin–Grenié–Molteni–Sanna (2025) lower bound (`LowerBound.lean`) to prove
`erdos_320_isTheta : (fun N : ℕ ↦ log (S N)) =Θ[atTop] answer`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Filter Real
open scoped Finset

namespace Erdos320Proofs

/-- Matching upper and lower bounds imply `log (S N) =Θ[atTop] answer N`. -/
theorem erdos_320_isTheta :
    (fun N : ℕ ↦ log (S N)) =Θ[atTop] answer := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ := erdos_320_upper
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, Filter.eventually_ge_atTop (⌈expTower 4⌉₊)] with N hN hNge
    have hN_real : expTower 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNge)
    have hS_pos : (1 : ℝ) ≤ (S N : ℝ) := by exact_mod_cast S_pos N
    have hlogS_nn : 0 ≤ log (S N : ℝ) := Real.log_nonneg hS_pos
    have hdepth_ge : 4 ≤ depth N := by
      rw [depth_eq_rdepth]; exact rdepth_ge_of_expTower_le hN_real
    have hlogN_ge : exp 1 ≤ log (N : ℝ) := by
      have := le_log_iter_of_lt_rdepth (x := (N : ℝ)) (j := 1) (by rw [← depth_eq_rdepth]; omega)
      simpa using this
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 3 (depth N), log^[j] (N : ℝ) :=
      Finset.prod_nonneg fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        by_cases hlt : j < depth N
        · exact le_trans (Real.exp_pos 1).le
            (le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; exact hlt))
        · have heq : j = depth N := by omega
          subst heq
          have hprev : exp 1 ≤ log^[depth N - 1] (N : ℝ) :=
            le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; omega)
          rw [show depth N = (depth N - 1) + 1 by omega, log_iter_succ']
          exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hans_nn : 0 ≤ answer N := by
      unfold answer
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg N) (by linarith [Real.exp_pos 1, hlogN_ge])) hprod_nn
    rw [Real.norm_of_nonneg hlogS_nn, Real.norm_of_nonneg hans_nn]
    exact hN
  · -- Lower half: apply `erdos_320_variants_lower` at `k = depth N - 1`
    set c_lo : ℝ := 2 * log 2 * (1 - 3 / (2 * exp 1)) / exp 1
    have hc_lo_pos : 0 < c_lo := by
      dsimp [c_lo]
      have h1 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
      have h2 : 3 < 2 * exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : 0 < 1 - 3 / (2 * exp 1) := by
        rw [sub_pos, div_lt_one (by linarith)]; exact h2
      positivity
    refine Asymptotics.IsBigO.of_bound c_lo⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop (⌈expTower 6⌉₊)] with N hNge
    have hN_real : expTower 6 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNge)
    have hd_ge6 : 6 ≤ depth N := by
      rw [depth_eq_rdepth]; exact rdepth_ge_of_expTower_le hN_real
    set k : ℕ := depth N - 1
    have hk4 : 4 ≤ k := by omega
    have hkN_e : ∀ i ≤ k, exp 1 ≤ log^[i] (N : ℝ) := fun i hi =>
      le_log_iter_of_lt_rdepth (by rw [← depth_eq_rdepth]; omega)
    have hkN : ∀ i ≤ k, (3 : ℝ) / 2 ≤ log^[i] (N : ℝ) := fun i hi =>
      (by linarith [Real.exp_one_gt_d9] : (3 : ℝ) / 2 ≤ exp 1).trans (hkN_e i hi)
    have hlow := erdos_320_variants_lower N k hk4 hkN
    have hlogk_ge : exp 1 ≤ log^[k] (N : ℝ) := hkN_e k le_rfl
    have hfac_ge : 1 - 3 / (2 * exp 1) ≤ 1 - 3 / 2 / log^[k] (N : ℝ) := by
      have h1 : 3 / 2 / log^[k] (N : ℝ) ≤ 3 / (2 * exp 1) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hprod_split : ∏ i ∈ Finset.Icc 3 (depth N), log^[i] (N : ℝ) =
        (∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) * log^[depth N] (N : ℝ) := by
      rw [show Finset.Icc 3 (depth N) = insert (depth N) (Finset.Icc 3 k) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hlogd_lt : log^[depth N] (N : ℝ) < exp 1 := by
      rw [depth_eq_rdepth]; exact rdepth_spec (N : ℝ)
    have hlogd_nn : 0 ≤ log^[depth N] (N : ℝ) := by
      rw [show depth N = k + 1 by omega, log_iter_succ']
      exact Real.log_nonneg (by linarith [Real.exp_one_gt_d9])
    have hprod_k_nn : 0 ≤ ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ) :=
      Finset.prod_nonneg fun i hi => by linarith [hkN i (Finset.mem_Icc.mp hi).2]
    have hN_logN_nn : 0 ≤ (N : ℝ) / log (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg N) (by have h1 := hkN 1 (by omega); rw [Function.iterate_one] at h1; linarith)
    have hans_le : answer N ≤ exp 1 * ((N : ℝ) / log (N : ℝ) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
      unfold answer; rw [hprod_split]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogd_lt.le hprod_k_nn) hN_logN_nn).trans_eq (by ring)
    have hc_mul : c_lo * answer N ≤ log (S N : ℝ) := by
      calc c_lo * answer N
          ≤ c_lo * (exp 1 * ((N : ℝ) / log (N : ℝ) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hans_le hc_lo_pos.le
        _ = (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / (2 * exp 1)) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
            dsimp [c_lo]; have : exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp
        _ ≤ (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] (N : ℝ)) * ∏ i ∈ Finset.Icc 3 k, log^[i] (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hN_logN_nn
            have h2l2 : 0 ≤ 2 * log (2 : ℝ) := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge h2l2) hprod_k_nn
        _ ≤ log (S N : ℝ) := hlow
    have hans_nn : 0 ≤ answer N := by
      unfold answer; rw [hprod_split]
      exact mul_nonneg hN_logN_nn (mul_nonneg hprod_k_nn hlogd_nn)
    have hlogS_nn : 0 ≤ log (S N : ℝ) := Real.log_nonneg (by exact_mod_cast S_pos N)
    rw [Real.norm_of_nonneg hans_nn, Real.norm_of_nonneg hlogS_nn]
    calc answer N = c_lo⁻¹ * (c_lo * answer N) := by field_simp
      _ ≤ c_lo⁻¹ * log (S N : ℝ) := mul_le_mul_of_nonneg_left hc_mul (inv_nonneg.mpr hc_lo_pos.le)

end Erdos320Proofs
