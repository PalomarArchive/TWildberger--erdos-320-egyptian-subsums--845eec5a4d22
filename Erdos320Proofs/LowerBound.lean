/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos320Proofs.Basic
public import Erdos320Proofs.ChebyshevExplicit
public import Erdos320Proofs.EffectivePNT
public import Erdos320Proofs.PrimeCerts
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# BGMS25 Lower Bound for Erdős Problem #320

Unconditional, `sorry`-free, `native_decide`-free, custom-axiom-free formalization of the
Bettin–Grenié–Molteni–Sanna (2025, arXiv:2509.10030) lower bound on `log (S N)`:
```lean
theorem erdos_320_variants_lower (N k : ℕ) (hk : 4 ≤ k) (hkN : ∀ i ≤ k, 3 / 2 ≤ log^[i] N) :
    N / log N * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤
      log (S N)
```
using shift parameter `c = 1/2` (so `y = exp (z - 1/2)` and `h₁ = 1`, `h_{k+1} = exp h_k + 1/2`),
matching `pi_ge_div_log_explicit` for `z ≥ 40` and bootstrapping `[1, 40]` unconditionally via
`PrimeCerts.lean` (`u₅` on `[100, 10000]`), `ChebyshevExplicit.lean` (`ms₅`, `ms₉`, `ms₁₃`),
and the generalized integral recursion (BGMS25 Lemma 6C) with `c₀ = 0.92` on `[6, 40]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Real MeasureTheory Filter Set
open scoped BigOperators Finset Classical

namespace Erdos320Proofs

/-! ## Section 1: Prime-Counting Upper Bounds, `gVal` Growth, and Lemma 6C -/

/-- Elementary Mathlib upper bound `π ⌊x⌋₊ ≤ 2 * log 4 * x / log x + √x` for `x ≥ 4`. -/
lemma primeCounting_le_mathlib {x : ℝ} (hx : 4 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * log 4 * x / log x + sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge2 : 2 ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  set P := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  set P₁ := P.filter (fun p : ℕ => (p : ℝ) ≤ sqrt x)
  set P₂ := P.filter (fun p : ℕ => sqrt x < (p : ℝ))
  have hcard : (Nat.primeCounting ⌊x⌋₊ : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsplit : P.card = P₁.card + P₂.card := by
      have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun p : ℕ => (p : ℝ) ≤ sqrt x)
      have hnot : P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ sqrt x) = P₂ := by
        ext p; simp [P₂, not_le]
      rw [hnot] at h; exact h.symm
    exact_mod_cast hsplit
  have hP1 : (P₁.card : ℝ) ≤ sqrt x := by
    have hsub : P₁ ⊆ Finset.Icc 1 ⌊sqrt x⌋₊ := by
      intro p hp
      obtain ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
      have hprime := (Finset.mem_filter.mp hpP).2
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_floor hple⟩
    have hc : P₁.card ≤ ⌊sqrt x⌋₊ := by
      calc P₁.card ≤ (Finset.Icc 1 ⌊sqrt x⌋₊).card := Finset.card_le_card hsub
        _ = ⌊sqrt x⌋₊ := by simp
    exact (by exact_mod_cast hc : (P₁.card : ℝ) ≤ ⌊sqrt x⌋₊).trans (Nat.floor_le hsqrt_pos.le)
  have hP2 : (P₂.card : ℝ) ≤ 2 * log 4 * x / log x := by
    have hsum : (P₂.card : ℝ) * (log x / 2) ≤ Chebyshev.theta x := by
      have hlow : ∀ p ∈ P₂, log x / 2 ≤ log (p : ℝ) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hlog_sq : log (sqrt x) = log x / 2 := Real.log_sqrt hx_pos.le
        rw [← hlog_sq]; exact Real.log_le_log hsqrt_pos hgt.le
      calc (P₂.card : ℝ) * (log x / 2)
          = ∑ _p ∈ P₂, log x / 2 := by simp
        _ ≤ ∑ p ∈ P₂, log (p : ℝ) := Finset.sum_le_sum hlow
        _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
            · obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpr, hprime⟩ := Finset.mem_filter.mp hpP
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩, hprime⟩
            · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
        _ = Chebyshev.theta x := by rfl
    have hθ := Chebyshev.theta_le_log4_mul_x hx_pos.le
    have hmul : (P₂.card : ℝ) * (log x / 2) ≤ log 4 * x := hsum.trans hθ
    rw [le_div_iff₀ hlogx]; linarith
  linarith

private def coprimes210 : Finset ℕ :=
  (Finset.range 210).filter (fun r => r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0)

private lemma coprimes210_card : coprimes210.card = 48 := by decide

/-- Sieve mod 210 upper bound: `π n ≤ 4 + 48 * ((n + 209) / 210)` for all `n : ℕ`. -/
lemma primeCounting_le_sieve210 (n : ℕ) :
    Nat.primeCounting n ≤ 4 + 48 * ((n + 209) / 210) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  set P := (Finset.range (n + 1)).filter Nat.Prime
  set P_small := P.filter (fun p => p ≤ 7)
  set P_big := P.filter (fun p => ¬ p ≤ 7)
  have hsplit : P.card = P_small.card + P_big.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ 7)).symm
  have hsmall : P_small.card ≤ 4 := by
    have hsub : P_small ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpP).2
      interval_cases p <;> first | decide | exact absurd hpr (by decide)
    exact (Finset.card_le_card hsub).trans (by decide)
  have hbig : P_big.card ≤ 48 * ((n + 209) / 210) := by
    set B := Finset.range ((n + 209) / 210) ×ˢ coprimes210
    have hcard_B : B.card = 48 * ((n + 209) / 210) := by
      rw [Finset.card_product, Finset.card_range, coprimes210_card, mul_comm]
    have hmap : P_big.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p / 210, p % 210)) ?_ ?_
      · intro p hp
        obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hpP
        have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hnd2 : p % 2 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd3 : p % 3 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd5 : p % 5 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hnd7 : p % 7 ≠ 0 := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpr).mp (Nat.dvd_of_mod_eq_zero h); omega
        have hr_mem : p % 210 ∈ coprimes210 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), ?_, ?_, ?_, ?_⟩ <;> omega
        have hq_lt : p / 210 < (n + 209) / 210 := by
          have hr_ne : p % 210 ≠ 0 := by omega
          omega
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_lt, hr_mem⟩
      · intro p₁ _ p₂ _ heq
        have h1 : p₁ / 210 = p₂ / 210 := congrArg Prod.fst heq
        have h2 : p₁ % 210 = p₂ % 210 := congrArg Prod.snd heq
        omega
    omega
  omega

/-- Exact identity `log (Nat.lcmUpto m) = Chebyshev.psi m`. -/
lemma log_lcmUpto_eq_psi (m : ℕ) : log (Nat.lcmUpto m : ℝ) = Chebyshev.psi (m : ℝ) :=
  (Chebyshev.psi_eq_log_lcmUpto m).symm

/-- `ψ n ≤ 1.30 * n + 88` for all `n : ℕ`, proved by strong induction from
`psi_sub_psi_div_six_le` and exact `lcmUpto 29`. -/
lemma psi_le_130_add_88 (n : ℕ) : Chebyshev.psi (n : ℝ) ≤ 1.30 * (n : ℝ) + 88 := by
  have hpsi29 : Chebyshev.psi (29 : ℝ) ≤ 29 := by
    have hlcm_le : Nat.lcmUpto 29 ≤ 2400000000000 := by decide
    have hl := log_lcmUpto_eq_psi 29
    push_cast at hl
    rw [← hl]
    have h1 : (Nat.lcmUpto 29 : ℝ) ≤ (2 : ℝ) ^ 41 * 1.1 := by
      have : (Nat.lcmUpto 29 : ℝ) ≤ 2400000000000 := by exact_mod_cast hlcm_le
      norm_num; linarith
    calc log (Nat.lcmUpto 29 : ℝ) ≤ log ((2 : ℝ) ^ 41 * 1.1) :=
          Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos 29) h1
      _ = 41 * log 2 + log (1.1 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      _ ≤ 41 * 0.693148 + 0.1 := by
          linarith [log2_bounds.2, Real.log_le_sub_one_of_pos (x := (1.1 : ℝ)) (by norm_num)]
      _ ≤ 29 := by norm_num
  have hlog_ub : ∀ x a : ℝ, 0 < x → 0 < a → log x ≤ log a + x / a - 1 := fun x a hx ha => by
    have h := Real.log_le_sub_one_of_pos (x := x / a) (div_pos hx ha)
    rw [Real.log_div hx.ne' ha.ne'] at h; linarith
  have hlog180 : log (180 : ℝ) ≤ 5.2 := by
    rw [show (180 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
    push_cast; linarith [log2_bounds.2, log3_bounds.2, log5_bounds.2]
  have hlog60 : log (60 : ℝ) ≤ 4.1 := by
    rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; linarith [log2_bounds.2, log3_bounds.2, log5_bounds.2]
  have hlog360 : log (360 : ℝ) ≤ 5.9 := by
    rw [show (360 : ℝ) = 2 * 180 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log2_bounds.2]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < 30
    · have hmono : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast (by omega : n ≤ 29))
      linarith [Nat.cast_nonneg (α := ℝ) n]
    push Not at hlt
    have hsub := psi_sub_psi_div_six_le hlt
    have hA := chebA0_bounds.2
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases h180 : n < 180
    · have hq : n / 6 ≤ 29 := by omega
      have hqm : Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hq)
      have hln : log (n : ℝ) ≤ 5.2 := (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h180.le)).trans hlog180
      nlinarith
    push Not at h180
    by_cases h360 : n < 360
    · have hq_ge : 30 ≤ n / 6 := by omega
      have hq_lt : n / 6 < 60 := by omega
      have hq_sub := psi_sub_psi_div_six_le hq_ge
      have hqq : (n / 6) / 6 ≤ 29 := by omega
      have hqqm : Chebyshev.psi (((n / 6) / 6 : ℕ) : ℝ) ≤ Chebyshev.psi (29 : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hqq)
      have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
      have hA_pos : 0 ≤ chebA0 := by linarith [chebA0_bounds.1]
      by_cases h200 : n < 200
      · have hlog200 : log (200 : ℝ) ≤ 5.30 := by
          rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
              Real.log_pow, Real.log_pow]; push_cast; linarith [log2_bounds.2, log5_bounds.2]
        have hlog33 : log (33 : ℝ) ≤ 3.51 := by
          have := hlog_ub 33 32 (by norm_num) (by norm_num)
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at this; push_cast at this; linarith [log2_bounds.2]
        have hln6 : log ((n / 6 : ℕ) : ℝ) ≤ 3.51 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 6)) (by exact_mod_cast (by omega : n / 6 ≤ 33))).trans hlog33
        have hln : log (n : ℝ) ≤ 5.30 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h200.le)).trans hlog200
        have hn180 : (180 : ℝ) ≤ n := by exact_mod_cast h180
        nlinarith [Chebyshev.psi_nonneg ((n / 6 : ℕ) : ℝ)]
      · push Not at h200
        have hln6 : log ((n / 6 : ℕ) : ℝ) ≤ 4.1 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 6)) (by exact_mod_cast hq_lt.le)).trans hlog60
        have hln : log (n : ℝ) ≤ 5.9 :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h360.le)).trans hlog360
        have hn200 : (200 : ℝ) ≤ n := by exact_mod_cast h200
        nlinarith [Chebyshev.psi_nonneg ((n / 6 : ℕ) : ℝ)]
    push Not at h360
    have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by omega))
    have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
    have hn360 : (360 : ℝ) ≤ n := by exact_mod_cast h360
    have hlog_bd : 8 * log (n : ℝ) + 10 ≤ 0.162 * (n : ℝ) := by
      have h1 := hlog_ub (n : ℝ) 360 (by linarith) (by norm_num)
      have hdiv : (n : ℝ) / 360 = (1 / 360 : ℝ) * (n : ℝ) := by ring
      linarith
    nlinarith [chebA0_bounds.1]

/-- Global `gVal m` upper bound: `(gVal m : ℝ) ≤ exp (1.38 * m + 90)` for all `m ≥ 1`. -/
lemma gVal_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (gVal m : ℝ) ≤ exp (1.38 * (m : ℝ) + 90) := by
  have hcast : (gVal m : ℝ) = (Nat.lcmUpto m : ℝ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j := by
    have hq : ((gVal m : ℚ) : ℝ) = ((Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j : ℚ) :=
      congrArg ((↑) : ℚ → ℝ) (gVal_cast_eq m)
    simpa [Nat.cast_sum] using hq
  have hHm : ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j ≤ 1 + log (m : ℝ) := by
    have hrec : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / j ≤ 1 + log (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hstep := one_div_succ_le_log_succ_sub (x := (k : ℝ)) (by exact_mod_cast (by omega : 0 < k))
          have hih' := ih (by omega)
          push_cast; linarith
    exact hrec m hm
  have hHm_exp : 1 + log (m : ℝ) ≤ exp (0.08 * (m : ℝ) + 2) := by
    have h2 := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 12.5) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h2
    have hlog125 : log (12.5 : ℝ) < 2.6 := by
      rw [show (12.5 : ℝ) = 5 ^ 2 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_pow]
      push_cast; linarith [log2_bounds.1, log5_bounds.2]
    have hdiv_eq : (m : ℝ) / 12.5 = 0.08 * (m : ℝ) := by ring
    rw [hdiv_eq] at h2
    linarith [Real.add_one_le_exp (0.08 * (m : ℝ) + 2)]
  have hlcm_exp : (Nat.lcmUpto m : ℝ) ≤ exp (1.30 * (m : ℝ) + 88) := by
    have hpos : (0 : ℝ) < (Nat.lcmUpto m : ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
    rw [← Real.exp_log hpos, log_lcmUpto_eq_psi]
    exact Real.exp_le_exp.mpr (psi_le_130_add_88 m)
  rw [hcast]
  calc (Nat.lcmUpto m : ℝ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j
      ≤ exp (1.30 * (m : ℝ) + 88) * exp (0.08 * (m : ℝ) + 2) :=
        mul_le_mul hlcm_exp (hHm.trans hHm_exp) (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
    _ = exp (1.38 * (m : ℝ) + 90) := by rw [← Real.exp_add]; congr 1; ring

/-- Global upper bound on `π(gVal m)` for Lemma 6C:
`(Nat.primeCounting (gVal m) : ℝ) ≤ exp (1.38 * m + 97) / m` for all `m ≥ 1`. -/
lemma pi_gVal_le_exp {m : ℕ} (hm : 1 ≤ m) :
    (Nat.primeCounting (gVal m) : ℝ) ≤ exp (1.38 * (m : ℝ) + 97) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hg_le := gVal_le_exp hm
  have htriv : (Nat.primeCounting (gVal m) : ℝ) ≤ (gVal m : ℝ) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (gVal m + 1)).filter Nat.Prime ⊆ Finset.Icc 1 (gVal m) := by
      intro p hp
      obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
    have hc := Finset.card_le_card hsub
    simp at hc; exact_mod_cast hc
  by_cases hsmall : m ≤ 1000
  · have hm_exp : (m : ℝ) ≤ exp 7 := by
      have hm_r : (m : ℝ) ≤ 1000 := by exact_mod_cast hsmall
      have h1000 : (1000 : ℝ) ≤ exp 7 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 7
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      linarith
    rw [le_div_iff₀ hm_pos]
    calc (Nat.primeCounting (gVal m) : ℝ) * m
        ≤ exp (1.38 * m + 90) * exp 7 :=
          mul_le_mul (htriv.trans hg_le) hm_exp hm_pos.le (Real.exp_pos _).le
      _ = exp (1.38 * m + 97) := by rw [← Real.exp_add]; congr 1; ring
  · push Not at hsmall
    have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hsmall.le
    have hlog_g : 0.5 * (m : ℝ) ≤ log (gVal m : ℝ) := by
      have hlcm_le_g : Nat.lcmUpto m ≤ gVal m := by
        unfold gVal
        have hmem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
        calc Nat.lcmUpto m = Nat.lcmUpto m / 1 := (Nat.div_one _).symm
          _ ≤ ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      have hpsi_lo := psi_ge_chebyshev (x := (m : ℝ)) (by linarith)
      have hlog_m : 8 * log (m : ℝ) + 12 ≤ 0.42 * (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 200) (by positivity)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have hlog200 : log (200 : ℝ) < 5.31 := by
          rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
              Real.log_pow, Real.log_pow]
          push_cast; linarith [log2_bounds.2, log5_bounds.2]
        linarith
      calc 0.5 * (m : ℝ) ≤ Chebyshev.psi (m : ℝ) := by linarith
        _ = log (Nat.lcmUpto m : ℝ) := (log_lcmUpto_eq_psi m).symm
        _ ≤ log (gVal m : ℝ) := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos m) (by exact_mod_cast hlcm_le_g)
    have hg_pos : 0 < gVal m := by
      unfold gVal
      calc 0 < Nat.lcmUpto m / 1 := by simpa using Nat.lcmUpto_pos m
        _ ≤ ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    have hg_ge4 : (4 : ℝ) ≤ gVal m := by
      have : exp 500 ≤ (gVal m : ℝ) := by
        calc exp 500 ≤ exp (0.5 * m) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ exp (log (gVal m : ℝ)) := Real.exp_le_exp.mpr hlog_g
          _ = gVal m := Real.exp_log (by exact_mod_cast hg_pos)
      linarith [Real.add_one_le_exp (500 : ℝ)]
    have hpi := primeCounting_le_mathlib hg_ge4
    rw [Nat.floor_natCast] at hpi
    have hlog4_lt : log (4 : ℝ) < 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
    have hsqrt_le : sqrt (gVal m : ℝ) ≤ (gVal m : ℝ) / m := by
      have h1 : (m : ℝ) ^ 2 ≤ (gVal m : ℝ) := by
        have h2 : 2 * log (m : ℝ) ≤ 0.5 * (m : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (x := (m : ℝ) / 8) (by positivity)
          rw [Real.log_div (by linarith) (by norm_num)] at h
          have hlog8 : log (8 : ℝ) < 2.09 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log2_bounds.2]
          linarith
        calc (m : ℝ) ^ 2 = exp (2 * log m) := by
              rw [show (2 : ℝ) * log m = (2 : ℕ) * log m by norm_num, Real.exp_nat_mul, Real.exp_log hm_pos]
          _ ≤ exp (log (gVal m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = gVal m := Real.exp_log (by linarith)
      have hsq : sqrt (gVal m : ℝ) * sqrt (gVal m : ℝ) = gVal m := Real.mul_self_sqrt (by linarith)
      have hm_le_sq : (m : ℝ) ≤ sqrt (gVal m : ℝ) := Real.le_sqrt_of_sq_le h1
      rw [le_div_iff₀ hm_pos]; nlinarith
    have hmain : 2 * log 4 * (gVal m : ℝ) / log (gVal m : ℝ) ≤ 6 * (gVal m : ℝ) / m := by
      have h1 : 2 * log 4 * (gVal m : ℝ) / log (gVal m : ℝ) ≤ 2.8 * (gVal m : ℝ) / (0.5 * m) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_g
      have h2 : 2.8 * (gVal m : ℝ) / (0.5 * m) = 5.6 * (gVal m : ℝ) / m := by ring
      have h3 : 5.6 * (gVal m : ℝ) / m ≤ 6 * (gVal m : ℝ) / m :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      linarith
    have h7_exp : (7 : ℝ) ≤ exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
    calc (Nat.primeCounting (gVal m) : ℝ)
        ≤ 6 * (gVal m : ℝ) / m + (gVal m : ℝ) / m := by linarith
      _ = 7 * (gVal m : ℝ) / m := by ring
      _ ≤ (exp 7 * exp (1.38 * m + 90)) / m :=
          div_le_div_of_nonneg_right (mul_le_mul h7_exp hg_le (by linarith) (Real.exp_pos _).le) hm_pos.le
      _ = exp (1.38 * m + 97) / m := by rw [← Real.exp_add]; congr 2; ring

/-! ## Section 2: Step-Function Partial Summation and Generalized Lemma 6C -/

/-- Exact indicator representation of `UCard v` over `UFin y` for `v ∈ [1, y]`. -/
lemma UCard_eq_sum_ite {y v : ℝ} (hvy : v ≤ y) :
    (UCard v : ℝ) = ∑ m ∈ UFin y, if (m : ℝ) ≤ v then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  unfold UCard
  have hset : (Finset.Icc 1 ⌊v⌋₊).filter inU = (UFin y).filter (fun m : ℕ => (m : ℝ) ≤ v) := by
    ext m
    simp only [UFin, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm⟩
      have hm_le : (m : ℝ) ≤ v := (Nat.le_floor_iff (by
        by_contra hv; push Not at hv
        have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega)).mp h2
      exact ⟨⟨⟨h1, Nat.le_floor (hm_le.trans hvy)⟩, hm⟩, hm_le⟩
    · rintro ⟨⟨⟨h1, _⟩, hm⟩, hm_le⟩
      exact ⟨⟨h1, Nat.le_floor hm_le⟩, hm⟩
  exact_mod_cast congrArg Finset.card hset

lemma UCard_intervalIntegrable_mul {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * g v) volume a b := by
  have heq : Set.EqOn (fun v : ℝ => (UCard v : ℝ) * g v)
      (fun v : ℝ => ∑ m ∈ UFin b, (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) := by
    intro v hv; dsimp only
    rw [UCard_eq_sum_ite hv.2, Finset.sum_mul]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc)
  have hsum_int : ∀ (s : Finset ℕ), (∀ m ∈ s, IntegrableOn (fun v : ℝ => (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) volume) →
      IntegrableOn (fun v : ℝ => ∑ m ∈ s, (if (m : ℝ) ≤ v then (1 : ℝ) else 0) * g v) (Set.Icc a b) volume := by
    intro s hs; induction s using Finset.cons_induction with
    | empty => simp
    | cons m s hm ih =>
      simp_rw [Finset.sum_cons]
      exact (hs m (Finset.mem_cons_self _ _)).add (ih fun k hk => hs k (Finset.mem_cons_of_mem hk))
  refine hsum_int (UFin b) fun m _ => ?_
  have h1 : IntegrableOn g (Set.Icc a b) volume := hg.integrableOn_compact isCompact_Icc
  have hmeas : AEStronglyMeasurable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) else 0) (volume.restrict (Set.Icc a b)) :=
    ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := (m : ℝ)))).aestronglyMeasurable.congr
      (ae_of_all _ fun v => by simp [Set.indicator])
  refine Integrable.mono' h1.norm (hmeas.mul h1.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  by_cases h : (m : ℝ) ≤ v <;> simp [h]

/-- Elementary partial summation identity for `UFin y` (zero Stieltjes machinery!):
`∑_{m ∈ UFin y} f m = f y * UCard y - ∫ v in 1..y, UCard v * f' v`. -/
lemma sum_UFin_eq_partial_sum {y : ℝ} (hy : 1 ≤ y) {f f' : ℝ → ℝ}
    (hderiv : ∀ v ∈ Set.Icc (1 : ℝ) y, HasDerivAt f (f' v) v)
    (hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) y)) :
    ∑ m ∈ UFin y, f (m : ℝ) = f y * (UCard y : ℝ) - ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v := by
  have hint_eq : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
      ∑ m ∈ UFin y, (f y - f (m : ℝ)) := by
    have hcongr : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
        ∫ v in (1 : ℝ)..y, ∑ m ∈ UFin y, (if (m : ℝ) ≤ v then f' v else 0) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hy] at hv
      rw [UCard_eq_sum_ite hv.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    have hfin_int : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ),
        (∀ m ∈ s, IntervalIntegrable (g m) volume 1 y) →
        ∫ v in (1 : ℝ)..y, ∑ m ∈ s, g m v = ∑ m ∈ s, ∫ v in (1 : ℝ)..y, g m v := by
      intro s g hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hsum_int : IntervalIntegrable (fun v => ∑ m ∈ s, g m v) volume 1 y := by
          have hgen : ∀ t : Finset ℕ, (∀ m ∈ t, IntervalIntegrable (g m) volume 1 y) →
              IntervalIntegrable (fun v => ∑ m ∈ t, g m v) volume 1 y := fun t ht => by
            induction t using Finset.cons_induction with
            | empty => simp
            | cons b t' hb iht' =>
              simp_rw [Finset.sum_cons]
              exact (ht b (Finset.mem_cons_self _ _)).add (iht' fun k hk => ht k (Finset.mem_cons_of_mem hk))
          exact hgen s fun m hm => hs m (Finset.mem_cons_of_mem hm)
        simp_rw [Finset.sum_cons]
        rw [intervalIntegral.integral_add (hs a (Finset.mem_cons_self _ _)) hsum_int,
            ih (fun m hm => hs m (Finset.mem_cons_of_mem hm))]
    rw [hcongr, hfin_int]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm_le : (m : ℝ) ≤ y := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
      have hsp : ∫ v in (1 : ℝ)..y, (if (m : ℝ) ≤ v then f' v else 0) =
          ∫ v in (m : ℝ)..y, f' v := by
        have h1 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then f' v else 0) volume 1 m := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hm_ge]; exact measurableSet_Ioc)]
          have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hne] with v hv hmem
          rw [Set.uIoc_of_le hm_ge] at hmem
          have hlt : v < (m : ℝ) := lt_of_le_of_ne hmem.2 hv
          simp [not_le.mpr hlt]
        have h2 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then f' v else 0) volume m y := by
          have hf'_my : IntervalIntegrable f' volume m y :=
            (hf'_cont.mono (Set.Icc_subset_Icc_left hm_ge)).intervalIntegrable_of_Icc hm_le
          refine hf'_my.congr fun v hv => ?_
          rw [Set.uIoc_of_le hm_le] at hv; simp [hv.1.le]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hz : ∫ v in (1 : ℝ)..(m : ℝ), (if (m : ℝ) ≤ v then f' v else 0) = 0 := by
          calc ∫ v in (1 : ℝ)..(m : ℝ), (if (m : ℝ) ≤ v then f' v else 0)
              = ∫ _v in (1 : ℝ)..(m : ℝ), (0 : ℝ) := by
                  refine intervalIntegral.integral_congr_ae ?_
                  have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
                  filter_upwards [hne] with v hv hmem
                  rw [Set.uIoc_of_le hm_ge] at hmem
                  simp [not_le.mpr (lt_of_le_of_ne hmem.2 hv)]
            _ = 0 := by simp
        have hpos : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then f' v else 0) = ∫ v in (m : ℝ)..y, f' v :=
          intervalIntegral.integral_congr fun v hv => by
            rw [Set.uIcc_of_le hm_le] at hv; simp [hv.1]
        rw [hz, zero_add, hpos]
      rw [hsp]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv => hderiv v (by rw [Set.uIcc_of_le hm_le] at hv; exact ⟨hm_ge.trans hv.1, hv.2⟩))
        ((hf'_cont.mono (Set.Icc_subset_Icc_left hm_ge)).intervalIntegrable_of_Icc hm_le)
    · intro m _
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
      have h1 : IntegrableOn f' (Set.Icc (1 : ℝ) y) volume := hf'_cont.integrableOn_compact isCompact_Icc
      have hmeas : AEStronglyMeasurable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) else 0) (volume.restrict (Set.Icc 1 y)) :=
        ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_Ici (a := (m : ℝ)))).aestronglyMeasurable.congr
          (ae_of_all _ fun v => by simp [Set.indicator])
      refine (Integrable.mono' h1.norm (hmeas.mul h1.aestronglyMeasurable) (ae_of_all _ fun v => by
        by_cases h : (m : ℝ) ≤ v <;> simp [h])).congr (ae_of_all _ fun v => by dsimp only; by_cases h : (m : ℝ) ≤ v <;> simp [h])
  rw [hint_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (UFin y).card = UCard y := rfl
  rw [hcard]; ring

/-- Integral lower bound from any finite list of distinct elements of `UFin y`! -/
lemma integral_UCard_div_sq_ge_sum {y : ℝ} (hy : 1 ≤ y) (L : List ℕ) (hnd : L.Nodup)
    (hmem : ∀ m ∈ L, m ∈ UFin y) :
    (L.map fun m : ℕ => (1 : ℝ) / m - 1 / y).sum ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
  have hsub : L.toFinset ⊆ UFin y := fun m hm => hmem m (List.mem_toFinset.mp hm)
  have hsum_eq : (L.map fun m : ℕ => (1 : ℝ) / m - 1 / y).sum =
      ∑ m ∈ L.toFinset, ((1 : ℝ) / m - 1 / y) := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum_eq]
  have hU_eq : ∑ m ∈ UFin y, (-(1 : ℝ) / m) = (-(1 : ℝ) / y) * (UCard y : ℝ) -
      ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * ((1 : ℝ) / v ^ 2) := by
    refine sum_UFin_eq_partial_sum hy (f := fun v => -(1 : ℝ) / v) (f' := fun v => (1 : ℝ) / v ^ 2)
      (fun v hv => ?_) ?_
    · have hv0 : v ≠ 0 := by linarith [hv.1]
      have h := (hasDerivAt_inv hv0).neg
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [neg_div, one_div])).congr_deriv (by simp [one_div])
    · exact continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])
  have hfull : ∑ m ∈ UFin y, ((1 : ℝ) / m - 1 / y) = ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
    have h1 : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * ((1 : ℝ) / v ^ 2) =
        ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 :=
      intervalIntegral.integral_congr fun v _ => by ring
    rw [h1] at hU_eq
    have h2 : ∑ m ∈ UFin y, ((1 : ℝ) / m - 1 / y) =
        -(∑ m ∈ UFin y, (-(1 : ℝ) / m)) - (1 / y) * (UCard y : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_neg_distrib]
      have hc : (UFin y).card = UCard y := rfl
      rw [hc]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => by ring
      · ring
    have hmul_eq : (-(1 : ℝ) / y) * (UCard y : ℝ) = -((1 / y) * (UCard y : ℝ)) := by ring
    linarith [hU_eq, h2, hmul_eq]
  rw [← hfull]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_le : (m : ℝ) ≤ y := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))
  have := one_div_le_one_div_of_le hm_pos hm_le
  linarith

/-- Base integral from BGMS25 Lemma 4C: `∫ v in 1..exp(exp 1), UCard v / v^2 ≥ 2.20`. -/
lemma base_integral_ge_220 :
    (2.20 : ℝ) ≤ ∫ v in (1 : ℝ)..exp (exp 1), (UCard v : ℝ) / v ^ 2 := by
  let U15 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14]
  have hnd : U15.Nodup := by decide
  have hee : (15.15 : ℝ) ≤ exp (exp 1) := by
    have he : (2.7182818 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog15' : log (15.15 : ℝ) ≤ exp 1 := by
      have h1 : (15.15 : ℝ) = 16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) := by norm_num
      have h2 := (log_one_add_div_one_sub_bounds (t := (17 : ℝ) / 623) (by norm_num) (by norm_num)).1
      have hneg : log ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) = -log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
        rw [← Real.log_inv, inv_div]
      calc log (15.15 : ℝ) = log (16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623))) := by rw [h1]
        _ = 4 * log 2 - log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
            rw [Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, hneg]
            norm_num; ring
        _ ≤ 4 * 0.6931472 - 2 * (17 / 623 + (17 / 623) ^ 3 / 3) := by linarith [Real.log_two_lt_d9]
        _ ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_le_iff_le_exp (by norm_num)).mp hlog15'
  have hmem : ∀ m ∈ U15, m ∈ UFin (exp (exp 1)) := by
    intro m hm
    have hU100 : m ∈ U100List := by
      simp only [U15, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hU := U100List_subset_U m hU100
    have hle14 : m ≤ 14 := by
      simp only [U15, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU.1, Nat.le_floor (by
      have : (m : ℝ) ≤ 14 := by exact_mod_cast hle14
      linarith)⟩, hU⟩
  have hsum := integral_UCard_div_sq_ge_sum (by linarith : (1 : ℝ) ≤ exp (exp 1)) U15 hnd hmem
  have hnum : (2.20 : ℝ) ≤ (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / exp (exp 1)).sum := by
    have hstep : (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / 15.15).sum ≤
        (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / exp (exp 1)).sum := by
      have hinv : 1 / exp (exp 1) ≤ 1 / (15.15 : ℝ) := one_div_le_one_div_of_le (by norm_num) hee
      simp only [U15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith
    have hval : (2.20 : ℝ) ≤ (U15.map fun m : ℕ => (1 : ℝ) / m - 1 / 15.15).sum := by
      simp only [U15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
    linarith
  exact hnum.trans hsum

/-- Generalized **BGMS25 Lemma 2C** injection: for any finite subset `M ⊆ UFin y` and `x ≥ 1`,
`∑_{m ∈ M} (π(x/m) - π(gVal m)) ≤ UCard x`. -/
lemma sum_pi_sub_pi_gVal_le_UCard {M : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hM : ∀ m ∈ M, inU m) :
    ∑ m ∈ M, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ)) ≤ (UCard x : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (M : Set ℕ) fun m =>
      ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p) := by
    intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hn₁
    obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hn₂
    have hpr₁ : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hpr₂ : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hgt₁ : gVal m₁ < p₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1
    have hgt₂ : gVal m₂ < p₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1
    have hm1_lt_p1 : m₁ < p₁ := lt_of_le_of_lt (by
      have hm1_pos := (hM m₁ hm₁).1
      unfold gVal
      exact (Nat.le_of_dvd (Nat.lcmUpto_pos m₁) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1_pos, le_rfl⟩))).trans
        (by simpa using Finset.single_le_sum (f := fun j => Nat.lcmUpto m₁ / j) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm1_pos⟩))) hgt₁
    have hm2_lt_p2 : m₂ < p₂ := lt_of_le_of_lt (by
      have hm2_pos := (hM m₂ hm₂).1
      unfold gVal
      exact (Nat.le_of_dvd (Nat.lcmUpto_pos m₂) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm2_pos, le_rfl⟩))).trans
        (by simpa using Finset.single_le_sum (f := fun j => Nat.lcmUpto m₂ / j) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hm2_pos⟩))) hgt₂
    have hp1_dvd : p₁ ∣ m₂ * p₂ := heq ▸ dvd_mul_left p₁ m₁
    rcases hpr₁.dvd_mul.mp hp1_dvd with hd | hd
    · have := Nat.le_of_dvd (hM m₂ hm₂).1 hd
      have hp2_dvd : p₂ ∣ m₁ * p₁ := heq.symm ▸ dvd_mul_left p₂ m₂
      rcases hpr₂.dvd_mul.mp hp2_dvd with hd2 | hd2
      · have := Nat.le_of_dvd (hM m₁ hm₁).1 hd2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr₂ hpr₁).mp hd2; omega
    · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).mp hd
      subst hpeq
      exact hne (Nat.eq_of_mul_eq_mul_right hpr₁.pos heq.symm)
  have hsub : M.biUnion (fun m => ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)) ⊆ UFin x := by
    intro n hn
    obtain ⟨m, hm, hn_img⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn_img
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hple⟩ := Finset.mem_Ioc.mp hpI
    have hU := hM m hm
    have hmemU : inU (m * p) := by simpa using mul_prime_pow_mem_U_of_gt hU hpr hgt (r := 1) le_rfl
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
    have hle_x : ((m * p : ℕ) : ℝ) ≤ x := by
      have hp_r : (p : ℝ) ≤ x / m := (by exact_mod_cast hple : (p : ℝ) ≤ ⌊x / m⌋₊).trans (Nat.floor_le (by positivity))
      push_cast; exact (le_div_iff₀' hm_pos).mp hp_r
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmemU.1, Nat.le_floor hle_x⟩, hmemU⟩
  have hcard_le : ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) ≤ (UCard x : ℝ) := by
    have hnat : ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)).card ≤ UCard x := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have heq_card : ∀ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).image (fun p => m * p)).card =
        ((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card := fun m hm =>
      Finset.card_image_of_injective _ (mul_right_injective₀ (by have := (hM m hm).1; omega))
    rw [Finset.sum_congr rfl heq_card] at hnat
    exact_mod_cast hnat
  calc ∑ m ∈ M, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ))
      ≤ ∑ m ∈ M, (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
            Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        set S₁ := (Finset.range (gVal m + 1)).filter Nat.Prime
        set S₂ := (Finset.range (⌊x / m⌋₊ + 1)).filter Nat.Prime
        have hsd : S₂ \ S₁ = (Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime := by
          ext p; simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨⟨?_, by omega⟩, h2⟩; by_contra hle; exact h3 ⟨by omega, h2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
        have hle_s : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
          calc S₂.card ≤ (S₁ ∪ (S₂ \ S₁)).card := Finset.card_le_card (fun p hp => by
                by_cases h : p ∈ S₁ <;> simp [h, hp])
            _ ≤ S₁.card + (S₂ \ S₁).card := Finset.card_union_le _ _
        rw [hsd] at hle_s
        have hle_r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (((Finset.Ioc (gVal m) ⌊x / m⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast hle_s
        linarith
    _ ≤ (UCard x : ℝ) := hcard_le

/-- **Generalized BGMS25 Lemma 6C** using `B(v) = exp (1.38 * v + 97) / v` (derivative `> 0` for all `v ≥ 1`!):
whenever `y ≥ 1`, `c₀ > 0`, `exp (1.38 * y + 97) ≤ c₀ * x / log x`, and
`∀ m ∈ UFin y, c₀ * (x / m) / log x ≤ π ⌊x / m⌋₊`, we have
`c₀ * (x / log x) * ∫ v in 1..y, UCard v / v^2 ≤ UCard x`. -/
theorem lemma_6C_gen {c₀ x y : ℝ} (_hc₀ : 0 < c₀) (hy : 1 ≤ y) (hx : exp 1 < x)
    (hxy : exp (1.38 * y + 97) ≤ c₀ * x / log x)
    (hpi : ∀ m ∈ UFin y, c₀ * (x / m) / log x ≤ (Nat.primeCounting ⌊x / m⌋₊ : ℝ)) :
    c₀ * (x / log x) * (∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) ≤ (UCard x : ℝ) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hlogx_pos : 0 < log x := by linarith [(Real.lt_log_iff_exp_lt hx_pos).mpr hx]
  let f : ℝ → ℝ := fun v => c₀ * x / (v * log x) - exp (1.38 * v + 97) / v
  let f' : ℝ → ℝ := fun v => -(c₀ * x / (v ^ 2 * log x)) - exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2
  have hderiv : ∀ v ∈ Set.Icc (1 : ℝ) y, HasDerivAt f (f' v) v := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hd1 : HasDerivAt (fun w : ℝ => c₀ * x / (w * log x)) (-(c₀ * x / (v ^ 2 * log x))) v := by
      have h := (hasDerivAt_inv hv0).const_mul (c₀ * x / log x)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by ring)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun w : ℝ => exp (1.38 * w + 97) / w)
        (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) v := by
      have he : HasDerivAt (fun w : ℝ => exp (1.38 * w + 97)) (exp (1.38 * v + 97) * 1.38) v :=
        ((((hasDerivAt_id v).const_mul 1.38).add_const 97).exp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by simp only [id_eq])).congr_deriv (by simp only [id_eq]; ring)
      exact (he.div (hasDerivAt_id v) hv0).congr_deriv (by simp only [id_eq]; field_simp)
    exact hd1.sub hd2
  have hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) y) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.div ((continuousOn_pow 2).mul continuousOn_const) fun v hv => mul_ne_zero (pow_ne_zero 2 (by linarith [hv.1])) hlogx_pos.ne').neg
    · refine ((Continuous.continuousOn (by fun_prop)).mul (Continuous.continuousOn (by fun_prop))).div
        (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])
  have hpart := sum_UFin_eq_partial_sum hy hderiv hf'_cont
  have hbd_nn : 0 ≤ f y * (UCard y : ℝ) := by
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    dsimp [f]
    have : c₀ * x / (y * log x) - exp (1.38 * y + 97) / y = (c₀ * x / log x - exp (1.38 * y + 97)) / y := by
      have hy0 : y ≠ 0 := by linarith
      field_simp
    rw [this]; exact div_nonneg (by linarith) (by linarith)
  have hint_split : -∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
      c₀ * (x / log x) * (∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) +
      ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) := by
    have hi1 : IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) volume 1 y :=
      UCard_intervalIntegrable_mul hy (continuousOn_const.div ((continuousOn_pow 2).mul continuousOn_const) fun v hv => by positivity [hv.1])
    have hi2 : IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2)) volume 1 y :=
      UCard_intervalIntegrable_mul hy (((Continuous.continuousOn (by fun_prop)).mul (Continuous.continuousOn (by fun_prop))).div
        (continuousOn_pow 2) fun v hv => by positivity [hv.1])
    have heq : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
        -(∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) -
        ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) := by
      have hcongr : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * f' v =
          ∫ v in (1 : ℝ)..y, (-(UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x)) -
            (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2)) :=
        intervalIntegral.integral_congr fun v _ => by dsimp [f']; ring
      rw [hcongr, intervalIntegral.integral_sub ((hi1.const_mul (-1)).congr fun v _ => by ring) hi2,
          show (∫ v in (1 : ℝ)..y, -(UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) =
            -(∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x))) by
              rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun v _ => by ring]
    have hfac : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (c₀ * x / (v ^ 2 * log x)) =
        c₀ * (x / log x) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    linarith
  have hB'_nn : 0 ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) * (exp (1.38 * v + 97) * (1.38 * v - 1) / v ^ 2) :=
    intervalIntegral.integral_nonneg hy fun v hv =>
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hv.1])) (sq_nonneg _))
  calc c₀ * (x / log x) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2
      ≤ ∑ m ∈ UFin y, f (m : ℝ) := by linarith
    _ ≤ ∑ m ∈ UFin y, ((Nat.primeCounting ⌊x / m⌋₊ : ℝ) - (Nat.primeCounting (gVal m) : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hU := (Finset.mem_filter.mp hm).2
        have h1 := hpi m hm
        have h2 := pi_gVal_le_exp hU.1
        have heq_f : f (m : ℝ) = c₀ * (x / m) / log x - exp (1.38 * m + 97) / m := by
          dsimp [f]; ring
        rw [heq_f]; linarith
    _ ≤ (UCard x : ℝ) := sum_pi_sub_pi_gVal_le_UCard (by linarith [Real.add_one_le_exp (1 : ℝ)]) (fun m hm => (Finset.mem_filter.mp hm).2)

/-! ## Section 3: The Normalized Function `G(z)` and Small-`z` Bootstrap on `[1, 40]` -/

/-- Normalized Ulam count `G(z) = (exp z / exp (exp z)) * UCard (exp (exp z))`. -/
noncomputable def G (z : ℝ) : ℝ :=
  exp z / exp (exp z) * (UCard (exp (exp z)) : ℝ)

/-- Integral transform `IG(w) = 2.20 + ∫ t in 1..w, G t`. -/
noncomputable def IG (w : ℝ) : ℝ :=
  (2.20 : ℝ) + ∫ t in (1 : ℝ)..w, G t

lemma G_nonneg (z : ℝ) : 0 ≤ G z := by
  unfold G; positivity

lemma G_intervalIntegrable (a b : ℝ) : IntervalIntegrable G volume a b := by
  have hle : ∀ u v : ℝ, u ≤ v → IntervalIntegrable G volume u v := by
    intro u v huv
    have hmono : Monotone (fun t : ℝ => (UCard (exp (exp t)) : ℝ)) :=
      fun _ _ h => Nat.cast_le.mpr (UCard_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h)))
    have hcont : Continuous (fun t : ℝ => exp t / exp (exp t)) :=
      Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne'
    have hmeas : AEStronglyMeasurable G (volume.restrict (Set.Icc u v)) :=
      (hcont.measurable.mul hmono.measurable).aestronglyMeasurable
    have hbound : IntegrableOn (fun t : ℝ => exp t / exp (exp t) * (UCard (exp (exp v)) : ℝ)) (Set.Icc u v) volume :=
      (hcont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    refine Integrable.mono' hbound hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (G_nonneg t)]
    unfold G
    exact mul_le_mul_of_nonneg_left (hmono ht.2) (by positivity)
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · exact (hle b a hba).symm

lemma IG_sub_IG {a b : ℝ} : IG b - IG a = ∫ t in a..b, G t := by
  unfold IG
  have h := intervalIntegral.integral_add_adjacent_intervals (G_intervalIntegrable 1 a) (G_intervalIntegrable a b)
  linarith

lemma IG_mono {a b : ℝ} (hab : a ≤ b) : IG a ≤ IG b := by
  have h : 0 ≤ IG b - IG a := by
    rw [IG_sub_IG]
    exact intervalIntegral.integral_nonneg hab fun t _ => G_nonneg t
  linarith

/-- Change of variables: `∫ w in 1..W, G w = ∫ v in exp(exp 1)..exp(exp W), UCard v / v^2`
via finite indicator-sum evaluation (no continuity requirement on `UCard`). -/
lemma integral_G_eq {W : ℝ} (hW : 1 ≤ W) :
    ∫ w in (1 : ℝ)..W, G w = ∫ v in exp (exp 1)..exp (exp W), (UCard v : ℝ) / v ^ 2 := by
  set y := exp (exp W)
  set a := exp (exp 1)
  have hay : a ≤ y := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hW)
  have hfin_int : ∀ (u v : ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ m ∈ s, IntervalIntegrable (f m) volume u v) →
      ∫ t in u..v, ∑ m ∈ s, f m t = ∑ m ∈ s, ∫ t in u..v, f m t := by
    intro u v s f hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons m s hm ih =>
      have hrest : IntervalIntegrable (fun t => ∑ k ∈ s, f k t) volume u v := by
        have hgen : ∀ t : Finset ℕ, (∀ k ∈ t, IntervalIntegrable (f k) volume u v) →
            IntervalIntegrable (fun r => ∑ k ∈ t, f k r) volume u v := fun t ht => by
          induction t using Finset.cons_induction with
          | empty => exact intervalIntegrable_const (c := (0 : ℝ))
          | cons b t' hb iht' =>
            simp_rw [Finset.sum_cons]
            exact (ht b (Finset.mem_cons_self _ _)).add (iht' fun k hk => ht k (Finset.mem_cons_of_mem hk))
        exact hgen s fun k hk => hs k (Finset.mem_cons_of_mem hk)
      simp_rw [Finset.sum_cons]
      rw [intervalIntegral.integral_add (hs m (Finset.mem_cons_self _ _)) hrest,
          ih fun k hk => hs k (Finset.mem_cons_of_mem hk)]
  have hG_sum : ∫ w in (1 : ℝ)..W, G w =
      ∑ m ∈ UFin y, ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) := by
    have hc : ∫ w in (1 : ℝ)..W, G w =
        ∫ w in (1 : ℝ)..W, ∑ m ∈ UFin y, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hW] at hw
      unfold G
      rw [UCard_eq_sum_ite (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.2)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hc, hfin_int]
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hW]
    have hcont : ContinuousOn (fun w : ℝ => exp w / exp (exp w)) (Set.Icc 1 W) :=
      (Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').continuousOn
    have h1 : IntegrableOn (fun w : ℝ => exp w / exp (exp w)) (Set.Icc 1 W) volume :=
      hcont.integrableOn_compact isCompact_Icc
    have hm_set : MeasurableSet {w : ℝ | (m : ℝ) ≤ exp (exp w)} :=
      measurableSet_le measurable_const (Real.continuous_exp.comp Real.continuous_exp).measurable
    exact (h1.indicator hm_set).congr (ae_of_all _ fun w => by simp [Set.indicator])
  have hU_sum : ∫ v in a..y, (UCard v : ℝ) / v ^ 2 =
      ∑ m ∈ UFin y, ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) := by
    have hc : ∫ v in a..y, (UCard v : ℝ) / v ^ 2 =
        ∫ v in a..y, ∑ m ∈ UFin y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hay] at hv
      rw [UCard_eq_sum_ite hv.2, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hc, hfin_int]
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hay]
    have hcont : ContinuousOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Icc a y) :=
      continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [Real.exp_pos (exp 1), hv.1])
    have h1 : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Icc a y) volume :=
      hcont.integrableOn_compact isCompact_Icc
    exact (h1.indicator (measurableSet_Ici (a := (m : ℝ)))).congr (ae_of_all _ fun v => by simp [Set.indicator])
  rw [hG_sum, hU_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_le_y : (m : ℝ) ≤ y :=
    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (Real.exp_pos _).le)
  have hterm_G : ∀ w₀ : ℝ, 1 ≤ w₀ → w₀ ≤ W →
      ∫ w in w₀..W, exp w / exp (exp w) = 1 / exp (exp w₀) - 1 / y := fun w₀ _ hw0 => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w₀) (b := W)
      (f := fun w => -(1 / exp (exp w))) (f' := fun w => exp w / exp (exp w))
      (fun w _ => by
        have he : HasDerivAt (fun t => exp (exp t)) (exp (exp w) * exp w) w :=
          (Real.hasDerivAt_exp (exp w)).comp w (Real.hasDerivAt_exp w)
        exact ((he.inv (Real.exp_pos _).ne').neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
          |>.congr_deriv (by field_simp))
      ((Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').intervalIntegrable _ _)
    linarith
  have hterm_U : ∀ v₀ : ℝ, a ≤ v₀ → v₀ ≤ y →
      ∫ v in v₀..y, (1 : ℝ) / v ^ 2 = 1 / v₀ - 1 / y := fun v₀ hv0 hvy => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := v₀) (b := y)
      (f := fun v => -(1 / v)) (f' := fun v => (1 : ℝ) / v ^ 2)
      (fun v hv => by
        rw [Set.uIcc_of_le hvy] at hv
        have hv_ne : v ≠ 0 := by linarith [Real.exp_pos (exp 1), hv.1]
        exact ((hasDerivAt_inv hv_ne).neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
          |>.congr_deriv (by ring))
      ((continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [Real.exp_pos (exp 1), hv.1])).intervalIntegrable_of_Icc hvy)
    linarith
  by_cases hma : (m : ℝ) ≤ a
  · have hL : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
        1 / a - 1 / y := by
      have hL_eq : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
          ∫ w in (1 : ℝ)..W, exp w / exp (exp w) :=
        intervalIntegral.integral_congr fun w hw => by
          rw [Set.uIcc_of_le hW] at hw
          exact ite_eq_left (hma.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1)))
      rw [hL_eq]; simpa [a] using hterm_G 1 le_rfl hW
    have hR : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / a - 1 / y := by
      have hR_eq : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) =
          ∫ v in a..y, (1 : ℝ) / v ^ 2 :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hay] at hv; exact ite_eq_left (hma.trans hv.1)
      rw [hR_eq]; simpa using hterm_U a le_rfl hay
    rw [hL, hR]
  · push Not at hma
    set w₀ := log (log (m : ℝ))
    have hlogm_gt : exp 1 < log (m : ℝ) := (Real.lt_log_iff_exp_lt hm_pos).mpr hma
    have hw0_ge1 : 1 ≤ w₀ := ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr hlogm_gt).le
    have hw0_leW : w₀ ≤ W := by
      dsimp [w₀]
      have h1 : log (m : ℝ) ≤ exp W := by
        rw [← Real.log_exp (exp W)]; exact Real.log_le_log hm_pos hm_le_y
      rw [← Real.log_exp W]; exact Real.log_le_log (by linarith [Real.exp_pos 1]) h1
    have hexpw0 : exp (exp w₀) = (m : ℝ) := by
      dsimp [w₀]; rw [Real.exp_log (by linarith [Real.exp_pos 1]), Real.exp_log hm_pos]
    have hL : ∫ w in (1 : ℝ)..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
        1 / (m : ℝ) - 1 / y := by
      have hc1 : IntervalIntegrable (fun w : ℝ => if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) volume 1 w₀ := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hw0_ge1]; exact measurableSet_Ioc)]
        have hne : ∀ᵐ w ∂volume, w ≠ w₀ := by rw [ae_iff]; simp
        filter_upwards [hne] with w hw hmem
        rw [Set.uIoc_of_le hw0_ge1] at hmem
        have hlt : exp (exp w) < (m : ℝ) := by
          rw [← hexpw0]; exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_of_le_of_ne hmem.2 hw))
        exact (ite_eq_right (not_le.mpr hlt)).symm
      have hc2 : IntervalIntegrable (fun w : ℝ => if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) volume w₀ W := by
        refine ((Real.continuous_exp.div (Real.continuous_exp.comp Real.continuous_exp) fun _ => (Real.exp_pos _).ne').intervalIntegrable w₀ W).congr fun w hw => ?_
        rw [Set.uIoc_of_le hw0_leW] at hw
        exact (ite_eq_left (by rw [← hexpw0]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1.le))).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
      have hz : ∫ w in (1 : ℝ)..w₀, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) = 0 := by
        calc ∫ w in (1 : ℝ)..w₀, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0)
            = ∫ _w in (1 : ℝ)..w₀, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne : ∀ᵐ w ∂volume, w ≠ w₀ := by rw [ae_iff]; simp
              filter_upwards [hne] with w hw hmem
              rw [Set.uIoc_of_le hw0_ge1] at hmem
              exact ite_eq_right (not_le.mpr (by rw [← hexpw0]; exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (lt_of_le_of_ne hmem.2 hw))))
          _ = 0 := by simp
      have hp : ∫ w in w₀..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) = 1 / (m : ℝ) - 1 / y := by
        have hp_eq : ∫ w in w₀..W, (if (m : ℝ) ≤ exp (exp w) then exp w / exp (exp w) else 0) =
            ∫ w in w₀..W, exp w / exp (exp w) :=
          intervalIntegral.integral_congr fun w hw => by
            rw [Set.uIcc_of_le hw0_leW] at hw
            exact ite_eq_left (by rw [← hexpw0]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hw.1))
        rw [hp_eq, hterm_G w₀ hw0_ge1 hw0_leW, hexpw0]
      rw [hz, zero_add, hp]
    have hR : ∫ v in a..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / (m : ℝ) - 1 / y := by
      have hc1 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) volume a m := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' (by rw [Set.uIoc_of_le hma.le]; exact measurableSet_Ioc)]
        have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with v hv hmem
        rw [Set.uIoc_of_le hma.le] at hmem
        exact (ite_eq_right (not_le.mpr (lt_of_le_of_ne hmem.2 hv))).symm
      have hc2 : IntervalIntegrable (fun v : ℝ => if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) volume m y := by
        have hci : IntervalIntegrable (fun v : ℝ => (1 : ℝ) / v ^ 2) volume m y :=
          (continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [hv.1])).intervalIntegrable_of_Icc hm_le_y
        refine hci.congr fun v hv => ?_
        rw [Set.uIoc_of_le hm_le_y] at hv; exact (ite_eq_left hv.1.le).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
      have hz : ∫ v in a..(m : ℝ), (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 0 := by
        calc ∫ v in a..(m : ℝ), (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0)
            = ∫ _v in a..(m : ℝ), (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne : ∀ᵐ v ∂volume, v ≠ (m : ℝ) := by rw [ae_iff]; simp
              filter_upwards [hne] with v hv hmem
              rw [Set.uIoc_of_le hma.le] at hmem
              exact ite_eq_right (not_le.mpr (lt_of_le_of_ne hmem.2 hv))
          _ = 0 := by simp
      have hp : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) = 1 / (m : ℝ) - 1 / y := by
        have hp_eq : ∫ v in (m : ℝ)..y, (if (m : ℝ) ≤ v then (1 : ℝ) / v ^ 2 else 0) =
            ∫ v in (m : ℝ)..y, (1 : ℝ) / v ^ 2 :=
          intervalIntegral.integral_congr fun v hv => by
            rw [Set.uIcc_of_le hm_le_y] at hv; exact ite_eq_left hv.1
        rw [hp_eq, hterm_U (m : ℝ) hma.le hm_le_y]
      rw [hz, zero_add, hp]
    rw [hL, hR]

/-- Master recursion for `G` (for `z ≥ exp 1 + 1/2`). -/
lemma G_ge_c0_IG {c₀ z : ℝ} (hc₀ : 0 < c₀) (hz : exp 1 + 1 / 2 ≤ z)
    (hxy : exp (1.38 * exp (z - 1 / 2) + 97) ≤ c₀ * exp (exp z) / exp z)
    (hpi : ∀ m ∈ UFin (exp (z - 1 / 2)),
      c₀ * (exp (exp z) / m) / exp z ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ)) :
    c₀ * IG (log (z - 1 / 2)) ≤ G z := by
  set x := exp (exp z)
  set y := exp (z - 1 / 2)
  set W := log (z - 1 / 2)
  have hx_gt_e : exp 1 < x := Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp z, Real.exp_one_gt_d9])
  have hlogx : log x = exp z := Real.log_exp _
  have hW_ge1 : 1 ≤ W := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr (by linarith)
  have hy_ge_ee : exp (exp 1) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have hy_ge1 : 1 ≤ y := le_trans (Real.one_le_exp (Real.exp_pos 1).le) hy_ge_ee
  have hexpW : exp (exp W) = y := by
    dsimp [W, y]; rw [Real.exp_log (by linarith [Real.exp_pos 1])]
  have h6C := lemma_6C_gen hc₀ hy_ge1 hx_gt_e (by rwa [hlogx]) (by simpa [hlogx] using hpi)
  have hint_split : ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 =
      (∫ v in (1 : ℝ)..exp (exp 1), (UCard v : ℝ) / v ^ 2) +
      (∫ v in exp (exp 1)..y, (UCard v : ℝ) / v ^ 2) := by
    have hcont : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        IntervalIntegrable (fun v : ℝ => (UCard v : ℝ) / v ^ 2) volume a b := fun a b ha hab => by
      have h := UCard_intervalIntegrable_mul hab (g := fun v : ℝ => (1 : ℝ) / v ^ 2)
        (continuousOn_const.div (continuousOn_pow 2) fun v hv => pow_ne_zero 2 (by linarith [ha, hv.1]))
      exact h.congr fun v _ => by ring
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont 1 (exp (exp 1)) le_rfl (Real.one_le_exp (Real.exp_pos 1).le))
      (hcont (exp (exp 1)) y (Real.one_le_exp (Real.exp_pos 1).le) hy_ge_ee)).symm
  have hIG_le : IG W ≤ ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 := by
    unfold IG
    rw [hint_split, integral_G_eq hW_ge1, hexpW]
    linarith [base_integral_ge_220]
  rw [hlogx] at h6C
  have hfac_pos : 0 < exp z / x := by positivity
  calc c₀ * IG W ≤ c₀ * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2 :=
        mul_le_mul_of_nonneg_left hIG_le hc₀.le
    _ = (exp z / x) * (c₀ * (x / exp z) * ∫ v in (1 : ℝ)..y, (UCard v : ℝ) / v ^ 2) := by
        have hx0 : x ≠ 0 := (Real.exp_pos _).ne'
        have he0 : exp z ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    _ ≤ (exp z / x) * (UCard x : ℝ) := mul_le_mul_of_nonneg_left h6C hfac_pos.le
    _ = G z := rfl

private lemma boundary_ineq_65 {z : ℝ} (hz : 6.5 ≤ z) :
    1.38 * exp (z - 1 / 2) + 97 + z + 0.1 ≤ exp z := by
  have he_gt : (2.71828 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhalf : (1.648 : ℝ) ≤ exp (1 / 2 : ℝ) := by
    have hsq : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hfac : 1.38 * exp (z - 1 / 2) ≤ 0.838 * exp z := by
    have hsplit : exp z = exp (z - 1 / 2) * exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < exp (z - 1 / 2) := Real.exp_pos _
    have hmul : 1.38 ≤ 0.838 * exp (1 / 2 : ℝ) := by linarith
    rw [hsplit]; nlinarith
  have hexp65 : (664 : ℝ) ≤ exp 6.5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith : (2.718 : ℝ) ≤ exp 1) 6
    rw [← Real.exp_nat_mul] at h; norm_num at h
    have hmul : exp 6.5 = exp 6 * exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hdiff : z + 97.1 ≤ 0.162 * exp z := by
    have h1 : 0.162 * exp 6.5 ≥ 6.5 + 97.1 := by linarith
    have h2 : z - 6.5 ≤ 0.162 * (exp z - exp 6.5) := by
      have h3 := Real.add_one_le_exp (z - 6.5)
      have h4 : exp z = exp 6.5 * exp (z - 6.5) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith
    linarith
  linarith

private lemma log_092_ge : (-0.1 : ℝ) ≤ log (0.92 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (x := (1 : ℝ) / 0.92) (by norm_num)
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
  linarith

/-- Chebyshev-based recursion on `[6.5, ∞)`: `0.92 * IG (log (z - 1/2)) ≤ G z`. -/
theorem G_ge_092_IG {z : ℝ} (hz : 6.5 ≤ z) :
    (0.92 : ℝ) * IG (log (z - 1 / 2)) ≤ G z := by
  have hz' : exp 1 + 1 / 2 ≤ z := by linarith [Real.exp_one_lt_d9]
  refine G_ge_c0_IG (by norm_num) hz' ?_ ?_
  · have hb := boundary_ineq_65 hz
    have hlog : exp (-0.1 : ℝ) ≤ 0.92 := (Real.le_log_iff_exp_le (by norm_num)).mp log_092_ge
    calc exp (1.38 * exp (z - 1 / 2) + 97)
        ≤ exp (exp z - z - 0.1) := Real.exp_le_exp.mpr (by linarith)
      _ = exp (-0.1 : ℝ) * exp (exp z) / exp z := by
          rw [show exp z - z - 0.1 = -0.1 + exp z - z by ring, Real.exp_sub, Real.exp_add]
      _ ≤ 0.92 * exp (exp z) / exp z := by gcongr
  · intro m hm
    have hU := (Finset.mem_filter.mp hm).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
    have hm_le : (m : ℝ) ≤ exp (z - 1 / 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊exp (z - 1 / 2)⌋₊).trans
        (Nat.floor_le (Real.exp_pos _).le)
    have harg : (10 : ℝ) ^ 8 ≤ exp (exp z) / m := by
      have hexp6 : (402 : ℝ) ≤ exp 6 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 6
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      have hexp20 : (10 : ℝ) ^ 8 ≤ exp 20 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 20
        rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
      have hsub20 : 20 ≤ exp z - z + 1 / 2 := by
        have h1 : z - 6 ≤ exp z - exp 6 := by
          have h2 := Real.add_one_le_exp (z - 6)
          have h3 : exp z = exp 6 * exp (z - 6) := by rw [← Real.exp_add]; congr 1; ring
          nlinarith
        linarith
      calc (10 : ℝ) ^ 8 ≤ exp 20 := hexp20
        _ ≤ exp (exp z - z + 1 / 2) := Real.exp_le_exp.mpr hsub20
        _ = exp (exp z) / exp (z - 1 / 2) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ exp (exp z) / m := by gcongr
    have hpi := pi_ge_chebyshev_092 harg
    have hlog_le : log (exp (exp z) / m) ≤ exp z := by
      calc log (exp (exp z) / m) ≤ log (exp (exp z)) :=
            Real.log_le_log (by positivity) (div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr hU.1))
        _ = exp z := Real.log_exp _
    have hlog_pos : 0 < log (exp (exp z) / m) := Real.log_pos (by linarith)
    calc (0.92 : ℝ) * (exp (exp z) / m) / exp z
        ≤ 0.92 * (exp (exp z) / m) / log (exp (exp z) / m) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
      _ ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ) := hpi

/-- Effective-PNT recursion on `[40, ∞)`: `IG (log (z - 1/2)) ≤ G z`. -/
theorem G_ge_IG {z : ℝ} (hz : 40 ≤ z) :
    IG (log (z - 1 / 2)) ≤ G z := by
  have hz' : exp 1 + 1 / 2 ≤ z := by linarith [Real.exp_one_lt_d9]
  simpa using G_ge_c0_IG (c₀ := 1) (by norm_num) hz'
    (by
      have hb := boundary_ineq_65 (by linarith : 6.5 ≤ z)
      calc exp (1.38 * exp (z - 1 / 2) + 97)
          ≤ exp (exp z - z) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 * exp (exp z) / exp z := by rw [Real.exp_sub, one_mul])
    (by
      intro m hm
      have hU := (Finset.mem_filter.mp hm).2
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hU.1
      have hm_le : (m : ℝ) ≤ exp (z - 1 / 2) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 : (m : ℝ) ≤ ⌊exp (z - 1 / 2)⌋₊).trans
          (Nat.floor_le (Real.exp_pos _).le)
      have harg : exp ((10 : ℝ) ^ 16 + 2) ≤ exp (exp z) / m := by
        have hexp40 : (2 : ℝ) * ((10 : ℝ) ^ 16 + 2) ≤ exp 40 := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 40
          rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
        have hsub : (10 : ℝ) ^ 16 + 2 ≤ exp z - z + 1 / 2 := by
          have h1 : z ≤ 0.5 * exp z := by
            have h2 := Real.add_one_le_exp (z - 40)
            have h3 : exp z = exp 40 * exp (z - 40) := by rw [← Real.exp_add]; congr 1; ring
            nlinarith
          have h4 : exp 40 ≤ exp z := Real.exp_le_exp.mpr hz
          linarith
        calc exp ((10 : ℝ) ^ 16 + 2) ≤ exp (exp z - z + 1 / 2) := Real.exp_le_exp.mpr hsub
          _ = exp (exp z) / exp (z - 1 / 2) := by rw [← Real.exp_sub]; congr 1; ring
          _ ≤ exp (exp z) / m := by gcongr
      have hpi := pi_ge_div_log_explicit harg
      have hlog_le : log (exp (exp z) / m) ≤ exp z := by
        calc log (exp (exp z) / m) ≤ log (exp (exp z)) :=
              Real.log_le_log (by positivity) (div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr hU.1))
          _ = exp z := Real.log_exp _
      have hlog_pos : 0 < log (exp (exp z) / m) :=
        Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 16 + 2)]) harg)
      calc 1 * (exp (exp z) / m) / exp z
          ≤ (exp (exp z) / m) / log (exp (exp z) / m) := by
            rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
        _ ≤ (Nat.primeCounting ⌊exp (exp z) / m⌋₊ : ℝ) := hpi)

/-! ## Section 3b: Exact Small-`x` Certificates on `[15.15, 12497]` -/

private lemma log_nat_ge_of_pow2 {n k : ℕ} {t b : ℝ}
    (hk : (2 : ℝ) ^ k < (n : ℝ)) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (ht_eq : t = ((n : ℝ) - (2 : ℝ) ^ k) / ((n : ℝ) + (2 : ℝ) ^ k))
    (hb : b ≤ (k : ℝ) * 0.69314718 + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)) :
    b ≤ log (n : ℝ) := by
  have hrat : (1 + t) / (1 - t) = (n : ℝ) / (2 : ℝ) ^ k := by
    rw [ht_eq]
    have hpos : (n : ℝ) + (2 : ℝ) ^ k ≠ 0 := (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k] : 0 < (n : ℝ) + (2 : ℝ) ^ k).ne'
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  have hlb := (log_one_add_div_one_sub_bounds ht0 ht1).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hk.le
  rw [hrat, Real.log_div hn_pos.ne' (by positivity), Real.log_pow] at hlb
  have hlog2 := Real.log_two_gt_d9
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma getD_append_left {A B : List ℕ} {i : ℕ} (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {A B : List ℕ} {i : ℕ} (hi : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma pChunk_lengths :
    pChunk0.length = 100 ∧ pChunk1.length = 100 ∧ pChunk2.length = 100 ∧ pChunk3.length = 100 ∧
    pChunk4.length = 100 ∧ pChunk5.length = 100 ∧ pChunk6.length = 100 ∧ pChunk7.length = 100 ∧
    pChunk8.length = 100 ∧ pChunk9.length = 100 ∧ pChunk10.length = 100 ∧ pChunk11.length = 100 ∧
    pChunk12.length = 100 ∧ pChunk13.length = 100 ∧ pChunk14.length = 92 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

private lemma allPrimes15_getD_c0 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (0 + off) 0 = pChunk0.getD off 0 := by
  have ⟨h0,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := pChunk_lengths
  rw [zero_add]
  unfold allPrimes15; simp only [List.append_assoc]
  exact getD_append_left (by omega)

private lemma allPrimes15_getD_c1 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (100 + off) 0 = pChunk1.getD off 0 := by
  have ⟨h0, h1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0).length = 100 := by simp only [h0]
  have hre : allPrimes15 = (pChunk0) ++ (pChunk1 ++ (pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c2 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (200 + off) 0 = pChunk2.getD off 0 := by
  have ⟨h0, h1, h2, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1).length = 200 := by simp only [List.length_append, h0, h1]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1) ++ (pChunk2 ++ (pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c3 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (300 + off) 0 = pChunk3.getD off 0 := by
  have ⟨h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2).length = 300 := by simp only [List.length_append, h0, h1, h2]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2) ++ (pChunk3 ++ (pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c4 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (400 + off) 0 = pChunk4.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, _, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3).length = 400 := by simp only [List.length_append, h0, h1, h2, h3]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3) ++ (pChunk4 ++ (pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c5 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (500 + off) 0 = pChunk5.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, _, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4).length = 500 := by simp only [List.length_append, h0, h1, h2, h3, h4]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4) ++ (pChunk5 ++ (pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c6 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (600 + off) 0 = pChunk6.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5).length = 600 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5) ++ (pChunk6 ++ (pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c7 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (700 + off) 0 = pChunk7.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6).length = 700 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6) ++ (pChunk7 ++ (pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c8 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (800 + off) 0 = pChunk8.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7).length = 800 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7) ++ (pChunk8 ++ (pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c9 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (900 + off) 0 = pChunk9.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8).length = 900 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8) ++ (pChunk9 ++ (pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c10 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (1000 + off) 0 = pChunk10.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9).length = 1000 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9) ++ (pChunk10 ++ (pChunk11 ++ pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c11 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (1100 + off) 0 = pChunk11.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10).length = 1100 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10) ++ (pChunk11 ++ (pChunk12 ++ pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c12 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (1200 + off) 0 = pChunk12.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11).length = 1200 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11) ++ (pChunk12 ++ (pChunk13 ++ pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c13 (off : ℕ) (hoff : off < 100) :
    allPrimes15.getD (1300 + off) 0 = pChunk13.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12).length = 1300 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12) ++ (pChunk13 ++ (pChunk14)) := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left, getD_append_left (by omega)]

private lemma allPrimes15_getD_c14 (off : ℕ) (_hoff : off < 92) :
    allPrimes15.getD (1400 + off) 0 = pChunk14.getD off 0 := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩ := pChunk_lengths
  have hl : (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13).length = 1400 := by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  have hre : allPrimes15 = (pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4 ++ pChunk5 ++ pChunk6 ++ pChunk7 ++ pChunk8 ++ pChunk9 ++ pChunk10 ++ pChunk11 ++ pChunk12 ++ pChunk13) ++ pChunk14 := by
    unfold allPrimes15; simp only [List.append_assoc]
  rw [hre, getD_append_right (by omega), hl, Nat.add_sub_cancel_left]

private lemma pi_ge_of_chunk0 (off n : ℕ) (hoff : off < 100) (hval : pChunk0.getD off 0 ≤ n) :
    0 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (0 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[0 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk0.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 0 + off + 1 - 1 = 0 + off by omega]
    exact allPrimes15_getD_c0 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk1 (off n : ℕ) (hoff : off < 100) (hval : pChunk1.getD off 0 ≤ n) :
    100 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (100 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[100 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk1.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 100 + off + 1 - 1 = 100 + off by omega]
    exact allPrimes15_getD_c1 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk2 (off n : ℕ) (hoff : off < 100) (hval : pChunk2.getD off 0 ≤ n) :
    200 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (200 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[200 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk2.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 200 + off + 1 - 1 = 200 + off by omega]
    exact allPrimes15_getD_c2 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk3 (off n : ℕ) (hoff : off < 100) (hval : pChunk3.getD off 0 ≤ n) :
    300 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (300 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[300 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk3.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 300 + off + 1 - 1 = 300 + off by omega]
    exact allPrimes15_getD_c3 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk4 (off n : ℕ) (hoff : off < 100) (hval : pChunk4.getD off 0 ≤ n) :
    400 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (400 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[400 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk4.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 400 + off + 1 - 1 = 400 + off by omega]
    exact allPrimes15_getD_c4 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk5 (off n : ℕ) (hoff : off < 100) (hval : pChunk5.getD off 0 ≤ n) :
    500 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (500 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[500 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk5.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 500 + off + 1 - 1 = 500 + off by omega]
    exact allPrimes15_getD_c5 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk6 (off n : ℕ) (hoff : off < 100) (hval : pChunk6.getD off 0 ≤ n) :
    600 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (600 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[600 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk6.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 600 + off + 1 - 1 = 600 + off by omega]
    exact allPrimes15_getD_c6 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk7 (off n : ℕ) (hoff : off < 100) (hval : pChunk7.getD off 0 ≤ n) :
    700 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (700 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[700 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk7.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 700 + off + 1 - 1 = 700 + off by omega]
    exact allPrimes15_getD_c7 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk8 (off n : ℕ) (hoff : off < 100) (hval : pChunk8.getD off 0 ≤ n) :
    800 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (800 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[800 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk8.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 800 + off + 1 - 1 = 800 + off by omega]
    exact allPrimes15_getD_c8 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk9 (off n : ℕ) (hoff : off < 100) (hval : pChunk9.getD off 0 ≤ n) :
    900 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (900 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[900 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk9.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 900 + off + 1 - 1 = 900 + off by omega]
    exact allPrimes15_getD_c9 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk10 (off n : ℕ) (hoff : off < 100) (hval : pChunk10.getD off 0 ≤ n) :
    1000 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1000 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1000 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk10.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1000 + off + 1 - 1 = 1000 + off by omega]
    exact allPrimes15_getD_c10 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk11 (off n : ℕ) (hoff : off < 100) (hval : pChunk11.getD off 0 ≤ n) :
    1100 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1100 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1100 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk11.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1100 + off + 1 - 1 = 1100 + off by omega]
    exact allPrimes15_getD_c11 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk12 (off n : ℕ) (hoff : off < 100) (hval : pChunk12.getD off 0 ≤ n) :
    1200 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1200 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1200 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk12.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1200 + off + 1 - 1 = 1200 + off by omega]
    exact allPrimes15_getD_c12 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk13 (off n : ℕ) (hoff : off < 100) (hval : pChunk13.getD off 0 ≤ n) :
    1300 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1300 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1300 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk13.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1300 + off + 1 - 1 = 1300 + off by omega]
    exact allPrimes15_getD_c13 off hoff
  exact (le_of_eq hidx).trans hval

private lemma pi_ge_of_chunk14 (off n : ℕ) (hoff : off < 92) (hval : pChunk14.getD off 0 ≤ n) :
    1400 + off + 1 ≤ Nat.primeCounting n := by
  refine pi_ge_of_cert n (1400 + off + 1) (by omega) (by omega) ?_
  have hidx : allPrimes15[1400 + off + 1 - 1]'(by rw [allPrimes15_length]; omega) = pChunk14.getD off 0 := by
    rw [List.getElem_eq_getD 0, show 1400 + off + 1 - 1 = 1400 + off by omega]
    exact allPrimes15_getD_c14 off hoff
  exact (le_of_eq hidx).trans hval

private lemma G_eq_log_div_mul (z : ℝ) : G z = log (exp (exp z)) / exp (exp z) * (UCard (exp (exp z)) : ℝ) := by
  unfold G; rw [Real.log_exp]

private lemma G_ge_2_of_U100_seg {lo hi cnt : ℕ} {b z : ℝ}
    (hlo_pos : 1 ≤ lo) (hhi_pos : 1 ≤ hi)
    (hcnt : cnt ≤ (U100List.filter (fun m : ℕ => decide (m ≤ lo))).length)
    (hblog : b ≤ log (lo : ℝ))
    (hnum : 2 * (hi : ℝ) ≤ (cnt : ℝ) * b)
    (hlo : (lo : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ (hi : ℝ)) :
    (2 : ℝ) ≤ G z := by
  rw [G_eq_log_div_mul]
  set x := exp (exp z)
  have hx_pos : 0 < x := by positivity
  have hU_ge : (cnt : ℝ) ≤ (UCard x : ℝ) := by
    have h1 : (U100List.filter (fun (m : ℕ) => decide (m ≤ lo))).length ≤
        (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))).length := by
      have hsub : ∀ (l : List ℕ), (l.filter fun (m : ℕ) => decide (m ≤ lo)).length ≤
          (l.filter fun (m : ℕ) => decide ((m : ℝ) ≤ x)).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          by_cases ha : a ≤ lo
          · have ha' : (a : ℝ) ≤ x := (by exact_mod_cast ha : (a : ℝ) ≤ lo).trans hlo
            simp [ha, ha']
            exact ih
          · by_cases ha' : (a : ℝ) ≤ x
            · simp [ha, ha']; exact ih.trans (Nat.le_succ _)
            · simp [ha, ha']; exact ih
      exact hsub U100List
    exact_mod_cast (hcnt.trans (h1.trans (U100_count_le_UCard x)))
  have hhi_rpos : (0 : ℝ) < hi := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hhi_pos)
  have hlog_ge : b ≤ log x := hblog.trans (Real.log_le_log (by exact_mod_cast hlo_pos) hlo)
  have hcnt_pos : (0 : ℝ) < cnt := by
    by_contra h; push Not at h
    have hz : (cnt : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hnum
    linarith [hhi_rpos]
  have hb_nn : 0 ≤ b := by nlinarith [hhi_rpos]
  rw [show log x / x * (UCard x : ℝ) = (log x * (UCard x : ℝ)) / x by ring, le_div_iff₀ hx_pos]
  have hprod : (cnt : ℝ) * b ≤ (UCard x : ℝ) * log x := mul_le_mul hU_ge hlog_ge hb_nn (Nat.cast_nonneg _)
  linarith

private lemma G_ge_2_of_u4 {lo hi u : ℕ} {b z : ℝ}
    (hlo_pos : 1 ≤ lo) (hhi_pos : 1 ≤ hi)
    (hu : u ≤ UCard (lo : ℝ))
    (hblog : b ≤ log (lo : ℝ))
    (hnum : 2 * (hi : ℝ) ≤ (u : ℝ) * b)
    (hlo : (lo : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ (hi : ℝ)) :
    (2 : ℝ) ≤ G z := by
  rw [G_eq_log_div_mul]
  set x := exp (exp z)
  have hx_pos : 0 < x := by positivity
  have hU_ge : (u : ℝ) ≤ (UCard x : ℝ) := by
    exact_mod_cast hu.trans (UCard_mono hlo)
  have hhi_rpos : (0 : ℝ) < hi := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hhi_pos)
  have hlog_ge : b ≤ log x := hblog.trans (Real.log_le_log (by exact_mod_cast hlo_pos) hlo)
  have hu_pos : (0 : ℝ) < u := by
    by_contra h; push Not at h
    have hz : (u : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hnum
    linarith [hhi_rpos]
  have hb_nn : 0 ≤ b := by nlinarith [hhi_rpos]
  rw [show log x / x * (UCard x : ℝ) = (log x * (UCard x : ℝ)) / x by ring, le_div_iff₀ hx_pos]
  have hprod : (u : ℝ) * b ≤ (UCard x : ℝ) * log x := mul_le_mul hU_ge hlog_ge hb_nn (Nat.cast_nonneg _)
  linarith

private def smallPrimes137 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma prime_le_137_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 137) : p ∈ smallPrimes137 := by
  have hcheck : (List.range 138).all (fun n =>
      decide (n < 2 ∨ n ∈ smallPrimes137 ∨ (n ≠ 2 ∧ n % 2 = 0) ∨ (n ≠ 3 ∧ n % 3 = 0) ∨
              (n ≠ 5 ∧ n % 5 = 0) ∨ (n ≠ 7 ∧ n % 7 = 0) ∨ (n ≠ 11 ∧ n % 11 = 0))) = true := by decide
  have hm := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hm
  rcases hm with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd hp.two_le (by omega)
  · exact h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h2)) (by omega)

private lemma pi_le_of_137 (n k : ℕ) (hn : n ≤ 137)
    (hk : (smallPrimes137.filter (· ≤ n)).length ≤ k) : Nat.primeCounting n ≤ k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ (smallPrimes137.filter (· ≤ n)).toFinset := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_137_mem p hpr (hpn.trans hn), by simpa using hpn⟩)
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hk

private lemma pi_gVal_1 : Nat.primeCounting (gVal 1) ≤ 0 := by rw [gVal_one]; exact pi_le_of_137 1 0 (by omega) (by decide)
private lemma pi_gVal_2 : Nat.primeCounting (gVal 2) ≤ 2 := by rw [gVal_two]; exact pi_le_of_137 3 2 (by omega) (by decide)
private lemma pi_gVal_3 : Nat.primeCounting (gVal 3) ≤ 5 := by rw [gVal_three]; exact pi_le_of_137 11 5 (by omega) (by decide)
private lemma pi_gVal_4 : Nat.primeCounting (gVal 4) ≤ 9 := by rw [gVal_four]; exact pi_le_of_137 25 9 (by omega) (by decide)
private lemma pi_gVal_5 : Nat.primeCounting (gVal 5) ≤ 33 := by rw [gVal_five]; exact pi_le_of_137 137 33 (by omega) (by decide)

private lemma mem_U_of_16 (m : ℕ) (hm : m ∈ ([1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16] : List ℕ)) : inU m :=
  U100List_subset_U m (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

private lemma u4_le_UCard (lo c1 c2 c3 c4 u : ℕ) (hlo : 1 ≤ lo)
    (h1 : c1 ≤ Nat.primeCounting (lo / 1)) (h2 : c2 ≤ Nat.primeCounting (lo / 2))
    (h3 : c3 ≤ Nat.primeCounting (lo / 3)) (h4 : c4 ≤ Nat.primeCounting (lo / 4))
    (hu : u + 16 ≤ c1 + c2 + c3 + c4) : u ≤ UCard (lo : ℝ) := by
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4} : Finset ℕ)) (x := (lo : ℝ))
    (by exact_mod_cast hlo) (fun m hm => mem_U_of_16 m (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> decide))
  have hfl : ∀ m : ℕ, ⌊(lo : ℝ) / (m : ℝ)⌋₊ = lo / m := fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      exact_mod_cast Nat.div_mul_le_self lo m
    · rw [div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      have : lo < (lo / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := lo) (Nat.pos_of_ne_zero hm0); nlinarith
      exact_mod_cast this
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3,4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hfl] at hS
  have hc1 : (c1 : ℝ) ≤ Nat.primeCounting (lo / 1) := by exact_mod_cast h1
  have hc2 : (c2 : ℝ) ≤ Nat.primeCounting (lo / 2) := by exact_mod_cast h2
  have hc3 : (c3 : ℝ) ≤ Nat.primeCounting (lo / 3) := by exact_mod_cast h3
  have hc4 : (c4 : ℝ) ≤ Nat.primeCounting (lo / 4) := by exact_mod_cast h4
  have hg1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have hg2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have hg3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have hg4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have hur : (u : ℝ) + 16 ≤ (c1 : ℝ) + c2 + c3 + c4 := by exact_mod_cast hu
  exact_mod_cast (by linarith : (u : ℝ) ≤ (UCard (lo : ℝ) : ℝ))

private lemma u5_le_UCard (lo c1 c2 c3 c4 c5 u : ℕ) (hlo : 1 ≤ lo)
    (h1 : c1 ≤ Nat.primeCounting (lo / 1)) (h2 : c2 ≤ Nat.primeCounting (lo / 2))
    (h3 : c3 ≤ Nat.primeCounting (lo / 3)) (h4 : c4 ≤ Nat.primeCounting (lo / 4))
    (h5 : c5 ≤ Nat.primeCounting (lo / 5))
    (hu : u + 49 ≤ c1 + c2 + c3 + c4 + c5) : u ≤ UCard (lo : ℝ) := by
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5} : Finset ℕ)) (x := (lo : ℝ))
    (by exact_mod_cast hlo) (fun m hm => mem_U_of_16 m (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide))
  have hfl : ∀ m : ℕ, ⌊(lo : ℝ) / (m : ℝ)⌋₊ = lo / m := fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      exact_mod_cast Nat.div_mul_le_self lo m
    · rw [div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm0)]
      have : lo < (lo / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := lo) (Nat.pos_of_ne_zero hm0); nlinarith
      exact_mod_cast this
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3,4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, hfl] at hS
  have hc1 : (c1 : ℝ) ≤ Nat.primeCounting (lo / 1) := by exact_mod_cast h1
  have hc2 : (c2 : ℝ) ≤ Nat.primeCounting (lo / 2) := by exact_mod_cast h2
  have hc3 : (c3 : ℝ) ≤ Nat.primeCounting (lo / 3) := by exact_mod_cast h3
  have hc4 : (c4 : ℝ) ≤ Nat.primeCounting (lo / 4) := by exact_mod_cast h4
  have hc5 : (c5 : ℝ) ≤ Nat.primeCounting (lo / 5) := by exact_mod_cast h5
  have hg1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have hg2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have hg3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have hg4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have hg5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
  have hur : (u : ℝ) + 49 ≤ (c1 : ℝ) + c2 + c3 + c4 + c5 := by exact_mod_cast hu
  exact_mod_cast (by linarith : (u : ℝ) ≤ (UCard (lo : ℝ) : ℝ))

private lemma exp_exp_one_ge_1515 : (15.15 : ℝ) ≤ exp (exp 1) := by
  have h1 : (15.15 : ℝ) = 16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) := by norm_num
  have h2 := (log_one_add_div_one_sub_bounds (t := (17 : ℝ) / 623) (by norm_num) (by norm_num)).1
  have hneg : log ((1 - (17 : ℝ) / 623) / (1 + 17 / 623)) = -log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
    rw [← Real.log_inv, inv_div]
  have hlog : log (15.15 : ℝ) ≤ exp 1 := by
    calc log (15.15 : ℝ) = log (16 * ((1 - (17 : ℝ) / 623) / (1 + 17 / 623))) := by rw [h1]
      _ = 4 * log 2 - log ((1 + (17 : ℝ) / 623) / (1 - 17 / 623)) := by
          rw [Real.log_mul (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, hneg]
          norm_num; ring
      _ ≤ 4 * 0.6931472 - 2 * (17 / 623 + (17 / 623) ^ 3 / 3) := by linarith [Real.log_two_lt_d9]
      _ ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (Real.log_le_iff_le_exp (by norm_num)).mp hlog

private lemma G_ge_2_of_15_to_132 {z : ℝ} (hz1 : 1 ≤ z) (hx2 : exp (exp z) ≤ 132) : (2 : ℝ) ≤ G z := by
  set x := exp (exp z)
  have h15 : (15 : ℝ) ≤ x := le_trans (by norm_num) (exp_exp_one_ge_1515.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hz1)))
  by_cases hm16 : x ≤ 16
  · exact G_ge_2_of_U100_seg (lo := 15) (hi := 16) (cnt := 12) (b := 2.6667) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 15) (k := 3) (t := (7 : ℝ) / 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h15 hm16
  have h16 : (16 : ℝ) ≤ x := le_of_not_ge hm16
  by_cases hm18 : x ≤ 18
  · exact G_ge_2_of_U100_seg (lo := 16) (hi := 18) (cnt := 13) (b := 2.7693) (by norm_num) (by norm_num) (by decide) (by rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by norm_num) h16 hm18
  have h18 : (18 : ℝ) ≤ x := le_of_not_ge hm18
  by_cases hm20 : x ≤ 20
  · exact G_ge_2_of_U100_seg (lo := 18) (hi := 20) (cnt := 14) (b := 2.8572) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 18) (k := 4) (t := (2 : ℝ) / 34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h18 hm20
  have h20 : (20 : ℝ) ≤ x := le_of_not_ge hm20
  by_cases hm22 : x ≤ 22
  · exact G_ge_2_of_U100_seg (lo := 20) (hi := 22) (cnt := 15) (b := 2.9334) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 20) (k := 4) (t := (4 : ℝ) / 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h20 hm22
  have h22 : (22 : ℝ) ≤ x := le_of_not_ge hm22
  by_cases hm24 : x ≤ 24
  · exact G_ge_2_of_U100_seg (lo := 22) (hi := 24) (cnt := 16) (b := 3.0000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 22) (k := 4) (t := (6 : ℝ) / 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h22 hm24
  have h24 : (24 : ℝ) ≤ x := le_of_not_ge hm24
  by_cases hm27 : x ≤ 27
  · exact G_ge_2_of_U100_seg (lo := 24) (hi := 27) (cnt := 17) (b := 3.1765) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 24) (k := 4) (t := (8 : ℝ) / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h24 hm27
  have h27 : (27 : ℝ) ≤ x := le_of_not_ge hm27
  by_cases hm32 : x ≤ 32
  · exact G_ge_2_of_U100_seg (lo := 27) (hi := 32) (cnt := 20) (b := 3.2000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 27) (k := 4) (t := (11 : ℝ) / 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h27 hm32
  have h32 : (32 : ℝ) ≤ x := le_of_not_ge hm32
  by_cases hm39 : x ≤ 39
  · exact G_ge_2_of_U100_seg (lo := 32) (hi := 39) (cnt := 23) (b := 3.3914) (by norm_num) (by norm_num) (by decide) (by rw [show ((32 : ℕ) : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by norm_num) h32 hm39
  have h39 : (39 : ℝ) ≤ x := le_of_not_ge hm39
  by_cases hm49 : x ≤ 49
  · exact G_ge_2_of_U100_seg (lo := 39) (hi := 49) (cnt := 27) (b := 3.6297) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 39) (k := 5) (t := (7 : ℝ) / 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h39 hm49
  have h49 : (49 : ℝ) ≤ x := le_of_not_ge hm49
  by_cases hm62 : x ≤ 62
  · exact G_ge_2_of_U100_seg (lo := 49) (hi := 62) (cnt := 32) (b := 3.8750) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 49) (k := 5) (t := (17 : ℝ) / 81) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h49 hm62
  have h62 : (62 : ℝ) ≤ x := le_of_not_ge hm62
  by_cases hm82 : x ≤ 82
  · exact G_ge_2_of_U100_seg (lo := 62) (hi := 82) (cnt := 40) (b := 4.1000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 62) (k := 5) (t := (30 : ℝ) / 94) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h62 hm82
  have h82 : (82 : ℝ) ≤ x := le_of_not_ge hm82
  by_cases hm98 : x ≤ 98
  · exact G_ge_2_of_U100_seg (lo := 82) (hi := 98) (cnt := 49) (b := 4.0000) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 82) (k := 6) (t := (18 : ℝ) / 146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h82 hm98
  have h98 : (98 : ℝ) ≤ x := le_of_not_ge hm98
  exact G_ge_2_of_U100_seg (lo := 98) (hi := 132) (cnt := 58) (b := 4.5518) (by norm_num) (by norm_num) (by decide) (log_nat_ge_of_pow2 (n := 98) (k := 6) (t := (34 : ℝ) / 162) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h98 hx2

private lemma G_ge_2_of_132_to_12497 {z : ℝ} (h132 : (132 : ℝ) ≤ exp (exp z)) (hx2 : exp (exp z) ≤ 12497) :
    (2 : ℝ) ≤ G z := by
  set x := exp (exp z)
  by_cases hm144 : x ≤ 144
  · exact G_ge_2_of_u4 (lo := 132) (hi := 144) (u := 59) (b := 4.8814) (by norm_num) (by norm_num) (u4_le_UCard 132 32 18 14 11 59 (by norm_num) (show 32 ≤ Nat.primeCounting (132 / 1) by exact pi_ge_of_chunk0 31 (132 / 1) (by decide) (by decide)) (show 18 ≤ Nat.primeCounting (132 / 2) by exact pi_ge_of_chunk0 17 (132 / 2) (by decide) (by decide)) (show 14 ≤ Nat.primeCounting (132 / 3) by exact pi_ge_of_chunk0 13 (132 / 3) (by decide) (by decide)) (show 11 ≤ Nat.primeCounting (132 / 4) by exact pi_ge_of_chunk0 10 (132 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 132) (k := 7) (t := (4 : ℝ) / 260) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h132 hm144
  have h144 : (144 : ℝ) ≤ x := le_of_not_ge hm144
  by_cases hm159 : x ≤ 159
  · exact G_ge_2_of_u4 (lo := 144) (hi := 159) (u := 64) (b := 4.9688) (by norm_num) (by norm_num) (u4_le_UCard 144 34 20 15 11 64 (by norm_num) (show 34 ≤ Nat.primeCounting (144 / 1) by exact pi_ge_of_chunk0 33 (144 / 1) (by decide) (by decide)) (show 20 ≤ Nat.primeCounting (144 / 2) by exact pi_ge_of_chunk0 19 (144 / 2) (by decide) (by decide)) (show 15 ≤ Nat.primeCounting (144 / 3) by exact pi_ge_of_chunk0 14 (144 / 3) (by decide) (by decide)) (show 11 ≤ Nat.primeCounting (144 / 4) by exact pi_ge_of_chunk0 10 (144 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 144) (k := 7) (t := (16 : ℝ) / 272) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h144 hm159
  have h159 : (159 : ℝ) ≤ x := le_of_not_ge hm159
  by_cases hm179 : x ≤ 179
  · exact G_ge_2_of_u4 (lo := 159) (hi := 179) (u := 71) (b := 5.0423) (by norm_num) (by norm_num) (u4_le_UCard 159 37 22 16 12 71 (by norm_num) (show 37 ≤ Nat.primeCounting (159 / 1) by exact pi_ge_of_chunk0 36 (159 / 1) (by decide) (by decide)) (show 22 ≤ Nat.primeCounting (159 / 2) by exact pi_ge_of_chunk0 21 (159 / 2) (by decide) (by decide)) (show 16 ≤ Nat.primeCounting (159 / 3) by exact pi_ge_of_chunk0 15 (159 / 3) (by decide) (by decide)) (show 12 ≤ Nat.primeCounting (159 / 4) by exact pi_ge_of_chunk0 11 (159 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 159) (k := 7) (t := (31 : ℝ) / 287) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h159 hm179
  have h179 : (179 : ℝ) ≤ x := le_of_not_ge hm179
  by_cases hm207 : x ≤ 207
  · exact G_ge_2_of_u4 (lo := 179) (hi := 207) (u := 80) (b := 5.1750) (by norm_num) (by norm_num) (u4_le_UCard 179 41 24 17 14 80 (by norm_num) (show 41 ≤ Nat.primeCounting (179 / 1) by exact pi_ge_of_chunk0 40 (179 / 1) (by decide) (by decide)) (show 24 ≤ Nat.primeCounting (179 / 2) by exact pi_ge_of_chunk0 23 (179 / 2) (by decide) (by decide)) (show 17 ≤ Nat.primeCounting (179 / 3) by exact pi_ge_of_chunk0 16 (179 / 3) (by decide) (by decide)) (show 14 ≤ Nat.primeCounting (179 / 4) by exact pi_ge_of_chunk0 13 (179 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 179) (k := 7) (t := (51 : ℝ) / 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h179 hm207
  have h207 : (207 : ℝ) ≤ x := le_of_not_ge hm207
  by_cases hm242 : x ≤ 242
  · exact G_ge_2_of_u4 (lo := 207) (hi := 242) (u := 91) (b := 5.3187) (by norm_num) (by norm_num) (u4_le_UCard 207 46 27 19 15 91 (by norm_num) (show 46 ≤ Nat.primeCounting (207 / 1) by exact pi_ge_of_chunk0 45 (207 / 1) (by decide) (by decide)) (show 27 ≤ Nat.primeCounting (207 / 2) by exact pi_ge_of_chunk0 26 (207 / 2) (by decide) (by decide)) (show 19 ≤ Nat.primeCounting (207 / 3) by exact pi_ge_of_chunk0 18 (207 / 3) (by decide) (by decide)) (show 15 ≤ Nat.primeCounting (207 / 4) by exact pi_ge_of_chunk0 14 (207 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 207) (k := 7) (t := (79 : ℝ) / 335) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h207 hm242
  have h242 : (242 : ℝ) ≤ x := le_of_not_ge hm242
  by_cases hm290 : x ≤ 290
  · exact G_ge_2_of_u4 (lo := 242) (hi := 290) (u := 106) (b := 5.4717) (by norm_num) (by norm_num) (u4_le_UCard 242 53 30 22 17 106 (by norm_num) (show 53 ≤ Nat.primeCounting (242 / 1) by exact pi_ge_of_chunk0 52 (242 / 1) (by decide) (by decide)) (show 30 ≤ Nat.primeCounting (242 / 2) by exact pi_ge_of_chunk0 29 (242 / 2) (by decide) (by decide)) (show 22 ≤ Nat.primeCounting (242 / 3) by exact pi_ge_of_chunk0 21 (242 / 3) (by decide) (by decide)) (show 17 ≤ Nat.primeCounting (242 / 4) by exact pi_ge_of_chunk0 16 (242 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 242) (k := 7) (t := (114 : ℝ) / 370) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h242 hm290
  have h290 : (290 : ℝ) ≤ x := le_of_not_ge hm290
  by_cases hm348 : x ≤ 348
  · exact G_ge_2_of_u4 (lo := 290) (hi := 348) (u := 123) (b := 5.6586) (by norm_num) (by norm_num) (u4_le_UCard 290 61 34 24 20 123 (by norm_num) (show 61 ≤ Nat.primeCounting (290 / 1) by exact pi_ge_of_chunk0 60 (290 / 1) (by decide) (by decide)) (show 34 ≤ Nat.primeCounting (290 / 2) by exact pi_ge_of_chunk0 33 (290 / 2) (by decide) (by decide)) (show 24 ≤ Nat.primeCounting (290 / 3) by exact pi_ge_of_chunk0 23 (290 / 3) (by decide) (by decide)) (show 20 ≤ Nat.primeCounting (290 / 4) by exact pi_ge_of_chunk0 19 (290 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 290) (k := 8) (t := (34 : ℝ) / 546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h290 hm348
  have h348 : (348 : ℝ) ≤ x := le_of_not_ge hm348
  by_cases hm427 : x ≤ 427
  · exact G_ge_2_of_u4 (lo := 348) (hi := 427) (u := 146) (b := 5.8494) (by norm_num) (by norm_num) (u4_le_UCard 348 69 40 30 23 146 (by norm_num) (show 69 ≤ Nat.primeCounting (348 / 1) by exact pi_ge_of_chunk0 68 (348 / 1) (by decide) (by decide)) (show 40 ≤ Nat.primeCounting (348 / 2) by exact pi_ge_of_chunk0 39 (348 / 2) (by decide) (by decide)) (show 30 ≤ Nat.primeCounting (348 / 3) by exact pi_ge_of_chunk0 29 (348 / 3) (by decide) (by decide)) (show 23 ≤ Nat.primeCounting (348 / 4) by exact pi_ge_of_chunk0 22 (348 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 348) (k := 8) (t := (92 : ℝ) / 604) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h348 hm427
  have h427 : (427 : ℝ) ≤ x := le_of_not_ge hm427
  by_cases hm526 : x ≤ 526
  · exact G_ge_2_of_u4 (lo := 427) (hi := 526) (u := 174) (b := 6.0460) (by norm_num) (by norm_num) (u4_le_UCard 427 82 47 34 27 174 (by norm_num) (show 82 ≤ Nat.primeCounting (427 / 1) by exact pi_ge_of_chunk0 81 (427 / 1) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (427 / 2) by exact pi_ge_of_chunk0 46 (427 / 2) (by decide) (by decide)) (show 34 ≤ Nat.primeCounting (427 / 3) by exact pi_ge_of_chunk0 33 (427 / 3) (by decide) (by decide)) (show 27 ≤ Nat.primeCounting (427 / 4) by exact pi_ge_of_chunk0 26 (427 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 427) (k := 8) (t := (171 : ℝ) / 683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h427 hm526
  have h526 : (526 : ℝ) ≤ x := le_of_not_ge hm526
  by_cases hm660 : x ≤ 660
  · exact G_ge_2_of_u4 (lo := 526) (hi := 660) (u := 211) (b := 6.2560) (by norm_num) (by norm_num) (u4_le_UCard 526 99 56 40 32 211 (by norm_num) (show 99 ≤ Nat.primeCounting (526 / 1) by exact pi_ge_of_chunk0 98 (526 / 1) (by decide) (by decide)) (show 56 ≤ Nat.primeCounting (526 / 2) by exact pi_ge_of_chunk0 55 (526 / 2) (by decide) (by decide)) (show 40 ≤ Nat.primeCounting (526 / 3) by exact pi_ge_of_chunk0 39 (526 / 3) (by decide) (by decide)) (show 32 ≤ Nat.primeCounting (526 / 4) by exact pi_ge_of_chunk0 31 (526 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 526) (k := 9) (t := (14 : ℝ) / 1038) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h526 hm660
  have h660 : (660 : ℝ) ≤ x := le_of_not_ge hm660
  by_cases hm827 : x ≤ 827
  · exact G_ge_2_of_u4 (lo := 660) (hi := 827) (u := 255) (b := 6.4863) (by norm_num) (by norm_num) (u4_le_UCard 660 120 66 47 38 255 (by norm_num) (show 120 ≤ Nat.primeCounting (660 / 1) by exact pi_ge_of_chunk1 19 (660 / 1) (by decide) (by decide)) (show 66 ≤ Nat.primeCounting (660 / 2) by exact pi_ge_of_chunk0 65 (660 / 2) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (660 / 3) by exact pi_ge_of_chunk0 46 (660 / 3) (by decide) (by decide)) (show 38 ≤ Nat.primeCounting (660 / 4) by exact pi_ge_of_chunk0 37 (660 / 4) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 660) (k := 9) (t := (148 : ℝ) / 1172) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h660 hm827
  have h827 : (827 : ℝ) ≤ x := le_of_not_ge hm827
  by_cases hm1064 : x ≤ 1064
  · exact G_ge_2_of_u4 (lo := 827) (hi := 1064) (u := 317) (b := 6.7130) (by norm_num) (by norm_num) (u5_le_UCard 827 144 80 58 46 38 317 (by norm_num) (show 144 ≤ Nat.primeCounting (827 / 1) by exact pi_ge_of_chunk1 43 (827 / 1) (by decide) (by decide)) (show 80 ≤ Nat.primeCounting (827 / 2) by exact pi_ge_of_chunk0 79 (827 / 2) (by decide) (by decide)) (show 58 ≤ Nat.primeCounting (827 / 3) by exact pi_ge_of_chunk0 57 (827 / 3) (by decide) (by decide)) (show 46 ≤ Nat.primeCounting (827 / 4) by exact pi_ge_of_chunk0 45 (827 / 4) (by decide) (by decide)) (show 38 ≤ Nat.primeCounting (827 / 5) by exact pi_ge_of_chunk0 37 (827 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 827) (k := 9) (t := (315 : ℝ) / 1339) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h827 hm1064
  have h1064 : (1064 : ℝ) ≤ x := le_of_not_ge hm1064
  by_cases hm1404 : x ≤ 1404
  · exact G_ge_2_of_u4 (lo := 1064) (hi := 1404) (u := 403) (b := 6.9678) (by norm_num) (by norm_num) (u5_le_UCard 1064 179 99 71 56 47 403 (by norm_num) (show 179 ≤ Nat.primeCounting (1064 / 1) by exact pi_ge_of_chunk1 78 (1064 / 1) (by decide) (by decide)) (show 99 ≤ Nat.primeCounting (1064 / 2) by exact pi_ge_of_chunk0 98 (1064 / 2) (by decide) (by decide)) (show 71 ≤ Nat.primeCounting (1064 / 3) by exact pi_ge_of_chunk0 70 (1064 / 3) (by decide) (by decide)) (show 56 ≤ Nat.primeCounting (1064 / 4) by exact pi_ge_of_chunk0 55 (1064 / 4) (by decide) (by decide)) (show 47 ≤ Nat.primeCounting (1064 / 5) by exact pi_ge_of_chunk0 46 (1064 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1064) (k := 10) (t := (40 : ℝ) / 2088) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1064 hm1404
  have h1404 : (1404 : ℝ) ≤ x := le_of_not_ge hm1404
  by_cases hm1880 : x ≤ 1880
  · exact G_ge_2_of_u4 (lo := 1404) (hi := 1880) (u := 519) (b := 7.2448) (by norm_num) (by norm_num) (u5_le_UCard 1404 222 126 91 70 59 519 (by norm_num) (show 222 ≤ Nat.primeCounting (1404 / 1) by exact pi_ge_of_chunk2 21 (1404 / 1) (by decide) (by decide)) (show 126 ≤ Nat.primeCounting (1404 / 2) by exact pi_ge_of_chunk1 25 (1404 / 2) (by decide) (by decide)) (show 91 ≤ Nat.primeCounting (1404 / 3) by exact pi_ge_of_chunk0 90 (1404 / 3) (by decide) (by decide)) (show 70 ≤ Nat.primeCounting (1404 / 4) by exact pi_ge_of_chunk0 69 (1404 / 4) (by decide) (by decide)) (show 59 ≤ Nat.primeCounting (1404 / 5) by exact pi_ge_of_chunk0 58 (1404 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1404) (k := 10) (t := (380 : ℝ) / 2428) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1404 hm1880
  have h1880 : (1880 : ℝ) ≤ x := le_of_not_ge hm1880
  by_cases hm2555 : x ≤ 2555
  · exact G_ge_2_of_u4 (lo := 1880) (hi := 2555) (u := 678) (b := 7.5369) (by norm_num) (by norm_num) (u5_le_UCard 1880 289 159 114 91 74 678 (by norm_num) (show 289 ≤ Nat.primeCounting (1880 / 1) by exact pi_ge_of_chunk2 88 (1880 / 1) (by decide) (by decide)) (show 159 ≤ Nat.primeCounting (1880 / 2) by exact pi_ge_of_chunk1 58 (1880 / 2) (by decide) (by decide)) (show 114 ≤ Nat.primeCounting (1880 / 3) by exact pi_ge_of_chunk1 13 (1880 / 3) (by decide) (by decide)) (show 91 ≤ Nat.primeCounting (1880 / 4) by exact pi_ge_of_chunk0 90 (1880 / 4) (by decide) (by decide)) (show 74 ≤ Nat.primeCounting (1880 / 5) by exact pi_ge_of_chunk0 73 (1880 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 1880) (k := 10) (t := (856 : ℝ) / 2904) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1880 hm2555
  have h2555 : (2555 : ℝ) ≤ x := le_of_not_ge hm2555
  by_cases hm3487 : x ≤ 3487
  · exact G_ge_2_of_u4 (lo := 2555) (hi := 3487) (u := 889) (b := 7.8448) (by norm_num) (by norm_num) (u5_le_UCard 2555 374 206 146 115 97 889 (by norm_num) (show 374 ≤ Nat.primeCounting (2555 / 1) by exact pi_ge_of_chunk3 73 (2555 / 1) (by decide) (by decide)) (show 206 ≤ Nat.primeCounting (2555 / 2) by exact pi_ge_of_chunk2 5 (2555 / 2) (by decide) (by decide)) (show 146 ≤ Nat.primeCounting (2555 / 3) by exact pi_ge_of_chunk1 45 (2555 / 3) (by decide) (by decide)) (show 115 ≤ Nat.primeCounting (2555 / 4) by exact pi_ge_of_chunk1 14 (2555 / 4) (by decide) (by decide)) (show 97 ≤ Nat.primeCounting (2555 / 5) by exact pi_ge_of_chunk0 96 (2555 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 2555) (k := 11) (t := (507 : ℝ) / 4603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h2555 hm3487
  have h3487 : (3487 : ℝ) ≤ x := le_of_not_ge hm3487
  by_cases hm4790 : x ≤ 4790
  · exact G_ge_2_of_u4 (lo := 3487) (hi := 4790) (u := 1175) (b := 8.1532) (by norm_num) (by norm_num) (u5_le_UCard 3487 487 271 191 150 125 1175 (by norm_num) (show 487 ≤ Nat.primeCounting (3487 / 1) by exact pi_ge_of_chunk4 86 (3487 / 1) (by decide) (by decide)) (show 271 ≤ Nat.primeCounting (3487 / 2) by exact pi_ge_of_chunk2 70 (3487 / 2) (by decide) (by decide)) (show 191 ≤ Nat.primeCounting (3487 / 3) by exact pi_ge_of_chunk1 90 (3487 / 3) (by decide) (by decide)) (show 150 ≤ Nat.primeCounting (3487 / 4) by exact pi_ge_of_chunk1 49 (3487 / 4) (by decide) (by decide)) (show 125 ≤ Nat.primeCounting (3487 / 5) by exact pi_ge_of_chunk1 24 (3487 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 3487) (k := 11) (t := (1439 : ℝ) / 5535) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h3487 hm4790
  have h4790 : (4790 : ℝ) ≤ x := le_of_not_ge hm4790
  by_cases hm6605 : x ≤ 6605
  · exact G_ge_2_of_u4 (lo := 4790) (hi := 6605) (u := 1559) (b := 8.4734) (by norm_num) (by norm_num) (u5_le_UCard 4790 644 356 250 196 162 1559 (by norm_num) (show 644 ≤ Nat.primeCounting (4790 / 1) by exact pi_ge_of_chunk6 43 (4790 / 1) (by decide) (by decide)) (show 356 ≤ Nat.primeCounting (4790 / 2) by exact pi_ge_of_chunk3 55 (4790 / 2) (by decide) (by decide)) (show 250 ≤ Nat.primeCounting (4790 / 3) by exact pi_ge_of_chunk2 49 (4790 / 3) (by decide) (by decide)) (show 196 ≤ Nat.primeCounting (4790 / 4) by exact pi_ge_of_chunk1 95 (4790 / 4) (by decide) (by decide)) (show 162 ≤ Nat.primeCounting (4790 / 5) by exact pi_ge_of_chunk1 61 (4790 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 4790) (k := 12) (t := (694 : ℝ) / 8886) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h4790 hm6605
  have h6605 : (6605 : ℝ) ≤ x := le_of_not_ge hm6605
  by_cases hm9100 : x ≤ 9100
  · exact G_ge_2_of_u4 (lo := 6605) (hi := 9100) (u := 2070) (b := 8.7923) (by norm_num) (by norm_num) (u5_le_UCard 6605 853 464 327 259 216 2070 (by norm_num) (show 853 ≤ Nat.primeCounting (6605 / 1) by exact pi_ge_of_chunk8 52 (6605 / 1) (by decide) (by decide)) (show 464 ≤ Nat.primeCounting (6605 / 2) by exact pi_ge_of_chunk4 63 (6605 / 2) (by decide) (by decide)) (show 327 ≤ Nat.primeCounting (6605 / 3) by exact pi_ge_of_chunk3 26 (6605 / 3) (by decide) (by decide)) (show 259 ≤ Nat.primeCounting (6605 / 4) by exact pi_ge_of_chunk2 58 (6605 / 4) (by decide) (by decide)) (show 216 ≤ Nat.primeCounting (6605 / 5) by exact pi_ge_of_chunk2 15 (6605 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 6605) (k := 12) (t := (2509 : ℝ) / 10701) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h6605 hm9100
  have h9100 : (9100 : ℝ) ≤ x := le_of_not_ge hm9100
  exact G_ge_2_of_u4 (lo := 9100) (hi := 12497) (u := 2748) (b := 9.0954) (by norm_num) (by norm_num) (u5_le_UCard 9100 1128 617 434 338 280 2748 (by norm_num) (show 1128 ≤ Nat.primeCounting (9100 / 1) by exact pi_ge_of_chunk11 27 (9100 / 1) (by decide) (by decide)) (show 617 ≤ Nat.primeCounting (9100 / 2) by exact pi_ge_of_chunk6 16 (9100 / 2) (by decide) (by decide)) (show 434 ≤ Nat.primeCounting (9100 / 3) by exact pi_ge_of_chunk4 33 (9100 / 3) (by decide) (by decide)) (show 338 ≤ Nat.primeCounting (9100 / 4) by exact pi_ge_of_chunk3 37 (9100 / 4) (by decide) (by decide)) (show 280 ≤ Nat.primeCounting (9100 / 5) by exact pi_ge_of_chunk2 79 (9100 / 5) (by decide) (by decide)) (by norm_num)) (log_nat_ge_of_pow2 (n := 9100) (k := 13) (t := (908 : ℝ) / 17292) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h9100 hx2

/-! ## Section 3c: Chebyshev Piecewise Lower Bounds on `[12497, exp(exp 6)]` and `IG` on `[log 39.5, 40]` -/

private lemma log_div_sqrt_anti {u0 u : ℝ} (hu0 : 10 ≤ u0) (hu : u0 ≤ u) :
    log u / sqrt u ≤ log u0 / sqrt u0 := by
  have hu_pos : 0 < u := by linarith
  have hu0_pos : 0 < u0 := by linarith
  have hsu : 0 < sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu0 : 0 < sqrt u0 := Real.sqrt_pos.mpr hu0_pos
  have h2 := Real.log_le_sub_one_of_pos (div_pos hsu hsu0)
  rw [Real.log_div hsu.ne' hsu0.ne', Real.log_sqrt hu_pos.le, Real.log_sqrt hu0_pos.le] at h2
  have h1 : log u - log u0 ≤ 2 * (sqrt u / sqrt u0 - 1) := by linarith
  have hlu0 : 2 ≤ log u0 := by
    have hexp2 : exp 2 ≤ 10 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : exp 1 ≤ 2.8) 2
      rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
    exact (Real.le_log_iff_exp_le hu0_pos).mpr (hexp2.trans hu0)
  rw [div_le_div_iff₀ hsu hsu0]
  have hmul : sqrt u0 * log u ≤ sqrt u0 * log u0 + 2 * (sqrt u - sqrt u0) := by
    have hs : sqrt u0 ≠ 0 := hsu0.ne'
    calc sqrt u0 * log u ≤ sqrt u0 * (log u0 + 2 * (sqrt u / sqrt u0 - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hsu0.le
      _ = sqrt u0 * log u0 + 2 * (sqrt u - sqrt u0) := by field_simp
  have hsqrt_le : sqrt u0 ≤ sqrt u := Real.sqrt_le_sqrt hu
  have : 2 * (sqrt u - sqrt u0) ≤ log u0 * (sqrt u - sqrt u0) :=
    mul_le_mul_of_nonneg_right hlu0 (sub_nonneg.mpr hsqrt_le)
  linarith

/-- Exact `θ t ≥ c * t` helper from `psi_ge_chebyshev`, `psi_sub_theta_le_psi_add_psi_add_psi`,
and Mathlib's `Chebyshev.psi_le`. -/
private lemma theta_ge_of_lo {a c : ℝ} (ha : 1000 ≤ a)
    (hmargin : 8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * a)
    {t : ℝ} (ht : a ≤ t) : c * t ≤ Chebyshev.theta t := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hpsi := psi_ge_chebyshev (by linarith : 31 ≤ t)
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have h2_ge1 : 1 ≤ t ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow ht1 (by norm_num)
  have h3_ge1 : 1 ≤ t ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow ht1 (by norm_num)
  have h5_le3 : t ^ ((5 : ℝ)⁻¹) ≤ t ^ ((3 : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hp2 : Chebyshev.psi (t ^ ((2 : ℝ)⁻¹)) ≤ log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t) := by
    rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Chebyshev.psi_le (Real.le_sqrt_of_sq_le (by linarith))
  have hp3 : Chebyshev.psi (t ^ ((3 : ℝ)⁻¹)) ≤
      log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)) := by
    rw [show (3 : ℝ)⁻¹ = (1 : ℝ) / 3 by norm_num]
    exact Chebyshev.psi_le (by simpa [one_div] using h3_ge1)
  have hp5 : Chebyshev.psi (t ^ ((5 : ℝ)⁻¹)) ≤
      log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)) :=
    (Chebyshev.psi_mono h5_le3).trans hp3
  -- Show each error term divided by t is decreasing for t ≥ a!
  have hlog_div : log t / t ≤ log a / a := by
    have h1 := Real.log_le_sub_one_of_pos (x := t / a) (by positivity)
    rw [Real.log_div ht_pos.ne' (by linarith)] at h1
    have ha1 : 1 ≤ log a := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hm : a * (log t - log a) ≤ t - a := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ a)
      have ha0 : a ≠ 0 := by linarith
      field_simp at this ⊢; linarith
    rw [div_le_div_iff₀ ht_pos (by linarith)]; nlinarith
  have hconst_div : (12 : ℝ) / t ≤ 12 / a := by gcongr
  have hsqrt_div : sqrt t / t ≤ sqrt a / a := by
    rw [show sqrt t / t = 1 / sqrt t by rw [div_eq_div_iff ht_pos.ne' (Real.sqrt_pos.mpr ht_pos).ne', one_mul, Real.mul_self_sqrt ht_pos.le],
        show sqrt a / a = 1 / sqrt a by rw [div_eq_div_iff (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne', one_mul, Real.mul_self_sqrt (by linarith)]]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt ht)
  have hp2_log : (sqrt (sqrt t) * log (sqrt t)) / t ≤ (sqrt (sqrt a) * log (sqrt a)) / a := by
    set u := sqrt t; set u0 := sqrt a
    have hu0 : 10 ≤ u0 := Real.le_sqrt_of_sq_le (by linarith)
    have hu : u0 ≤ u := Real.sqrt_le_sqrt ht
    have ht_eq : t = u ^ 2 := (Real.sq_sqrt ht_pos.le).symm
    have ha_eq : a = u0 ^ 2 := (Real.sq_sqrt (by linarith)).symm
    rw [ht_eq, ha_eq]
    have hlog_u : log u / sqrt u ≤ log u0 / sqrt u0 := log_div_sqrt_anti hu0 hu
    have hsq_eq : ∀ v : ℝ, 0 < v → sqrt v * log v / v ^ 2 = (log v / sqrt v) / v := fun v hv => by
      have hs : sqrt v * sqrt v = v := Real.mul_self_sqrt hv.le
      rw [div_div, div_eq_div_iff (pow_ne_zero 2 hv.ne') (mul_ne_zero (Real.sqrt_pos.mpr hv).ne' hv.ne')]
      calc sqrt v * log v * (sqrt v * v) = (sqrt v * sqrt v) * log v * v := by ring
        _ = v * log v * v := by rw [hs]
        _ = log v * v ^ 2 := by ring
    calc sqrt u * log u / u ^ 2 = (log u / sqrt u) / u := hsq_eq u (by linarith)
      _ ≤ (log u0 / sqrt u0) / u0 :=
          div_le_div₀ (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_pos.mpr (by linarith)).le) hlog_u (by linarith) hu
      _ = sqrt u0 * log u0 / u0 ^ 2 := (hsq_eq u0 (by linarith)).symm
  have hcb_div : t ^ ((1 : ℝ) / 3) / t ≤ a ^ ((1 : ℝ) / 3) / a := by
    rw [show t ^ ((1 : ℝ) / 3) / t = (t ^ ((2 : ℝ) / 3))⁻¹ by
          rw [← Real.rpow_sub_one ht_pos.ne', ← Real.rpow_neg ht_pos.le]; norm_num,
        show a ^ ((1 : ℝ) / 3) / a = (a ^ ((2 : ℝ) / 3))⁻¹ by
          rw [← Real.rpow_sub_one (by linarith : a ≠ 0), ← Real.rpow_neg (by linarith)]; norm_num]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith) ht (by norm_num))
  have hp3_log : (sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3))) / t ≤
      (sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) / a := by
    set u := t ^ ((1 : ℝ) / 3); set u0 := a ^ ((1 : ℝ) / 3)
    have hu0 : 10 ≤ u0 := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    have hu : u0 ≤ u := Real.rpow_le_rpow (by linarith) ht (by norm_num)
    have ht_eq : t = u ^ 3 := by dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    have ha_eq : a = u0 ^ 3 := by dsimp [u0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [ht_eq, ha_eq]
    have hlog_u : log u / sqrt u ≤ log u0 / sqrt u0 := log_div_sqrt_anti hu0 hu
    have hsq3 : ∀ v : ℝ, 0 < v → sqrt v * log v / v ^ 3 = (log v / sqrt v) / v ^ 2 := fun v hv => by
      have hs : sqrt v * sqrt v = v := Real.mul_self_sqrt hv.le
      rw [div_div, div_eq_div_iff (pow_ne_zero 3 hv.ne') (mul_ne_zero (Real.sqrt_pos.mpr hv).ne' (pow_ne_zero 2 hv.ne'))]
      calc sqrt v * log v * (sqrt v * v ^ 2) = (sqrt v * sqrt v) * log v * v ^ 2 := by ring
        _ = v * log v * v ^ 2 := by rw [hs]
        _ = log v * v ^ 3 := by ring
    calc sqrt u * log u / u ^ 3 = (log u / sqrt u) / u ^ 2 := hsq3 u (by linarith)
      _ ≤ (log u0 / sqrt u0) / u0 ^ 2 :=
          div_le_div₀ (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_pos.mpr (by linarith)).le) hlog_u (by positivity)
            (pow_le_pow_left₀ (by linarith) hu 2)
      _ = sqrt u0 * log u0 / u0 ^ 3 := (hsq3 u0 (by linarith)).symm
  have hlog4_pos : 0 ≤ log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have htot_div :
      (8 * log t + 12 + (log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t)) +
        2 * (log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3)))) / t ≤
      (8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)))) / a := by
    have hsplit : ∀ (x : ℝ),
        (8 * log x + 12 + (log 4 * sqrt x + 2 * sqrt (sqrt x) * log (sqrt x)) +
          2 * (log 4 * x ^ ((1 : ℝ) / 3) + 2 * sqrt (x ^ ((1 : ℝ) / 3)) * log (x ^ ((1 : ℝ) / 3)))) / x =
        8 * (log x / x) + 12 / x + log 4 * (sqrt x / x) + 2 * ((sqrt (sqrt x) * log (sqrt x)) / x) +
        2 * log 4 * (x ^ ((1 : ℝ) / 3) / x) + 4 * ((sqrt (x ^ ((1 : ℝ) / 3)) * log (x ^ ((1 : ℝ) / 3))) / x) := fun x => by ring
    rw [hsplit t, hsplit a]
    linarith [mul_le_mul_of_nonneg_left hlog_div (by norm_num : (0 : ℝ) ≤ 8),
              mul_le_mul_of_nonneg_left hsqrt_div hlog4_pos,
              mul_le_mul_of_nonneg_left hp2_log (by norm_num : (0 : ℝ) ≤ 2),
              mul_le_mul_of_nonneg_left hcb_div (by linarith : (0 : ℝ) ≤ 2 * log 4),
              mul_le_mul_of_nonneg_left hp3_log (by norm_num : (0 : ℝ) ≤ 4)]
  have hbound_a : (8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
        2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)))) / a ≤ 0.92129 - c :=
    (div_le_iff₀ (by linarith)).mpr hmargin
  have hbound_t : 8 * log t + 12 + (log 4 * sqrt t + 2 * sqrt (sqrt t) * log (sqrt t)) +
        2 * (log 4 * t ^ ((1 : ℝ) / 3) + 2 * sqrt (t ^ ((1 : ℝ) / 3)) * log (t ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * t :=
    (div_le_iff₀ ht_pos).mp (htot_div.trans hbound_a)
  linarith

private lemma log_le_of_mul_exp {x b : ℝ} (hx : 0 < x) (h : x ≤ exp b) : log x ≤ b :=
  (Real.log_le_iff_le_exp hx).mpr h

private lemma log_nat_ub_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) (h : a ≤ (2 : ℝ) ^ k * b)
    (lB : ℝ) (hlB : log b ≤ lB) : log a ≤ (k : ℝ) * 0.693148 + lB := by
  calc log a ≤ log ((2 : ℝ) ^ k * b) := Real.log_le_log ha h
    _ = (k : ℝ) * log 2 + log b := by rw [Real.log_mul (by positivity) hb.ne', Real.log_pow]
    _ ≤ (k : ℝ) * 0.693148 + lB := by nlinarith [log2_bounds.2, Nat.cast_nonneg (α := ℝ) k]

private lemma theta_margin_check {a c sq cb lna lnsq lncb : ℝ}
    (ha : 1000 ≤ a) (hsq : sqrt a ≤ sq) (hcb : a ^ ((1 : ℝ) / 3) ≤ cb)
    (_hsq_pos : 0 < sq) (_hcb_pos : 0 < cb)
    (hlna : log a ≤ lna) (hlnsq : log (sqrt a) ≤ lnsq) (hlncb : log (a ^ ((1 : ℝ) / 3)) ≤ lncb)
    (_hlnsq_nn : 0 ≤ lnsq) (_hlncb_nn : 0 ≤ lncb)
    (hnum : 8 * lna + 12 + (1.3863 * sq + 2 * sqrt sq * lnsq) + 2 * (1.3863 * cb + 2 * sqrt cb * lncb) ≤ (0.92129 - c) * a) :
    8 * log a + 12 + (log 4 * sqrt a + 2 * sqrt (sqrt a) * log (sqrt a)) +
      2 * (log 4 * a ^ ((1 : ℝ) / 3) + 2 * sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3))) ≤ (0.92129 - c) * a := by
  have hlog4 : log (4 : ℝ) ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hs1 : sqrt (sqrt a) ≤ sqrt sq := Real.sqrt_le_sqrt hsq
  have hc1 : sqrt (a ^ ((1 : ℝ) / 3)) ≤ sqrt cb := Real.sqrt_le_sqrt hcb
  have hlsa : 0 ≤ log (sqrt a) := Real.log_nonneg (Real.le_sqrt_of_sq_le (by linarith))
  have hlca : 0 ≤ log (a ^ ((1 : ℝ) / 3)) := Real.log_nonneg (Real.one_le_rpow (by linarith) (by norm_num))
  have hp1 : log 4 * sqrt a ≤ 1.3863 * sq := mul_le_mul hlog4 hsq (Real.sqrt_nonneg _) (by norm_num)
  have hp2 : sqrt (sqrt a) * log (sqrt a) ≤ sqrt sq * lnsq := mul_le_mul hs1 hlnsq hlsa (Real.sqrt_nonneg _)
  have hp3 : log 4 * a ^ ((1 : ℝ) / 3) ≤ 1.3863 * cb := mul_le_mul hlog4 hcb (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hp4 : sqrt (a ^ ((1 : ℝ) / 3)) * log (a ^ ((1 : ℝ) / 3)) ≤ sqrt cb * lncb := mul_le_mul hc1 hlncb hlca (Real.sqrt_nonneg _)
  linarith

private lemma log_ub_of_2pow {x r : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ k * r) (hr : 1 ≤ r) :
    log x ≤ (k : ℝ) * 0.693148 + (r - 1) := by
  calc log x ≤ log ((2 : ℝ) ^ k * r) := Real.log_le_log hx h
    _ = (k : ℝ) * log 2 + log r := by rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    _ ≤ (k : ℝ) * 0.693148 + (r - 1) := by nlinarith [log2_bounds.2, Real.log_le_sub_one_of_pos (x := r) (by linarith), Nat.cast_nonneg (α := ℝ) k]

private lemma cb_le_of_pow3 {a cb : ℝ} (ha : 0 ≤ a) (hcb : 0 ≤ cb) (h : a ≤ cb ^ 3) :
    a ^ ((1 : ℝ) / 3) ≤ cb := by
  calc a ^ ((1 : ℝ) / 3) ≤ (cb ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow ha (by exact_mod_cast h) (by norm_num)
    _ = cb := by rw [← Real.rpow_mul hcb]; norm_num

private lemma theta_ge_079 {t : ℝ} (ht : 2000 ≤ t) : 0.79 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 2000) (c := 0.79) (by norm_num)
    (by
      have hsq : sqrt (2000 : ℝ) ≤ 44.73 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (2000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 12.6 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (44.73 : ℝ) ≤ 6.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (12.6 : ℝ) ≤ 3.6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (2000 : ℝ) ≤ 7.61 := by
        have := (log_one_add_div_one_sub_bounds (t := (2000 - 1024 : ℝ) / (2000 + 1024)) (by norm_num) (by norm_num)).2
        rw [show (1 + (2000 - 1024 : ℝ) / (2000 + 1024)) / (1 - (2000 - 1024 : ℝ) / (2000 + 1024)) = 2000 / 1024 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 2000) ≤ 3.81 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((2000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.54 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_084 {t : ℝ} (ht : 4000 ≤ t) : 0.84 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 4000) (c := 0.84) (by norm_num)
    (by
      have hsq : sqrt (4000 : ℝ) ≤ 63.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (4000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 15.9 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (63.3 : ℝ) ≤ 8.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (15.9 : ℝ) ≤ 4.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (4000 : ℝ) ≤ 8.32 := (Real.log_le_log (by norm_num) (by norm_num : (4000 : ℝ) ≤ 2 ^ 12)).trans (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
      have hlnsq : log (sqrt 4000) ≤ 4.16 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((4000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.78 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_085 {t : ℝ} (ht : 5000 ≤ t) : 0.85 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 5000) (c := 0.85) (by norm_num)
    (by
      have hsq : sqrt (5000 : ℝ) ≤ 70.8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (5000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 17.1 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (70.8 : ℝ) ≤ 8.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (17.1 : ℝ) ≤ 4.2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (5000 : ℝ) ≤ 8.53 := by
        have := (log_one_add_div_one_sub_bounds (t := (5000 - 4096 : ℝ) / (5000 + 4096)) (by norm_num) (by norm_num)).2
        rw [show (1 + (5000 - 4096 : ℝ) / (5000 + 4096)) / (1 - (5000 - 4096 : ℝ) / (5000 + 4096)) = 5000 / 4096 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 5000) ≤ 4.27 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((5000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.85 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_086 {t : ℝ} (ht : 6000 ≤ t) : 0.86 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 6000) (c := 0.86) (by norm_num)
    (by
      have hsq : sqrt (6000 : ℝ) ≤ 77.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (6000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 18.2 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (77.5 : ℝ) ≤ 8.81 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (18.2 : ℝ) ≤ 4.27 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (6000 : ℝ) ≤ 8.71 := by
        have := (log_one_add_div_one_sub_bounds (t := (6000 - 4096 : ℝ) / (6000 + 4096)) (by norm_num) (by norm_num)).2
        rw [show (1 + (6000 - 4096 : ℝ) / (6000 + 4096)) / (1 - (6000 - 4096 : ℝ) / (6000 + 4096)) = 6000 / 4096 by norm_num,
            Real.log_div (by norm_num) (by norm_num), show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow] at this
        push_cast at this; linarith [log2_bounds.2]
      have hlnsq : log (sqrt 6000) ≤ 4.36 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((6000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2.91 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0875 {t : ℝ} (ht : 10000 ≤ t) : 0.875 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 10000) (c := 0.875) (by norm_num)
    (by
      have hsq : sqrt (10000 : ℝ) ≤ 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (10000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 21.6 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (100 : ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (21.6 : ℝ) ≤ 4.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (10000 : ℝ) ≤ 9.24 := (log_ub_of_2pow (x := 10000) (r := 10000 / 8192) (k := 13) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 10000) ≤ 4.62 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((10000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.08 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_089 {t : ℝ} (ht : 20000 ≤ t) : 0.89 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 20000) (c := 0.89) (by norm_num)
    (by
      have hsq : sqrt (20000 : ℝ) ≤ 141.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (20000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 27.2 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (141.5 : ℝ) ≤ 11.9 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (27.2 : ℝ) ≤ 5.3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (20000 : ℝ) ≤ 9.93 := (log_ub_of_2pow (x := 20000) (r := 20000 / 16384) (k := 14) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 20000) ≤ 4.97 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((20000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.31 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0905 {t : ℝ} (ht : 50000 ≤ t) : 0.905 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 50000) (c := 0.905) (by norm_num)
    (by
      have hsq : sqrt (50000 : ℝ) ≤ 223.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (50000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 36.9 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (223.7 : ℝ) ≤ 15.0 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (36.9 : ℝ) ≤ 6.1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (50000 : ℝ) ≤ 10.94 := (log_ub_of_2pow (x := 50000) (r := 50000 / 32768) (k := 15) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
      have hlnsq : log (sqrt 50000) ≤ 5.47 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((50000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3.65 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma theta_ge_0918 {t : ℝ} (ht : 1000000 ≤ t) : 0.918 * t ≤ Chebyshev.theta t :=
  theta_ge_of_lo (a := 1000000) (c := 0.918) (by norm_num)
    (by
      have hsq : sqrt (1000000 : ℝ) ≤ 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcb : (1000000 : ℝ) ^ ((1 : ℝ) / 3) ≤ 100 := cb_le_of_pow3 (by norm_num) (by norm_num) (by norm_num)
      have hssq : sqrt (1000 : ℝ) ≤ 31.7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hscb : sqrt (100 : ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hlna : log (1000000 : ℝ) ≤ 13.87 := (Real.log_le_log (by norm_num) (by norm_num : (1000000 : ℝ) ≤ 2 ^ 20)).trans (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
      have hlnsq : log (sqrt 1000000) ≤ 6.94 := by rw [Real.log_sqrt (by norm_num)]; linarith
      have hlncb : log ((1000000 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 4.63 := by rw [Real.log_rpow (by norm_num)]; linarith
      exact theta_margin_check (by norm_num) hsq hcb (by norm_num) (by norm_num) hlna hlnsq hlncb (by norm_num) (by norm_num) (by nlinarith)) ht

private lemma gVal_7 : gVal 7 = 1089 := by decide
private lemma gVal_8 : gVal 8 = 2283 := by decide
private lemma gVal_9 : gVal 9 = 7129 := by decide
private lemma gVal_10 : gVal 10 = 7381 := by decide

private lemma lcmUpto_16_eq : Nat.lcmUpto 16 = 720720 := by
  have h1 : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
    intro n; unfold Nat.lcmUpto
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.lcm_insert, Nat.lcm_comm]; rfl
  have h0 : Nat.lcmUpto 0 = 1 := by decide
  simp only [h1, h0]; norm_num

private lemma gVal_eq_sum_div (m : ℕ) (L : ℕ) (hL : Nat.lcmUpto m = L) :
    gVal m = ∑ j ∈ Finset.Icc 1 m, L / j := by unfold gVal; rw [hL]

private lemma gVal_11 : gVal 11 = 83711 := by
  rw [gVal_eq_sum_div 11 (Nat.lcmUpto 11) rfl]
  have hL : Nat.lcmUpto 11 = 27720 := by decide
  rw [hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_13 : gVal 13 = 1145993 := by
  have hL : Nat.lcmUpto 13 = 360360 := by
    have : Nat.lcmUpto 11 = 27720 := by decide
    have h1 : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := fun n => by
      unfold Nat.lcmUpto
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.lcm_insert, Nat.lcm_comm]; rfl
    rw [h1 12, h1 11, this]; norm_num
  rw [gVal_eq_sum_div 13 360360 hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_14 : gVal 14 = 1171733 := by
  have hL : Nat.lcmUpto 14 = 360360 := by
    have h1 : Nat.lcmUpto 14 = Nat.lcm (Nat.lcmUpto 13) 14 := by
      unfold Nat.lcmUpto
      rw [show Finset.Icc 1 14 = insert 14 (Finset.Icc 1 13) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.lcm_insert, Nat.lcm_comm]; rfl
    have h13 : Nat.lcmUpto 13 = 360360 := by
      have h11 : Nat.lcmUpto 11 = 27720 := by decide
      have hstep : ∀ n : ℕ, Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := fun n => by
        unfold Nat.lcmUpto
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.lcm_insert, Nat.lcm_comm]; rfl
      rw [hstep 12, hstep 11, h11]; norm_num
    rw [h1, h13]; norm_num
  rw [gVal_eq_sum_div 14 360360 hL]; norm_num [Finset.sum_Icc_succ_top]

private lemma gVal_16 : gVal 16 = 2436559 := by
  rw [gVal_eq_sum_div 16 720720 lcmUpto_16_eq]; norm_num [Finset.sum_Icc_succ_top]

private lemma pi_gVal_7 : Nat.primeCounting (gVal 7) ≤ 292 := by
  rw [gVal_7]; exact (primeCounting_le_sieve210 1089).trans (by norm_num)
private lemma pi_gVal_8 : Nat.primeCounting (gVal 8) ≤ 532 := by
  rw [gVal_8]; exact (primeCounting_le_sieve210 2283).trans (by norm_num)
private lemma pi_gVal_9 : Nat.primeCounting (gVal 9) ≤ 1636 := by
  rw [gVal_9]; exact (primeCounting_le_sieve210 7129).trans (by norm_num)
private lemma pi_gVal_10 : Nat.primeCounting (gVal 10) ≤ 1732 := by
  rw [gVal_10]; exact (primeCounting_le_sieve210 7381).trans (by norm_num)

private lemma pi_gVal_mathlib_ub (n B : ℕ) (ln sq : ℝ) (hn : 4 ≤ n) (hln : ln ≤ log (n : ℝ)) (hln_pos : 0 < ln)
    (hsq : sqrt (n : ℝ) ≤ sq) (hnum : 2 * 1.3863 * (n : ℝ) / ln + sq ≤ B) :
    (Nat.primeCounting n : ℝ) ≤ B := by
  have hpi := primeCounting_le_mathlib (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at hpi
  have hlog4 : log (4 : ℝ) ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have h1 : 2 * log 4 * (n : ℝ) / log (n : ℝ) ≤ 2 * 1.3863 * (n : ℝ) / ln :=
    div_le_div₀ (by positivity) (by nlinarith) hln_pos hln
  linarith

private lemma pi_gVal_11 : (Nat.primeCounting (gVal 11) : ℝ) ≤ 20767 := by
  rw [gVal_11]
  refine pi_gVal_mathlib_ub 83711 20767 11.335 290 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 83711) (k := 16) (t := (83711 - 65536 : ℝ) / (83711 + 65536))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_13 : (Nat.primeCounting (gVal 13) : ℝ) ≤ 228825 := by
  rw [gVal_13]
  refine pi_gVal_mathlib_ub 1145993 228825 13.951 1071 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 1145993) (k := 20) (t := (1145993 - 1048576 : ℝ) / (1145993 + 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_14 : (Nat.primeCounting (gVal 14) : ℝ) ≤ 233586 := by
  rw [gVal_14]
  refine pi_gVal_mathlib_ub 1171733 233586 13.973 1083 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 1171733) (k := 20) (t := (1171733 - 1048576 : ℝ) / (1171733 + 1048576))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pi_gVal_16 : (Nat.primeCounting (gVal 16) : ℝ) ≤ 460940 := by
  rw [gVal_16]
  refine pi_gVal_mathlib_ub 2436559 460940 14.706 1561 (by omega) ?_ (by norm_num)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
  exact log_nat_ge_of_pow2 (n := 2436559) (k := 21) (t := (2436559 - 2097152 : ℝ) / (2436559 + 2097152))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Single term lower bound for `ms` sums on `[lo, hi]`. -/
private lemma ms_term_lb {lo hi a c x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (ham : a ≤ lo / (m : ℝ))
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo_pos : 0 < lo := by have := (le_div_iff₀ hm_pos).mp ham; nlinarith
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hlo
  have hxm_ge_a : a ≤ x / m := ham.trans (div_le_div_of_nonneg_right hlo hm_pos.le)
  have hxm_ge2 : 2 ≤ x / m := ha.trans hxm_ge_a
  have hhim_ge : x / m ≤ hi / m := div_le_div_of_nonneg_right hhi hm_pos.le
  have hlog_xm : 0 < log (x / m) := Real.log_pos (by linarith)
  have hlog_him : 0 < log (hi / m) := Real.log_pos (by linarith)
  have hlog_le : log (x / m) ≤ log (hi / m) := Real.log_le_log (by linarith) hhim_ge
  have hpi := pi_ge_of_theta_ge hc ha hxm_ge_a hθ
  have hfac1 : 1 + log (m : ℝ) / log (hi / m) ≤ log x / log (x / m) := by
    rw [show log x / log (x / m) = 1 + log (m : ℝ) / log (x / m) by
      have hne : log x - log (m : ℝ) ≠ 0 := by rw [← Real.log_div hx_pos.ne' hm_pos.ne']; exact hlog_xm.ne'
      rw [Real.log_div hx_pos.ne' hm_pos.ne']; field_simp; ring]
    gcongr
  have hfac2 : 1 + (1 - (m : ℝ) * a / lo) / log (hi / m) ≤ 1 + (1 - a / (x / m)) / log (x / m) := by
    have h1 : (m : ℝ) * a / lo = a / (lo / m) := by field_simp
    have h2 : a / (x / m) ≤ a / (lo / m) := div_le_div_of_nonneg_left (by linarith) (by linarith) (div_le_div_of_nonneg_right hlo hm_pos.le)
    have h3 : 0 ≤ 1 - a / (lo / m) := by have := (div_le_one (by linarith : 0 < lo / m)).mpr ham; linarith
    rw [h1]
    have h4 : (1 - a / (lo / m)) / log (hi / m) ≤ (1 - a / (lo / m)) / log (x / m) :=
      div_le_div_of_nonneg_left h3 hlog_xm hlog_le
    have h5 : (1 - a / (lo / m)) / log (x / m) ≤ (1 - a / (x / m)) / log (x / m) :=
      div_le_div_of_nonneg_right (by linarith) hlog_xm.le
    linarith
  have hnn1 : 0 ≤ 1 + log (m : ℝ) / log (hi / m) := by
    have := Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m); positivity
  have hnn2 : 0 ≤ 1 + (1 - (m : ℝ) * a / lo) / log (hi / m) := by
    have h1 : (m : ℝ) * a / lo ≤ 1 := by
      rw [div_le_one hlo_pos]; have := (le_div_iff₀ hm_pos).mp ham; linarith
    have : 0 ≤ 1 - (m : ℝ) * a / lo := by linarith
    positivity
  calc (c / m) * (1 + log (m : ℝ) / log (hi / m)) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / m))
      ≤ (c / m) * (log x / log (x / m)) * (1 + (1 - a / (x / m)) / log (x / m)) := by
        have h1_nn : 0 ≤ log x / log (x / m) := by linarith [hfac1, hnn1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by positivity)) hfac2 hnn2 (by positivity)
    _ = (log x / x) * (c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m)) := by
        have hx0 : x ≠ 0 := hx_pos.ne'
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hl0 : log (x / m) ≠ 0 := hlog_xm.ne'
        field_simp
    _ ≤ (log x / x) * (Nat.primeCounting ⌊x / m⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hpi (div_nonneg (lt_of_lt_of_le hlog_xm (Real.log_le_log (by linarith) (div_le_self hx_pos.le (by exact_mod_cast hm)))).le hx_pos.le)

private lemma ms_term_lb_inf {a c x : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hc : 0 < c)
    (ham : a ≤ x / (m : ℝ)) (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    c / (m : ℝ) ≤ (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx_pos : 0 < x := by have := (le_div_iff₀ hm_pos).mp ham; nlinarith
  have hxm_ge2 : 2 ≤ x / m := ha.trans ham
  have hlog_xm : 0 < log (x / m) := Real.log_pos (by linarith)
  have hlog_le : log (x / m) ≤ log x := Real.log_le_log (by linarith) (div_le_self hx_pos.le (by exact_mod_cast hm))
  have hpi := pi_ge_of_theta_ge hc ha ham hθ
  have hlogx_pos : 0 < log x := lt_of_lt_of_le hlog_xm hlog_le
  have hbon : 0 ≤ (1 - a / (x / m)) / log (x / m) :=
    div_nonneg (by have := (div_le_one (by linarith : 0 < x / m)).mpr ham; linarith) hlog_xm.le
  calc c / m = (log x / x) * (c * (x / m) / log x) := by
        have hx0 := hx_pos.ne'; have hm0 := hm_pos.ne'; have hl0 := hlogx_pos.ne'; field_simp
    _ ≤ (log x / x) * (c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlogx_pos.le hx_pos.le)
        calc c * (x / m) / log x ≤ c * (x / m) / log (x / m) :=
              div_le_div_of_nonneg_left (by positivity) hlog_xm hlog_le
          _ ≤ c * (1 + (1 - a / (x / m)) / log (x / m)) * (x / m) / log (x / m) :=
              div_le_div_of_nonneg_right (by
                have hcxm : 0 ≤ c * (x / m) := by positivity
                nlinarith) hlog_xm.le
    _ ≤ (log x / x) * (Nat.primeCounting ⌊x / m⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hpi (div_nonneg hlogx_pos.le hx_pos.le)

private lemma log_div_x_anti {a x : ℝ} (ha : exp 1 ≤ a) (hax : a ≤ x) :
    log x / x ≤ log a / a := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hax
  have h1 := Real.log_le_sub_one_of_pos (x := x / a) (by positivity)
  rw [Real.log_div hx0.ne' ha0.ne'] at h1
  have hla : 1 ≤ log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have hm : a * (log x - log a) ≤ x - a := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    have ha_ne := ha0.ne'; field_simp at this ⊢; linarith
  rw [div_le_div_iff₀ hx0 ha0]; nlinarith

private lemma G_ge_ms5 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 5)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      49 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge10 : 10 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hpen_le : (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 49 := by
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
      Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton]
    have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
    have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
    have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
    have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
    have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
    linarith
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 49 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma G_ge_ms9 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 10)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      4241 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge : 20 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hpen_le : (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 4241 := by
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
      Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton]
    have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
    have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
    have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
    have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
    have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
    have h7 : (Nat.primeCounting (gVal 7) : ℝ) ≤ 292 := by exact_mod_cast pi_gVal_7
    have h8 : (Nat.primeCounting (gVal 8) : ℝ) ≤ 532 := by exact_mod_cast pi_gVal_8
    have h9 : (Nat.primeCounting (gVal 9) : ℝ) ≤ 1636 := by exact_mod_cast pi_gVal_9
    have h10 : (Nat.primeCounting (gVal 10) : ℝ) ≤ 1732 := by exact_mod_cast pi_gVal_10
    linarith
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 10 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 4241 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma ms13_pen_le :
    (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ)) ≤ 948359 := by
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton]
  have h1 : (Nat.primeCounting (gVal 1) : ℝ) ≤ 0 := by exact_mod_cast pi_gVal_1
  have h2 : (Nat.primeCounting (gVal 2) : ℝ) ≤ 2 := by exact_mod_cast pi_gVal_2
  have h3 : (Nat.primeCounting (gVal 3) : ℝ) ≤ 5 := by exact_mod_cast pi_gVal_3
  have h4 : (Nat.primeCounting (gVal 4) : ℝ) ≤ 9 := by exact_mod_cast pi_gVal_4
  have h5 : (Nat.primeCounting (gVal 5) : ℝ) ≤ 33 := by exact_mod_cast pi_gVal_5
  have h7 : (Nat.primeCounting (gVal 7) : ℝ) ≤ 292 := by exact_mod_cast pi_gVal_7
  have h8 : (Nat.primeCounting (gVal 8) : ℝ) ≤ 532 := by exact_mod_cast pi_gVal_8
  have h9 : (Nat.primeCounting (gVal 9) : ℝ) ≤ 1636 := by exact_mod_cast pi_gVal_9
  have h10 : (Nat.primeCounting (gVal 10) : ℝ) ≤ 1732 := by exact_mod_cast pi_gVal_10
  linarith [pi_gVal_11, pi_gVal_13, pi_gVal_14, pi_gVal_16]

private lemma G_ge_ms13 {lo hi a c val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 16)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)))) -
      948359 * (log lo / lo)) :
    val ≤ G z := by
  set x := exp (exp z)
  have hlo_ge : 32 ≤ lo := by linarith
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hsum_lb : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact ms_term_lb hbounds.1 ha hc hlo hhi (ham.trans (div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hbounds.1) (by exact_mod_cast hbounds.2))) hθ
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 948359 * (log lo / lo) := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    nlinarith [ms13_pen_le, div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma G_ge_ms13_inf {z : ℝ} (hlo : (2 : ℝ) * 10 ^ 9 ≤ exp (exp z)) : (2.81 : ℝ) ≤ G z := by
  set x := exp (exp z)
  have hS := sum_pi_sub_pi_gVal_le_UCard (M := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) (x := x) (by linarith)
    (fun m hm => mem_U_of_16 m (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hx_pos : 0 < x := by positivity
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  rw [G_eq_log_div_mul]
  have hsum_lb : (0.9205 : ℝ) * (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ)) ≤
      ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (log x / x) * (Nat.primeCounting ⌊x / (m : ℝ)⌋₊ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hbounds : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hbounds.1
    have h := ms_term_lb_inf hbounds.1 (a := 10 ^ 8) (c := 0.9205) (x := x) (by norm_num) (by norm_num)
      (by
        have hm_r : (m : ℝ) ≤ 16 := by exact_mod_cast hbounds.2
        rw [le_div_iff₀ hm_pos]; nlinarith)
      (fun _ ht => theta_ge_0920 ht)
    rwa [mul_one_div]
  have hsum_num : (2.8204 : ℝ) ≤ 0.9205 * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
    have hs : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (1 : ℝ) / (m : ℝ) =
        1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 8 + 1 / 9 + 1 / 10 + 1 / 11 + 1 / 13 + 1 / 14 + 1 / 16 := by
      repeat (first | rw [Finset.sum_singleton] | rw [Finset.sum_insert (by decide)])
      push_cast; ring
    rw [hs]; norm_num
  have hlog2e9 : log ((2 : ℝ) * 10 ^ 9) ≤ 21.5 := by
    exact (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) * 10 ^ 9 ≤ 2 ^ 31)).trans
      (by rw [Real.log_pow]; push_cast; linarith [log2_bounds.2])
  have hpen : (log x / x) * ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ), (Nat.primeCounting (gVal m) : ℝ) ≤ 0.0103 := by
    have h1 := log_div_x_anti (by linarith [Real.exp_one_lt_d9]) hlo
    have h2 : log ((2 : ℝ) * 10 ^ 9) / ((2 : ℝ) * 10 ^ 9) ≤ 21.5 / (2 * 10 ^ 9) := by gcongr
    nlinarith [ms13_pen_le, div_nonneg hlog_pos.le hx_pos.le]
  have hcomb := mul_le_mul_of_nonneg_left hS (div_nonneg hlog_pos.le hx_pos.le)
  rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at hcomb
  linarith

private lemma IG_seg_step {a b c : ℝ} (hab : a ≤ b) (hc : ∀ z : ℝ, a ≤ z → z ≤ b → c ≤ G z) :
    IG a + c * (b - a) ≤ IG b := by
  have h := IG_sub_IG (a := a) (b := b)
  have hint : c * (b - a) ≤ ∫ t in a..b, G t := by
    calc c * (b - a) = ∫ _t in a..b, c := by simp [mul_comm]
      _ ≤ ∫ t in a..b, G t :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const (G_intervalIntegrable a b) fun t ht => hc t ht.1 ht.2
  linarith

/-- Helper for rational bounds on `log (x)` via `x ≤ 2^k * r`. -/
private lemma log_le_of_le_pow2_mul {x r : ℝ} {k : ℕ} (hx : 0 < x) (hr : 0 < r) (h : x ≤ (2 : ℝ) ^ k * r) :
    log x ≤ (k : ℝ) * 0.693148 + (r - 1) := by
  calc log x ≤ log ((2 : ℝ) ^ k * r) := Real.log_le_log hx h
    _ = (k : ℝ) * log 2 + log r := by rw [Real.log_mul (by positivity) hr.ne', Real.log_pow]
    _ ≤ (k : ℝ) * 0.693148 + (r - 1) := by nlinarith [log2_bounds.2, Real.log_le_sub_one_of_pos hr, Nat.cast_nonneg (α := ℝ) k]

private lemma log_ub_rat {x : ℝ} {k : ℕ} {hi : ℝ} (hx : 0 < x) (h1 : (2 : ℝ) ^ k < x) (h2 : x ≤ (2 : ℝ) ^ k * 2)
    (hhi : (k : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 2))) ≤ hi) :
    log x ≤ hi := by
  set t := (x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hb := (log_one_add_div_one_sub_bounds ht0 ht1).2
  have hrat : (1 + t) / (1 - t) = x / (2 : ℝ) ^ k := by dsimp [t]; field_simp; ring
  rw [hrat, Real.log_div hx.ne' (by positivity), Real.log_pow] at hb
  nlinarith [log2_bounds.2, Nat.cast_nonneg (α := ℝ) k]

private def msLogLo : ℕ → ℝ
  | 1 => 0 | 2 => 0.693 | 3 => 1.098 | 4 => 1.386 | 5 => 1.609
  | 7 => 1.945 | 8 => 2.079 | 9 => 2.197 | 10 => 2.302 | 11 => 2.397
  | 13 => 2.564 | 14 => 2.639 | 16 => 2.772 | _ => 0

private lemma ms_term_sub {lo hi a c Lhi : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hlo_pos : 0 < lo) (hlohi : lo ≤ hi) (hLhi : log hi ≤ Lhi)
    (_hlm_nn : 0 ≤ msLogLo m) (hlm : msLogLo m ≤ log (m : ℝ))
    (hlog_pos : 0 < log (hi / (m : ℝ))) (hdn : 0 ≤ 1 - (m : ℝ) * a / lo) (hc : 0 < c) :
    (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m)) ≤
    (c / (m : ℝ)) * (1 + log (m : ℝ) / log (hi / (m : ℝ))) * (1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos hlohi
  have hlog_le : log (hi / (m : ℝ)) ≤ Lhi - msLogLo m := by
    rw [Real.log_div hhi_pos.ne' hm_pos.ne']; linarith
  have hL_sub_pos : 0 < Lhi - msLogLo m := lt_of_lt_of_le hlog_pos hlog_le
  have hf1 : 1 + msLogLo m / (Lhi - msLogLo m) ≤ 1 + log (m : ℝ) / log (hi / (m : ℝ)) := by
    have := div_le_div₀ (Real.log_nonneg (by exact_mod_cast hm)) hlm hlog_pos hlog_le
    linarith
  have hf2 : 1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m) ≤ 1 + (1 - (m : ℝ) * a / lo) / log (hi / (m : ℝ)) := by
    have := div_le_div_of_nonneg_left hdn hlog_pos hlog_le
    linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by positivity)) hf2 (by positivity) (by positivity)

private lemma log_ms_bounds_lo :
    (0.693 : ℝ) ≤ log 2 ∧ (1.098 : ℝ) ≤ log 3 ∧ (1.386 : ℝ) ≤ log 4 ∧ (1.609 : ℝ) ≤ log 5 ∧
    (1.945 : ℝ) ≤ log 7 ∧ (2.079 : ℝ) ≤ log 8 ∧ (2.197 : ℝ) ≤ log 9 ∧ (2.302 : ℝ) ≤ log 10 ∧
    (2.397 : ℝ) ≤ log 11 ∧ (2.564 : ℝ) ≤ log 13 ∧ (2.639 : ℝ) ≤ log 14 ∧ (2.772 : ℝ) ≤ log 16 := by
  have h2 := log2_bounds.1; have h3 := log3_bounds.1; have h5 := log5_bounds.1
  have h4 : (1.386 : ℝ) ≤ log 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h8 : (2.079 : ℝ) ≤ log 8 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have h9 : (2.197 : ℝ) ≤ log 9 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h10 : (2.302 : ℝ) ≤ log 10 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have h16 : (2.772 : ℝ) ≤ log 16 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
  have h7 : (1.9459 : ℝ) ≤ log 7 := log_nat_ge_of_pow2 (n := 7) (k := 2) (t := 3 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : (2.397 : ℝ) ≤ log 11 := log_nat_ge_of_pow2 (n := 11) (k := 3) (t := 3 / 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (2.564 : ℝ) ≤ log 13 := log_nat_ge_of_pow2 (n := 13) (k := 3) (t := 5 / 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : (2.639 : ℝ) ≤ log 14 := by rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith, h4, by linarith, by linarith, h8, h9, h10, h11, h13, h14, h16⟩

private lemma msLogLo_le_log {m : ℕ} (hm : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) :
    0 ≤ msLogLo m ∧ msLogLo m ≤ log (m : ℝ) := by
  obtain ⟨h2,h3,h4,h5,h7,h8,h9,h10,h11,h13,h14,h16⟩ := log_ms_bounds_lo
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [msLogLo] <;> norm_num at * <;> linarith

private lemma G_ge_ms5_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 5)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 49 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms5 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> omega
    have hm16 : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have ⟨hnn, hle⟩ := msLogLo_le_log hm16
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 5 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 49 * (log lo / lo) ≤ 49 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms9_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 10)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 4241 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms9 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 10 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have hm16 : m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    have ⟨hnn, hle⟩ := msLogLo_le_log hm16
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 10 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 4241 * (log lo / lo) ≤ 4241 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms13_step {lo hi a c Lhi Llo val z : ℝ} (ha : 2 ≤ a) (hc : 0 < c)
    (hlo : lo ≤ exp (exp z)) (hhi : exp (exp z) ≤ hi) (ham : a ≤ lo / 16)
    (hlo_pos : 0 < lo) (hLhi : log hi ≤ Lhi) (hLlo : log lo ≤ Llo)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t)
    (hval : val ≤ (∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ),
        (c / (m : ℝ)) * (1 + msLogLo m / (Lhi - msLogLo m)) * (1 + (1 - (m : ℝ) * a / lo) / (Lhi - msLogLo m))) - 948359 * (Llo / lo)) :
    val ≤ G z := by
  refine G_ge_ms13 ha hc hlo hhi ham hθ ?_
  have hs := Finset.sum_le_sum (s := ({1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16} : Finset ℕ)) fun m hm => by
    have hb : 1 ≤ m ∧ m ≤ 16 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have ⟨hnn, hle⟩ := msLogLo_le_log hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hb.1
    have hlo_ge : 16 * a ≤ lo := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp ham]
    have hlog_pos : 0 < log (hi / (m : ℝ)) := Real.log_pos (by
      have hm16 : (m : ℝ) ≤ 16 := by exact_mod_cast hb.2
      rw [lt_div_iff₀ hm_pos]; linarith [hlo.trans hhi])
    have hdn : 0 ≤ 1 - (m : ℝ) * a / lo := by
      have hm16 : (m : ℝ) ≤ 16 := by exact_mod_cast hb.2
      rw [sub_nonneg, div_le_one hlo_pos]; nlinarith
    exact ms_term_sub hb.1 hlo_pos (hlo.trans hhi) hLhi hnn hle hlog_pos hdn hc
  have hpen : 948359 * (log lo / lo) ≤ 948359 * (Llo / lo) := by gcongr
  linarith

private lemma G_ge_ms5_12497 {z : ℝ} (hlo : (12497 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 25000) : (2.01 : ℝ) ≤ G z := by
  have hLhi : log (25000 : ℝ) ≤ 10.127 := log_ub_rat (x := 25000) (k := 14) (hi := 10.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (12497 : ℝ) ≤ 9.435 := log_ub_rat (x := 12497) (k := 13) (hi := 9.435) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 2000) (c := 0.79) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_079 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms5_25000 {z : ℝ} (hlo : (25000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 40000) : (2.14 : ℝ) ≤ G z := by
  have hLhi : log (40000 : ℝ) ≤ 10.597 := log_ub_rat (x := 40000) (k := 15) (hi := 10.597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (25000 : ℝ) ≤ 10.127 := log_ub_rat (x := 25000) (k := 14) (hi := 10.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 4000) (c := 0.84) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_084 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms5_40000 {z : ℝ} (hlo : (40000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 100000) : (2.16 : ℝ) ≤ G z := by
  have hLhi : log (100000 : ℝ) ≤ 11.514 := log_ub_rat (x := 100000) (k := 16) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (40000 : ℝ) ≤ 10.597 := log_ub_rat (x := 40000) (k := 15) (hi := 10.597) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms5_step (a := 5000) (c := 0.85) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_085 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_100000 {z : ℝ} (hlo : (100000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 160000) : (2.25 : ℝ) ≤ G z := by
  have hLhi : log (160000 : ℝ) ≤ 11.984 := log_ub_rat (x := 160000) (k := 17) (hi := 11.984) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (100000 : ℝ) ≤ 11.514 := log_ub_rat (x := 100000) (k := 16) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 6000) (c := 0.86) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_086 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_160000 {z : ℝ} (hlo : (160000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 300000) : (2.45 : ℝ) ≤ G z := by
  have hLhi : log (300000 : ℝ) ≤ 12.612 := log_ub_rat (x := 300000) (k := 18) (hi := 12.612) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (160000 : ℝ) ≤ 11.984 := log_ub_rat (x := 160000) (k := 17) (hi := 11.984) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 10000) (c := 0.875) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0875 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_300000 {z : ℝ} (hlo : (300000 : ℝ) ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 6) : (2.60 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 6) ≤ 13.816 := log_ub_rat (x := 10 ^ 6) (k := 19) (hi := 13.816) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log (300000 : ℝ) ≤ 12.612 := log_ub_rat (x := 300000) (k := 18) (hi := 12.612) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 20000) (c := 0.89) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_089 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_1e6 {z : ℝ} (hlo : (10 : ℝ) ^ 6 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 7) : (2.72 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 7) ≤ 16.119 := log_ub_rat (x := 10 ^ 7) (k := 23) (hi := 16.119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 6) ≤ 13.816 := log_ub_rat (x := 10 ^ 6) (k := 19) (hi := 13.816) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 50000) (c := 0.905) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0905 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms9_1e7 {z : ℝ} (hlo : (10 : ℝ) ^ 7 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 8) : (2.74 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 8) ≤ 18.421 := log_ub_rat (x := 10 ^ 8) (k := 26) (hi := 18.421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 7) ≤ 16.119 := log_ub_rat (x := 10 ^ 7) (k := 23) (hi := 16.119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms9_step (a := 10 ^ 6) (c := 0.918) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0918 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_1e8 {z : ℝ} (hlo : (10 : ℝ) ^ 8 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 3 * 10 ^ 8) : (2.91 : ℝ) ≤ G z := by
  have hLhi : log ((3 : ℝ) * 10 ^ 8) ≤ 19.520 := log_ub_rat (x := 3 * 10 ^ 8) (k := 28) (hi := 19.520) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 8) ≤ 18.421 := log_ub_rat (x := 10 ^ 8) (k := 26) (hi := 18.421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 6) (c := 0.918) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0918 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_3e8 {z : ℝ} (hlo : (3 : ℝ) * 10 ^ 8 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 10 ^ 9) : (3.02 : ℝ) ≤ G z := by
  have hLhi : log ((10 : ℝ) ^ 9) ≤ 20.724 := log_ub_rat (x := 10 ^ 9) (k := 29) (hi := 20.724) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((3 : ℝ) * 10 ^ 8) ≤ 19.520 := log_ub_rat (x := 3 * 10 ^ 8) (k := 28) (hi := 19.520) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 7) (c := 0.919) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0919 ht) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

private lemma G_ge_ms13_1e9 {z : ℝ} (hlo : (10 : ℝ) ^ 9 ≤ exp (exp z)) (hhi : exp (exp z) ≤ 2 * 10 ^ 9) : (3.04 : ℝ) ≤ G z := by
  have hLhi : log ((2 : ℝ) * 10 ^ 9) ≤ 21.417 := log_ub_rat (x := 2 * 10 ^ 9) (k := 30) (hi := 21.417) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLlo : log ((10 : ℝ) ^ 9) ≤ 20.724 := log_ub_rat (x := 10 ^ 9) (k := 29) (hi := 20.724) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine G_ge_ms13_step (a := 10 ^ 7) (c := 0.919) (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) hLhi hLlo (fun _ ht => theta_ge_0919 (by linarith)) ?_
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4,5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (4:ℕ) ∉ ({5,7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (7:ℕ) ∉ ({8,9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (8:ℕ) ∉ ({9,10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (9:ℕ) ∉ ({10,11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (10:ℕ) ∉ ({11,13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (13:ℕ) ∉ ({14,16}:Finset ℕ)),
    Finset.sum_insert (by decide : (14:ℕ) ∉ ({16}:Finset ℕ)), Finset.sum_singleton, msLogLo]
  norm_num

/-- Global lower bound `G z ≥ 2` for all `z ≥ 1`. -/
theorem G_ge_2_of_ge_one {z : ℝ} (hz : 1 ≤ z) : (2 : ℝ) ≤ G z := by
  have h16 : ∀ w : ℝ, 1 ≤ w → w ≤ 6.5 → (2 : ℝ) ≤ G w := by
    intro w hw1 _
    by_cases h1 : exp (exp w) ≤ 132
    · exact G_ge_2_of_15_to_132 hw1 h1
    by_cases h2 : exp (exp w) ≤ 12497
    · exact G_ge_2_of_132_to_12497 (le_of_not_ge h1) h2
    by_cases h3 : exp (exp w) ≤ 25000
    · linarith [G_ge_ms5_12497 (le_of_not_ge h2) h3]
    by_cases h4 : exp (exp w) ≤ 40000
    · linarith [G_ge_ms5_25000 (le_of_not_ge h3) h4]
    by_cases h5 : exp (exp w) ≤ 100000
    · linarith [G_ge_ms5_40000 (le_of_not_ge h4) h5]
    by_cases h6 : exp (exp w) ≤ 160000
    · linarith [G_ge_ms9_100000 (le_of_not_ge h5) h6]
    by_cases h7 : exp (exp w) ≤ 300000
    · linarith [G_ge_ms9_160000 (le_of_not_ge h6) h7]
    by_cases h8 : exp (exp w) ≤ 10 ^ 6
    · linarith [G_ge_ms9_300000 (le_of_not_ge h7) h8]
    by_cases h9 : exp (exp w) ≤ 10 ^ 7
    · linarith [G_ge_ms9_1e6 (le_of_not_ge h8) h9]
    by_cases h10 : exp (exp w) ≤ 10 ^ 8
    · linarith [G_ge_ms9_1e7 (le_of_not_ge h9) h10]
    by_cases h11 : exp (exp w) ≤ 3 * 10 ^ 8
    · linarith [G_ge_ms13_1e8 (le_of_not_ge h10) h11]
    by_cases h12 : exp (exp w) ≤ 10 ^ 9
    · linarith [G_ge_ms13_3e8 (le_of_not_ge h11) h12]
    by_cases h13 : exp (exp w) ≤ 2 * 10 ^ 9
    · linarith [G_ge_ms13_1e9 (le_of_not_ge h12) h13]
    linarith [G_ge_ms13_inf (le_of_not_ge h13)]
  -- Bootstrap [6, ∞) by contradiction using infimum of bad set!
  by_contra hbad
  set S : Set ℝ := {w : ℝ | 1 ≤ w ∧ G w < 2}
  have hne : S.Nonempty := ⟨z, hz, lt_of_not_ge hbad⟩
  have hbdd : BddBelow S := ⟨1, fun _ hw => hw.1⟩
  set w₀ := sInf S
  have hw₀_ge6 : 6.5 ≤ w₀ := by
    by_contra hlt; push Not at hlt
    obtain ⟨w, hwS, hww⟩ := exists_lt_of_csInf_lt hne hlt
    linarith [h16 w hwS.1 hww.le, hwS.2]
  obtain ⟨w, hwS, hww⟩ := exists_lt_of_csInf_lt hne (by linarith : w₀ < w₀ + 1 / 2)
  have hw_ge6 : 6.5 ≤ w := hw₀_ge6.trans (csInf_le hbdd hwS)
  have hlog_lt : log (w - 1 / 2) < w₀ := by
    have h1 : log (w - 1 / 2) ≤ w - 1 := by linarith [Real.log_le_sub_one_of_pos (x := w - 1 / 2) (by linarith)]
    linarith
  have hlog_ge1 : 1 ≤ log (w - 1 / 2) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hall : ∀ t ∈ Set.Icc (1 : ℝ) (log (w - 1 / 2)), (2 : ℝ) ≤ G t := by
    intro t ht; by_contra htbad; push Not at htbad
    have : w₀ ≤ t := csInf_le hbdd ⟨ht.1, htbad⟩
    linarith [ht.2]
  have hIG : 2.20 + 2 * (log (w - 1 / 2) - 1) ≤ IG (log (w - 1 / 2)) := by
    unfold IG
    have h := intervalIntegral.integral_mono_on hlog_ge1 intervalIntegrable_const (G_intervalIntegrable 1 (log (w - 1 / 2))) hall
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hlog55 : (1.7 : ℝ) ≤ log (w - 1 / 2) :=
    (by
      -- 5.5 / 4 = 1.375, t = 0.375 / 2.375 = 3 / 19
      have hb := (log_one_add_div_one_sub_bounds (t := (3 : ℝ) / 19) (by norm_num) (by norm_num)).1
      rw [show (1 + (3 : ℝ) / 19) / (1 - 3 / 19) = 5.5 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hb
      push_cast at hb; linarith [log2_bounds.1] : (1.7 : ℝ) ≤ log 5.5).trans (Real.log_le_log (by norm_num) (by linarith))
  have hGw := G_ge_092_IG hw_ge6
  linarith [hwS.2]

private lemma IG_ge_linear_global {w : ℝ} (hw : 1 ≤ w) : 2 * w + 0.20 ≤ IG w := by
  have h := IG_seg_step hw (c := 2) fun t ht _ => G_ge_2_of_ge_one ht
  have h1 : IG 1 = 2.20 := by unfold IG; simp
  linarith

private lemma G_ge_2_log_of_40 {z : ℝ} (hz : 40 ≤ z) : 2 * log z ≤ G z := by
  have h1 := G_ge_IG hz
  have h2 := IG_ge_linear_global (w := log (z - 1 / 2))
    ((Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9]))
  have hdiff : log z - log (z - 1 / 2) ≤ 0.1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h3 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
    have hne : z - 1 / 2 ≠ 0 := by linarith
    have h4 : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
      have hne2 : z * 2 - 1 ≠ 0 := by linarith
      field_simp [hne, hne2]; ring
    rw [h4] at h3
    have h5 : (0.5 : ℝ) / (z - 1 / 2) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  linarith

/-- Helper: `log (log x)` bounds via `x ≤ exp (exp b)` and `exp (exp a) ≤ x`. -/
private lemma log_log_bounds {x a b : ℝ} (ha : 0 < x) (h1 : exp (exp a) ≤ x) (h2 : x ≤ exp (exp b)) :
    a ≤ log (log x) ∧ log (log x) ≤ b :=
  ⟨by rw [← Real.log_exp a]
      exact Real.log_le_log (Real.exp_pos a) (by rw [← Real.log_exp (exp a)]; exact Real.log_le_log (Real.exp_pos _) h1),
   by rw [← Real.log_exp b, ← Real.log_exp (exp b)]
      exact Real.log_le_log (Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos a)) h1))
        (Real.log_le_log ha h2)⟩

/-- Helper to evaluate `IG` lower bound across a rational checkpoint chain on `[1, 6]`. -/
private lemma log_rat_bounds {x : ℝ} {k : ℕ} {lo hi : ℝ} (hx : 0 < x)
    (h1 : (2 : ℝ) ^ k < x) (h2 : x ≤ (2 : ℝ) ^ k * 2)
    (hlo : lo ≤ (k : ℝ) * 0.693147 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5))
    (hhi : (k : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)) ^ 2))) ≤ hi) :
    lo ≤ log x ∧ log x ≤ hi := by
  set t := (x - (2 : ℝ) ^ k) / (x + (2 : ℝ) ^ k)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hb := log_one_add_div_one_sub_bounds ht0 ht1
  have hrat : (1 + t) / (1 - t) = x / (2 : ℝ) ^ k := by dsimp [t]; field_simp; ring
  rw [hrat, Real.log_div hx.ne' (by positivity), Real.log_pow] at hb
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2_lo : (k : ℝ) * 0.693147 ≤ (k : ℝ) * log 2 := mul_le_mul_of_nonneg_left log2_bounds.1.le hk_nn
  have hk2_hi : (k : ℝ) * log 2 ≤ (k : ℝ) * 0.693148 := mul_le_mul_of_nonneg_left log2_bounds.2.le hk_nn
  have h7_nn : 0 ≤ t ^ 7 / 7 := div_nonneg (pow_nonneg ht0.le 7) (by norm_num)
  dsimp only [t] at hb h7_nn
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma log_log_rat_bounds {x lo1 hi1 z1 z2 : ℝ} {k1 k2 : ℕ}
    (hx : 0 < x) (h1a : (2 : ℝ) ^ k1 < x) (h1b : x ≤ (2 : ℝ) ^ k1 * 2)
    (h1lo : lo1 ≤ (k1 : ℝ) * 0.693147 + 2 * (((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 5 / 5))
    (h1hi : (k1 : ℝ) * 0.693148 + 2 * (((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 3 / 3 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 5 / 5 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 7 / 7 + ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 9 / (9 * (1 - ((x - (2 : ℝ) ^ k1) / (x + (2 : ℝ) ^ k1)) ^ 2))) ≤ hi1)
    (hl1_pos : 0 < lo1) (h2a : (2 : ℝ) ^ k2 < lo1) (h2b : hi1 ≤ (2 : ℝ) ^ k2 * 2)
    (hlo1_hi1 : lo1 ≤ hi1)
    (h2lo : z1 ≤ (k2 : ℝ) * 0.693147 + 2 * (((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) + ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 3 / 3 + ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 5 / 5))
    (h2hi : (k2 : ℝ) * 0.693148 + 2 * (((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 3 / 3 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 5 / 5 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 7 / 7 + ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 9 / (9 * (1 - ((hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) ^ 2))) ≤ z2) :
    z1 ≤ log (log x) ∧ log (log x) ≤ z2 := by
  have hl := log_rat_bounds hx h1a h1b h1lo h1hi
  have hz_lo : z1 ≤ log lo1 := by
    have ht0 : 0 < (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2) := div_pos (by linarith) (by positivity)
    have ht1 : (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hb := (log_one_add_div_one_sub_bounds ht0 ht1).1
    have hrat : (1 + (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) / (1 - (lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) = lo1 / (2 : ℝ) ^ k2 := by field_simp; ring
    rw [hrat, Real.log_div hl1_pos.ne' (by positivity), Real.log_pow] at hb
    have hk2 : (k2 : ℝ) * 0.693147 ≤ (k2 : ℝ) * log 2 := mul_le_mul_of_nonneg_left log2_bounds.1.le (Nat.cast_nonneg k2)
    have h7_nn : 0 ≤ ((lo1 - (2 : ℝ) ^ k2) / (lo1 + (2 : ℝ) ^ k2)) ^ 7 / 7 := div_nonneg (pow_nonneg ht0.le 7) (by norm_num)
    linarith
  have hz_hi : log hi1 ≤ z2 := by
    have hhi_pos : 0 < hi1 := lt_of_lt_of_le hl1_pos hlo1_hi1
    have ht0 : 0 < (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2) := div_pos (by linarith) (by positivity)
    have ht1 : (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hb := (log_one_add_div_one_sub_bounds ht0 ht1).2
    have hrat : (1 + (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) / (1 - (hi1 - (2 : ℝ) ^ k2) / (hi1 + (2 : ℝ) ^ k2)) = hi1 / (2 : ℝ) ^ k2 := by field_simp; ring
    rw [hrat, Real.log_div hhi_pos.ne' (by positivity), Real.log_pow] at hb
    have hk2 : (k2 : ℝ) * log 2 ≤ (k2 : ℝ) * 0.693148 := mul_le_mul_of_nonneg_left log2_bounds.2.le (Nat.cast_nonneg k2)
    linarith
  exact ⟨hz_lo.trans (Real.log_le_log hl1_pos hl.1), (Real.log_le_log (lt_of_lt_of_le hl1_pos hl.1) hl.2).trans hz_hi⟩

private lemma hz_brk_12497 : (2.2441 : ℝ) ≤ log (log 12497) ∧ log (log 12497) ≤ 2.2445 :=
  log_log_rat_bounds (x := 12497) (k1 := 13) (lo1 := 9.433) (hi1 := 9.435) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_25k : (2.3150 : ℝ) ≤ log (log 25000) ∧ log (log 25000) ≤ 2.3154 :=
  log_log_rat_bounds (x := 25000) (k1 := 14) (lo1 := 10.126) (hi1 := 10.127) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_40k : (2.3604 : ℝ) ≤ log (log 40000) ∧ log (log 40000) ≤ 2.3607 :=
  log_log_rat_bounds (x := 40000) (k1 := 15) (lo1 := 10.596) (hi1 := 10.597) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_100k : (2.4433 : ℝ) ≤ log (log 100000) ∧ log (log 100000) ≤ 2.4437 :=
  log_log_rat_bounds (x := 100000) (k1 := 16) (lo1 := 11.512) (hi1 := 11.514) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_160k : (2.4834 : ℝ) ≤ log (log 160000) ∧ log (log 160000) ≤ 2.4837 :=
  log_log_rat_bounds (x := 160000) (k1 := 17) (lo1 := 11.982) (hi1 := 11.984) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_300k : (2.5345 : ℝ) ≤ log (log 300000) ∧ log (log 300000) ≤ 2.5348 :=
  log_log_rat_bounds (x := 300000) (k1 := 18) (lo1 := 12.611) (hi1 := 12.612) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e6 : (2.6257 : ℝ) ≤ log (log (10 ^ 6)) ∧ log (log (10 ^ 6)) ≤ 2.6259 :=
  log_log_rat_bounds (x := 10 ^ 6) (k1 := 19) (lo1 := 13.815) (hi1 := 13.816) (k2 := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e7 : (2.7798 : ℝ) ≤ log (log (10 ^ 7)) ∧ log (log (10 ^ 7)) ≤ 2.7801 :=
  log_log_rat_bounds (x := 10 ^ 7) (k1 := 23) (lo1 := 16.118) (hi1 := 16.119) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e8 : (2.9134 : ℝ) ≤ log (log (10 ^ 8)) ∧ log (log (10 ^ 8)) ≤ 2.9136 :=
  log_log_rat_bounds (x := 10 ^ 8) (k1 := 26) (lo1 := 18.420) (hi1 := 18.421) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_3e8 : (2.9713 : ℝ) ≤ log (log (3 * 10 ^ 8)) ∧ log (log (3 * 10 ^ 8)) ≤ 2.9716 :=
  log_log_rat_bounds (x := 3 * 10 ^ 8) (k1 := 28) (lo1 := 19.519) (hi1 := 19.520) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_1e9 : (3.0312 : ℝ) ≤ log (log (10 ^ 9)) ∧ log (log (10 ^ 9)) ≤ 3.0314 :=
  log_log_rat_bounds (x := 10 ^ 9) (k1 := 29) (lo1 := 20.723) (hi1 := 20.724) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hz_brk_2e9 : (3.0641 : ℝ) ≤ log (log (2 * 10 ^ 9)) ∧ log (log (2 * 10 ^ 9)) ≤ 3.0643 :=
  log_log_rat_bounds (x := 2 * 10 ^ 9) (k1 := 30) (lo1 := 21.416) (hi1 := 21.417) (k2 := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma IG_piecewise_bounds :
    (∀ w : ℝ, 1.70 ≤ w → w ≤ log (log 100000) → 0.19 + 2.00 * w ≤ IG w) ∧
    (∀ w : ℝ, log (log 100000) ≤ w → w ≤ log (log (10 ^ 8)) → -1.23 + 2.58 * w ≤ IG w) ∧
    (∀ w : ℝ, log (log (10 ^ 8)) ≤ w → w ≤ 6.5 → -1.85 + 2.81 * w ≤ IG w) := by
  -- Use exact rational brackets for z_i = log (log x_i)!
  let z_ : ℝ → ℝ := fun x => log (log x)
  have hz_log : ∀ (x : ℝ), 1 < x → exp (exp (z_ x)) = x := fun x hx => by
    dsimp [z_]; rw [Real.exp_log (Real.log_pos hx), Real.exp_log (by linarith)]
  have hz_mono : ∀ {x y : ℝ}, 1 < x → x ≤ y → z_ x ≤ z_ y := fun hx hxy =>
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxy)
  have hz_ge1 : ∀ {x : ℝ}, exp (exp 1) ≤ x → 1 ≤ z_ x := fun hx => by
    dsimp [z_]; exact (Real.le_log_iff_exp_le (Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (exp 1)]) hx))).mpr
      ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx)
  -- Helper for linear lower bound on a constant-G segment: IG(w) ≥ IG(a) + c*(w-a)
  have hseg : ∀ {a b c w : ℝ}, a ≤ w → w ≤ b → (∀ t, a ≤ t → t ≤ b → c ≤ G t) → IG a + c * (w - a) ≤ IG w :=
    fun haw _ hc => IG_seg_step haw (fun t h1 h2 => hc t h1 (h2.trans (by assumption)))
  have hG_seg : ∀ (x1 x2 c : ℝ), 1 < x1 → x1 ≤ x2 →
      (∀ t : ℝ, x1 ≤ exp (exp t) → exp (exp t) ≤ x2 → c ≤ G t) →
      ∀ t : ℝ, z_ x1 ≤ t → t ≤ z_ x2 → c ≤ G t := by
    intro x1 x2 c hx1 _ hG t h1 h2
    refine hG t ?_ ?_
    · rw [← hz_log x1 hx1]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1)
    · rw [← hz_log x2 (lt_of_lt_of_le hx1 ‹_›)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h2)
  have hz_25k := hz_brk_25k
  have hz_40k := hz_brk_40k
  have hz_100k := hz_brk_100k
  have hz_160k := hz_brk_160k
  have hz_300k := hz_brk_300k
  have hz_1e6 := hz_brk_1e6
  have hz_1e7 := hz_brk_1e7
  have hz_1e8 := hz_brk_1e8
  have hz_3e8 := hz_brk_3e8
  have hz_1e9 := hz_brk_1e9
  have hz_2e9 := hz_brk_2e9
  have h_12497 := hz_brk_12497
  have hz_12497 : (2.2441 : ℝ) ≤ z_ 12497 ∧ z_ 12497 ≤ 2.2445 := h_12497
  have h1_le_12497 : (1 : ℝ) ≤ z_ 12497 := by linarith [hz_12497.1]
  -- Chain IG across breakpoints!
  have hIG_12497 : 2.20 + 2.00 * (z_ 12497 - 1) ≤ IG (z_ 12497) := by
    have h := IG_seg_step h1_le_12497 (c := 2) fun t ht1 _ => G_ge_2_of_ge_one ht1
    have h1 : IG 1 = 2.20 := by unfold IG; simp
    linarith
  have hIG_25k_s : ∀ w, z_ 12497 ≤ w → w ≤ z_ 25000 → IG (z_ 12497) + 2.01 * (w - z_ 12497) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_12497
      (by rw [← hz_log 12497 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 25000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_25k : IG (z_ 12497) + 2.01 * (z_ 25000 - z_ 12497) ≤ IG (z_ 25000) := hIG_25k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_40k_s : ∀ w, z_ 25000 ≤ w → w ≤ z_ 40000 → IG (z_ 25000) + 2.14 * (w - z_ 25000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_25000
      (by rw [← hz_log 25000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 40000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_40k : IG (z_ 25000) + 2.14 * (z_ 40000 - z_ 25000) ≤ IG (z_ 40000) := hIG_40k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_100k_s : ∀ w, z_ 40000 ≤ w → w ≤ z_ 100000 → IG (z_ 40000) + 2.16 * (w - z_ 40000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms5_40000
      (by rw [← hz_log 40000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 100000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_100k : IG (z_ 40000) + 2.16 * (z_ 100000 - z_ 40000) ≤ IG (z_ 100000) := hIG_100k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_160k_s : ∀ w, z_ 100000 ≤ w → w ≤ z_ 160000 → IG (z_ 100000) + 2.25 * (w - z_ 100000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_100000
      (by rw [← hz_log 100000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 160000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_160k : IG (z_ 100000) + 2.25 * (z_ 160000 - z_ 100000) ≤ IG (z_ 160000) := hIG_160k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_300k_s : ∀ w, z_ 160000 ≤ w → w ≤ z_ 300000 → IG (z_ 160000) + 2.45 * (w - z_ 160000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_160000
      (by rw [← hz_log 160000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log 300000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_300k : IG (z_ 160000) + 2.45 * (z_ 300000 - z_ 160000) ≤ IG (z_ 300000) := hIG_300k_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e6_s : ∀ w, z_ 300000 ≤ w → w ≤ z_ (10 ^ 6) → IG (z_ 300000) + 2.60 * (w - z_ 300000) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_300000
      (by rw [← hz_log 300000 (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 6) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e6 : IG (z_ 300000) + 2.60 * (z_ (10 ^ 6) - z_ 300000) ≤ IG (z_ (10 ^ 6)) := hIG_1e6_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e7_s : ∀ w, z_ (10 ^ 6) ≤ w → w ≤ z_ (10 ^ 7) → IG (z_ (10 ^ 6)) + 2.72 * (w - z_ (10 ^ 6)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_1e6
      (by rw [← hz_log (10 ^ 6) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 7) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e7 : IG (z_ (10 ^ 6)) + 2.72 * (z_ (10 ^ 7) - z_ (10 ^ 6)) ≤ IG (z_ (10 ^ 7)) := hIG_1e7_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e8_s : ∀ w, z_ (10 ^ 7) ≤ w → w ≤ z_ (10 ^ 8) → IG (z_ (10 ^ 7)) + 2.74 * (w - z_ (10 ^ 7)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms9_1e7
      (by rw [← hz_log (10 ^ 7) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e8 : IG (z_ (10 ^ 7)) + 2.74 * (z_ (10 ^ 8) - z_ (10 ^ 7)) ≤ IG (z_ (10 ^ 8)) := hIG_1e8_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_3e8_s : ∀ w, z_ (10 ^ 8) ≤ w → w ≤ z_ (3 * 10 ^ 8) → IG (z_ (10 ^ 8)) + 2.91 * (w - z_ (10 ^ 8)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_1e8
      (by rw [← hz_log (10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (3 * 10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_3e8 : IG (z_ (10 ^ 8)) + 2.91 * (z_ (3 * 10 ^ 8) - z_ (10 ^ 8)) ≤ IG (z_ (3 * 10 ^ 8)) := hIG_3e8_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_1e9_s : ∀ w, z_ (3 * 10 ^ 8) ≤ w → w ≤ z_ (10 ^ 9) → IG (z_ (3 * 10 ^ 8)) + 3.02 * (w - z_ (3 * 10 ^ 8)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_3e8
      (by rw [← hz_log (3 * 10 ^ 8) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_1e9 : IG (z_ (3 * 10 ^ 8)) + 3.02 * (z_ (10 ^ 9) - z_ (3 * 10 ^ 8)) ≤ IG (z_ (10 ^ 9)) := hIG_1e9_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_2e9_s : ∀ w, z_ (10 ^ 9) ≤ w → w ≤ z_ (2 * 10 ^ 9) → IG (z_ (10 ^ 9)) + 3.04 * (w - z_ (10 ^ 9)) ≤ IG w :=
    fun w h1 h2 => IG_seg_step h1 fun t ht1 ht2 => G_ge_ms13_1e9
      (by rw [← hz_log (10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
      (by rw [← hz_log (2 * 10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (ht2.trans h2)))
  have hIG_2e9 : IG (z_ (10 ^ 9)) + 3.04 * (z_ (2 * 10 ^ 9) - z_ (10 ^ 9)) ≤ IG (z_ (2 * 10 ^ 9)) := hIG_2e9_s _ (hz_mono (by norm_num) (by norm_num)) le_rfl
  have hIG_inf_s : ∀ w, z_ (2 * 10 ^ 9) ≤ w → IG (z_ (2 * 10 ^ 9)) + 2.81 * (w - z_ (2 * 10 ^ 9)) ≤ IG w :=
    fun w h1 => IG_seg_step h1 fun t ht1 _ => G_ge_ms13_inf
      (by rw [← hz_log (2 * 10 ^ 9) (by norm_num)]; exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ht1))
  -- Explicit chained running lower bounds (Python-verified)
  have hv_12497 : 4.6882 ≤ IG (z_ 12497) := by linarith [hIG_12497, hz_12497.1]
  have hv_25k : 4.8299 ≤ IG (z_ 25000) := by linarith [hIG_25k, hv_12497, hz_12497.2, hz_25k.1]
  have hv_40k : 4.9262 ≤ IG (z_ 40000) := by linarith [hIG_40k, hv_25k, hz_25k.2, hz_40k.1]
  have hv_100k : 5.1046 ≤ IG (z_ 100000) := by linarith [hIG_100k, hv_40k, hz_40k.2, hz_100k.1]
  have hv_160k : 5.1939 ≤ IG (z_ 160000) := by linarith [hIG_160k, hv_100k, hz_100k.2, hz_160k.1]
  have hv_300k : 5.3183 ≤ IG (z_ 300000) := by linarith [hIG_300k, hv_160k, hz_160k.2, hz_300k.1]
  have hv_1e6 : 5.5546 ≤ IG (z_ (10 ^ 6)) := by linarith [hIG_1e6, hv_300k, hz_300k.2, hz_1e6.1]
  have hv_1e7 : 5.9732 ≤ IG (z_ (10 ^ 7)) := by linarith [hIG_1e7, hv_1e6, hz_1e6.2, hz_1e7.1]
  have hv_1e8 : 6.3384 ≤ IG (z_ (10 ^ 8)) := by linarith [hIG_1e8, hv_1e7, hz_1e7.2, hz_1e8.1]
  have hv_3e8 : 6.5063 ≤ IG (z_ (3 * 10 ^ 8)) := by linarith [hIG_3e8, hv_1e8, hz_1e8.2, hz_3e8.1]
  have hv_1e9 : 6.6862 ≤ IG (z_ (10 ^ 9)) := by linarith [hIG_1e9, hv_3e8, hz_3e8.2, hz_1e9.1]
  have hv_2e9 : 6.7856 ≤ IG (z_ (2 * 10 ^ 9)) := by linarith [hIG_2e9, hv_1e9, hz_1e9.2, hz_2e9.1]
  -- Prove L1, L2, L3! (unfold `z_` explicitly so `linarith` sees exact `log (log ...)` terms)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ 12497
    · linarith [IG_ge_linear_global (w := w) (by linarith)]
    by_cases h2 : w ≤ z_ 25000
    · linarith [hIG_25k_s w (le_of_not_ge h1) h2, hv_12497, hz_12497.2]
    by_cases h3 : w ≤ z_ 40000
    · linarith [hIG_40k_s w (le_of_not_ge h2) h3, hv_25k, hz_25k.2]
    · linarith [hIG_100k_s w (le_of_not_ge h3) hw2, hv_40k, hz_40k.2]
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ 160000
    · linarith [hIG_160k_s w hw1 h1, hv_100k, hz_100k.2]
    by_cases h2 : w ≤ z_ 300000
    · linarith [hIG_300k_s w (le_of_not_ge h1) h2, hv_160k, hz_160k.2]
    by_cases h3 : w ≤ z_ (10 ^ 6)
    · linarith [hIG_1e6_s w (le_of_not_ge h2) h3, hv_300k, hz_300k.2]
    by_cases h4 : w ≤ z_ (10 ^ 7)
    · linarith [hIG_1e7_s w (le_of_not_ge h3) h4, hv_1e6, hz_1e6.2]
    · have hw' : z_ (10 ^ 7) ≤ w := le_of_not_ge h4
      have hseg := hIG_1e8_s w hw' hw2
      have hzu : z_ (10 ^ 7) ≤ 2.7801 := hz_1e7.2
      calc (-1.23 : ℝ) + 2.58 * w
          ≤ 5.9732 + 2.58 * (w - z_ (10 ^ 7)) := by linarith only [hzu]
        _ ≤ 5.9732 + 2.74 * (w - z_ (10 ^ 7)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 7)) + 2.74 * (w - z_ (10 ^ 7)) := by linarith only [hv_1e7]
        _ ≤ IG w := hseg
  · intro w hw1 hw2
    by_cases h1 : w ≤ z_ (3 * 10 ^ 8)
    · have hw' : z_ (10 ^ 8) ≤ w := hw1
      have hseg := hIG_3e8_s w hw' h1
      have hzu : z_ (10 ^ 8) ≤ 2.9136 := hz_1e8.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.3384 + 2.81 * (w - z_ (10 ^ 8)) := by linarith only [hzu]
        _ ≤ 6.3384 + 2.91 * (w - z_ (10 ^ 8)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 8)) + 2.91 * (w - z_ (10 ^ 8)) := by linarith only [hv_1e8]
        _ ≤ IG w := hseg
    by_cases h2 : w ≤ z_ (10 ^ 9)
    · have hw' : z_ (3 * 10 ^ 8) ≤ w := le_of_not_ge h1
      have hseg := hIG_1e9_s w hw' h2
      have hzu : z_ (3 * 10 ^ 8) ≤ 2.9716 := hz_3e8.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.5063 + 2.81 * (w - z_ (3 * 10 ^ 8)) := by linarith only [hzu]
        _ ≤ 6.5063 + 3.02 * (w - z_ (3 * 10 ^ 8)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (3 * 10 ^ 8)) + 3.02 * (w - z_ (3 * 10 ^ 8)) := by linarith only [hv_3e8]
        _ ≤ IG w := hseg
    by_cases h3 : w ≤ z_ (2 * 10 ^ 9)
    · have hw' : z_ (10 ^ 9) ≤ w := le_of_not_ge h2
      have hseg := hIG_2e9_s w hw' h3
      have hzu : z_ (10 ^ 9) ≤ 3.0314 := hz_1e9.2
      calc (-1.85 : ℝ) + 2.81 * w
          ≤ 6.6862 + 2.81 * (w - z_ (10 ^ 9)) := by linarith only [hzu]
        _ ≤ 6.6862 + 3.04 * (w - z_ (10 ^ 9)) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hw'))
        _ ≤ IG (z_ (10 ^ 9)) + 3.04 * (w - z_ (10 ^ 9)) := by linarith only [hv_1e9]
        _ ≤ IG w := hseg
    · have hw' : log (log (2 * 10 ^ 9)) ≤ w := le_of_not_ge h3
      have hseg := hIG_inf_s w hw'
      dsimp only [z_] at hseg hv_2e9
      linarith only [hseg, hv_2e9, hz_2e9.1, hz_2e9.2, hw']

/-- Elementary antiderivative `F_lin a b z = a*(z - 1/2) + b*((z - 1/2)*log(z - 1/2) - (z - 1/2))`. -/
private noncomputable def FLin (a b z : ℝ) : ℝ :=
  a * (z - 1 / 2) + b * ((z - 1 / 2) * log (z - 1 / 2) - (z - 1 / 2))

private lemma IG_bootstrap_seg {za zb a b : ℝ} (hza : 6.5 ≤ za) (hzb : za ≤ zb)
    (hL : ∀ t, za ≤ t → t ≤ zb → a + b * log (t - 1 / 2) ≤ IG (log (t - 1 / 2))) :
    IG za + 0.92 * (FLin a b zb - FLin a b za) ≤ IG zb := by
  have hsub := IG_sub_IG (a := za) (b := zb)
  have hint_FLin : ∫ t in za..zb, (a + b * log (t - 1 / 2)) = FLin a b zb - FLin a b za := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hzb] at ht
      have hu : t - 1 / 2 ≠ 0 := by linarith [ht.1]
      have hd_sub : HasDerivAt (fun w : ℝ => w - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
      have hd_log : HasDerivAt (fun w : ℝ => log (w - 1 / 2)) (1 / (t - 1 / 2)) t :=
        (hd_sub.log hu).congr_deriv (by ring)
      have hd_mul : HasDerivAt (fun w : ℝ => (w - 1 / 2) * log (w - 1 / 2))
          (1 * log (t - 1 / 2) + (t - 1 / 2) * (1 / (t - 1 / 2))) t := hd_sub.mul hd_log
      exact ((hd_sub.const_mul a).add ((hd_mul.sub hd_sub).const_mul b)).congr_deriv (by rw [mul_one_div_cancel hu]; ring)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hzb]
      exact continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun t ht => by linarith [ht.1]))
  have hmono : 0.92 * (FLin a b zb - FLin a b za) ≤ ∫ t in za..zb, G t := by
    rw [← hint_FLin, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hzb ?_ (G_intervalIntegrable za zb) fun t ht => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hzb]
      exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun s hs => by linarith [hs.1])))
    · linarith [hL t ht.1 ht.2, G_ge_092_IG (hza.trans ht.1)]
  linarith

private lemma hlog10_wlogw : (2.30258 : ℝ) ≤ log 10 ∧ log (10 : ℝ) ≤ 2.30259 := by
  have h2 := log2_bounds; have h5 := log5_bounds
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨by linarith, by linarith⟩

private lemma hlog_395_wlogw : (3.676 : ℝ) ≤ log 39.5 ∧ log (39.5 : ℝ) ≤ 3.677 :=
  log_rat_bounds (x := 39.5) (k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_55_wlogw : (1.704 : ℝ) ≤ log 5.5 ∧ log (5.5 : ℝ) ≤ 1.705 :=
  log_rat_bounds (x := 5.5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_6_wlogw : (1.791 : ℝ) ≤ log 6 ∧ log (6 : ℝ) ≤ 1.792 := by
  have h2 := log2_bounds; have h3 := log3_bounds
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨by linarith, by linarith⟩

private lemma hlog_1202_wlogw : (2.486 : ℝ) ≤ log 12.02 ∧ log (12.02 : ℝ) ≤ 2.487 :=
  log_rat_bounds (x := 12.02) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_18921_wlogw : (2.9402 : ℝ) ≤ log 18.921 ∧ log (18.921 : ℝ) ≤ 2.9403 :=
  log_rat_bounds (x := 18.921) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_21_wlogw : (3.044 : ℝ) ≤ log 21 ∧ log (21 : ℝ) ≤ 3.045 :=
  log_rat_bounds (x := 21) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hlog_3677_wlogw : log (3.677 : ℝ) ≤ 1.31 :=
  (log_rat_bounds (x := 3.677) (k := 1) (lo := 1.30) (hi := 1.31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hlog_65_wlogw : log (6.5 : ℝ) ≤ 1.88 :=
  (log_rat_bounds (x := 6.5) (k := 2) (lo := 1.87) (hi := 1.88) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hlog_215_wlogw : log (21.5 : ℝ) ≤ 3.069 :=
  (log_rat_bounds (x := 21.5) (k := 4) (lo := 3.067) (hi := 3.069) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma hl100k_wlogw : (11.512 : ℝ) ≤ log 100000 ∧ log (100000 : ℝ) ≤ 11.514 :=
  log_rat_bounds (x := 100000) (k := 16) (lo := 11.512) (hi := 11.514) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hl1e8_wlogw : (18.420 : ℝ) ≤ log ((10 : ℝ) ^ 8) ∧ log ((10 : ℝ) ^ 8) ≤ 18.421 := by
  have hlog10 := hlog10_wlogw
  rw [Real.log_pow]; push_cast
  exact ⟨by linarith only [hlog10.1], by linarith only [hlog10.2]⟩

private noncomputable def s1Wlogw : ℝ := log 100000 + 1 / 2
private noncomputable def s2Wlogw : ℝ := log ((10 : ℝ) ^ 8) + 1 / 2

private lemma hs1_bounds_wlogw : (12.012 : ℝ) ≤ s1Wlogw ∧ s1Wlogw ≤ 12.014 := by
  have h := hl100k_wlogw; dsimp [s1Wlogw]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hs2_bounds_wlogw : (18.920 : ℝ) ≤ s2Wlogw ∧ s2Wlogw ≤ 18.921 := by
  have h := hl1e8_wlogw; dsimp [s2Wlogw]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma hlogs1_hi_wlogw : log s1Wlogw ≤ 2.487 :=
  (Real.log_le_log (by linarith [hs1_bounds_wlogw.1]) (by linarith [hs1_bounds_wlogw.2] : s1Wlogw ≤ 12.02)).trans hlog_1202_wlogw.2

private lemma hlogs2_hi_wlogw : log s2Wlogw ≤ 2.9403 :=
  (Real.log_le_log (by linarith [hs2_bounds_wlogw.1]) (by linarith [hs2_bounds_wlogw.2] : s2Wlogw ≤ 18.921)).trans hlog_18921_wlogw.2

private lemma hIG_65_wlogw : (16.41 : ℝ) ≤ IG 6.5 := by
  linarith [IG_piecewise_bounds.2.2 6.5 (by linarith [hz_brk_1e8.2]) le_rfl]

private lemma IG_wlogw_p0 {w : ℝ} (hw : log 39.5 ≤ w) (hw6 : w ≤ 6.5) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hlog_395 := hlog_395_wlogw
  have hlog_6 := hlog_6_wlogw
  have hlog_z1e8 := hz_brk_1e8
  have hLw := IG_piecewise_bounds.2.2 w ((hlog_z1e8.2.trans (by linarith : (2.9136 : ℝ) ≤ 3.676)).trans (hlog_395.1.trans hw)) hw6
  let f : ℝ → ℝ := fun u => -1.85 + 2.81 * u - 2 * (u * log u - u + 1)
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (2.81 - 2 * log u) u := fun u hu => by
    have hd1 : HasDerivAt (fun v : ℝ => -1.85 + 2.81 * v) 2.81 u :=
      (((hasDerivAt_id u).const_mul 2.81).const_add (-1.85)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun v : ℝ => v * log v - v + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ hu.ne']; ring)
    exact (hd1.sub (hd2.const_mul 2)).congr_deriv (by ring)
  have hf_395 : 0 ≤ f (log 39.5) := by
    have : log (log 39.5) ≤ 1.31 := (Real.log_le_log (by linarith [hlog_395.1]) hlog_395.2).trans hlog_3677_wlogw
    dsimp [f]; nlinarith [hlog_395.1, hlog_395.2]
  have hf_6 : 0 ≤ f 6.5 := by
    have hlog65 := hlog_65_wlogw
    dsimp [f]; nlinarith
  set m0 := exp (2.81 / 2)
  have hm_lo : log 39.5 ≤ m0 := by
    have hlogm : log m0 = 2.81 / 2 := Real.log_exp _
    have h1 : log (log 39.5) ≤ 1.31 := (Real.log_le_log (by linarith [hlog_395.1]) hlog_395.2).trans hlog_3677_wlogw
    exact (Real.log_le_log_iff (by linarith [hlog_395.1]) (Real.exp_pos _)).mp (by rw [hlogm]; linarith)
  have hm_hi : m0 ≤ 6.5 := (Real.log_le_log_iff (Real.exp_pos _) (by norm_num)).mp
    (by rw [Real.log_exp]; linarith [hlog_6.1, Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 6.5)])
  have hfw : 0 ≤ f w := by
    by_cases hwm : w ≤ m0
    · have hmono : MonotoneOn f (Set.Icc (log 39.5) m0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun u hu => (hf_deriv u (by linarith [hu.1, hlog_395.1])).continuousAt.continuousWithinAt)
          (fun u hu => (hf_deriv u (by linarith [(interior_subset hu).1, hlog_395.1])).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu1 := interior_subset hu
            rw [(hf_deriv u (by linarith [hu1.1, hlog_395.1])).deriv]
            have hlu : log u ≤ 2.81 / 2 := by
              rw [← Real.log_exp (2.81 / 2)]; exact Real.log_le_log (by linarith [hu1.1, hlog_395.1]) hu1.2
            linarith)
      exact hf_395.trans (hmono ⟨le_rfl, hm_lo⟩ ⟨hw, hwm⟩ hw)
    · push Not at hwm
      have hanti : AntitoneOn f (Set.Icc m0 6.5) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun u hu => (hf_deriv u (by linarith [hu.1, Real.exp_pos (2.81 / 2)])).continuousAt.continuousWithinAt)
          (fun u hu => (hf_deriv u (by linarith [(interior_subset hu).1, Real.exp_pos (2.81 / 2)])).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu1 := interior_subset hu
            rw [(hf_deriv u (by linarith [hu1.1, Real.exp_pos (2.81 / 2)])).deriv]
            have hlu : 2.81 / 2 ≤ log u := by
              rw [← Real.log_exp (2.81 / 2)]; exact Real.log_le_log (Real.exp_pos _) hu1.1
            linarith)
      exact hf_6.trans (hanti ⟨hwm.le, hw6⟩ ⟨hm_hi, le_rfl⟩ hw6)
  dsimp [f] at hfw; linarith

private lemma IG_wlogw_S1 {t : ℝ} (h1 : 6.5 ≤ t) (h2 : t ≤ s1Wlogw) :
    IG 6.5 + 0.92 * (FLin 0.19 2.00 t - FLin 0.19 2.00 6.5) ≤ IG t :=
  IG_bootstrap_seg (by norm_num) h1 fun s hs1 hs2 =>
    IG_piecewise_bounds.1 (log (s - 1 / 2))
      (by linarith [hlog_55_wlogw.1, Real.log_le_log (by norm_num : (0 : ℝ) < 5.5) (by linarith : (5.5 : ℝ) ≤ s - 1 / 2)])
      (Real.log_le_log (by linarith) (by dsimp [s1Wlogw] at h2; linarith : s - 1 / 2 ≤ log 100000))

private noncomputable def d1Wlogw (u : ℝ) : ℝ :=
  IG 6.5 + 0.92 * (FLin 0.19 2.00 u - FLin 0.19 2.00 6.5) - 2 * (u * log u - u + 1)

private lemma IG_wlogw_p1_hderiv {u : ℝ} (hu : 6.5 ≤ u) :
    HasDerivAt d1Wlogw (0.92 * (0.19 + 2.00 * log (u - 1 / 2)) - 2 * log u) u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity : (0 : ℝ) < 6.5) hu
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu1_pos : 0 < u - 1 / 2 := sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 6.5) hu)
  have hu1_ne : u - 1 / 2 ≠ 0 := hu1_pos.ne'
  have hd1 : HasDerivAt (fun x : ℝ => FLin 0.19 2.00 x) (0.19 + 2.00 * log (u - 1 / 2)) u := by
    have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
    have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
      hsub.log hu1_ne
    exact ((hsub.const_mul 0.19).add (((hsub.mul hlg).sub hsub).const_mul 2.00)).congr_deriv (by
      rw [mul_one_div_cancel hu1_ne, one_mul, mul_one, add_sub_cancel_right])
  have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
    (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu_ne)).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
      (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ hu_ne, add_sub_cancel_right])
  exact (((hd1.sub_const _).const_mul 0.92).const_add (IG 6.5) |>.sub (hd2.const_mul 2))

private lemma IG_wlogw_p1_hneg {u : ℝ} (hu : 6.5 ≤ u) :
    0.92 * (0.19 + 2.00 * log (u - 1 / 2)) - 2 * log u ≤ 0 := by
  have h1 : log (u - 1 / 2) ≤ log u := Real.log_le_log (by linarith) (by linarith)
  have h6_pos : (0 : ℝ) < 6 := Nat.cast_pos.mpr (by decide : 0 < 6)
  have h2 : (1.791 : ℝ) ≤ log u := hlog_6_wlogw.1.trans (Real.log_le_log h6_pos (by linarith))
  linarith

private lemma IG_wlogw_p1_hd_end : 0 ≤ d1Wlogw s1Wlogw := by
  have hl100k := hl100k_wlogw
  have hs1 := hs1_bounds_wlogw
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  dsimp [d1Wlogw, FLin]; rw [hs1_eq]
  have hc1 : (0 : ℝ) ≤ 2.4433 - 1 := by linarith
  have hc2 : (0 : ℝ) ≤ 12.014 := by linarith
  have hFl_lo : (0.19 : ℝ) * 11.512 + 2.00 * (11.512 * (2.4433 - 1)) ≤
      0.19 * log 100000 + 2.00 * (log 100000 * (log (log 100000) - 1)) := by
    have hm := mul_le_mul hl100k.1 (by linarith only [hz_brk_100k.1] : (2.4433 - 1 : ℝ) ≤ log (log 100000) - 1) hc1 (by linarith only [hl100k.1])
    linarith only [hl100k.1, hm]
  have hFl_hi : (0.19 : ℝ) * (6.5 - 1 / 2) + 2.00 * ((6.5 - 1 / 2) * (log (6.5 - 1 / 2) - 1)) ≤
      0.19 * 6.0 + 2.00 * (6.0 * (1.792 - 1)) := by linarith only [hlog_6_wlogw.2]
  have hts1 : s1Wlogw * log s1Wlogw - s1Wlogw + 1 ≤ 12.014 * 2.487 - 12.012 + 1 := by
    have hm := mul_le_mul hs1.2 hlogs1_hi_wlogw (Real.log_nonneg (by linarith [hs1.1] : (1 : ℝ) ≤ s1Wlogw)) hc2
    linarith only [hs1.1, hm]
  linarith only [hIG_65_wlogw, hFl_lo, hFl_hi, hts1]

private lemma IG_wlogw_p1 {w : ℝ} (hw1 : 6.5 ≤ w) (hw2 : w ≤ s1Wlogw) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hanti : AntitoneOn d1Wlogw (Set.Icc 6.5 s1Wlogw) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (IG_wlogw_p1_hderiv hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (IG_wlogw_p1_hderiv (interior_subset hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(IG_wlogw_p1_hderiv (interior_subset hu).1).deriv]; exact IG_wlogw_p1_hneg (interior_subset hu).1)
  exact (sub_nonneg.mp (IG_wlogw_p1_hd_end.trans (hanti ⟨hw1, hw2⟩ ⟨by linarith [hs1_bounds_wlogw.1], le_rfl⟩ hw2))).trans (IG_wlogw_S1 hw1 hw2)

private lemma hIG_s1_wlogw : (39.20 : ℝ) ≤ IG s1Wlogw := by
  have hs1 := hs1_bounds_wlogw
  have h := IG_wlogw_S1 (by linarith [hs1.1]) le_rfl
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  dsimp [FLin] at h; rw [hs1_eq] at h
  have hl100k := hl100k_wlogw
  have hFl_lo : (0.19 : ℝ) * 11.512 + 2.00 * (11.512 * (2.4433 - 1)) ≤
      0.19 * log 100000 + 2.00 * (log 100000 * (log (log 100000) - 1)) := by
    have hm := mul_le_mul hl100k.1 (by linarith only [hz_brk_100k.1] : (2.4433 - 1 : ℝ) ≤ log (log 100000) - 1) (by norm_num) (by linarith only [hl100k.1])
    linarith only [hl100k.1, hm]
  have hFl_hi : (0.19 : ℝ) * (6.5 - 1 / 2) + 2.00 * ((6.5 - 1 / 2) * (log (6.5 - 1 / 2) - 1)) ≤
      0.19 * 6.0 + 2.00 * (6.0 * (1.792 - 1)) := by linarith only [hlog_6_wlogw.2]
  linarith only [h, hIG_65_wlogw, hFl_lo, hFl_hi]

private lemma IG_wlogw_S2 {t : ℝ} (h1 : s1Wlogw ≤ t) (h2 : t ≤ s2Wlogw) :
    IG s1Wlogw + 0.92 * (FLin (-1.23) 2.58 t - FLin (-1.23) 2.58 s1Wlogw) ≤ IG t :=
  IG_bootstrap_seg (by linarith [hs1_bounds_wlogw.1]) h1 fun s hs1 hs2 =>
    IG_piecewise_bounds.2.1 (log (s - 1 / 2))
      (Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 11.512) hl100k_wlogw.1) (by dsimp [s1Wlogw] at hs1; linarith : log 100000 ≤ s - 1 / 2))
      (Real.log_le_log (by linarith [hs1_bounds_wlogw.1]) (by dsimp [s2Wlogw] at h2; linarith : s - 1 / 2 ≤ log ((10 : ℝ) ^ 8)))

private lemma IG_wlogw_p2 {w : ℝ} (hw1 : s1Wlogw ≤ w) (hw2 : w ≤ s2Wlogw) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hS2 := IG_wlogw_S2 hw1 hw2
  have hIG_s1 := hIG_s1_wlogw
  have hl100k := hl100k_wlogw
  have hl1e8 := hl1e8_wlogw
  have hlog_z100k := hz_brk_100k
  have hlog_z1e8 := hz_brk_1e8
  have hs1 := hs1_bounds_wlogw
  have hs2 := hs2_bounds_wlogw
  have hlogs2_hi := hlogs2_hi_wlogw
  let d : ℝ → ℝ := fun u => IG s1Wlogw + 0.92 * (FLin (-1.23) 2.58 u - FLin (-1.23) 2.58 s1Wlogw) - 2 * (u * log u - u + 1)
  have hderiv : ∀ u ∈ Set.Icc s1Wlogw s2Wlogw,
      HasDerivAt d (0.92 * (-1.23 + 2.58 * log (u - 1 / 2)) - 2 * log u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ => FLin (-1.23) 2.58 x) (-1.23 + 2.58 * log (u - 1 / 2)) u := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
        (hsub.log (by linarith [hu.1, hs1.1])).congr_deriv (by ring)
      exact ((hsub.const_mul (-1.23)).add (((hsub.mul hlg).sub hsub).const_mul 2.58)).congr_deriv (by rw [mul_one_div_cancel (by linarith [hu.1, hs1.1])]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log (by linarith [hu.1, hs1.1]))).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [hu.1, hs1.1])]; ring)
    exact (((hd1.sub_const _).const_mul 0.92).const_add (IG s1Wlogw) |>.sub (hd2.const_mul 2))
  have hneg : ∀ u ∈ Set.Icc s1Wlogw s2Wlogw, 0.92 * (-1.23 + 2.58 * log (u - 1 / 2)) - 2 * log u ≤ 0 := by
    intro u hu
    have h1 : log (u - 1 / 2) ≤ log u := Real.log_le_log (by linarith [hu.1, hs1.1]) (by linarith)
    have h2 : log u ≤ 2.9403 := (Real.log_le_log (by linarith [hu.1, hs1.1]) hu.2).trans hlogs2_hi
    linarith
  have hanti : AntitoneOn d (Set.Icc s1Wlogw s2Wlogw) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hderiv u (interior_subset hu)).deriv]; exact hneg u (interior_subset hu))
  have hd_end : 0 ≤ d s2Wlogw := by
    have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
    have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
    dsimp [d, FLin]; rw [hs1_eq, hs2_eq]
    have hFl_lo : (-1.23 : ℝ) * 18.420 + 2.58 * (18.420 * (2.9134 - 1)) ≤
        -1.23 * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) := by
      have heq1 : (-1.23 : ℝ) * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) =
          log ((10 : ℝ) ^ 8) * (2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) := by ring
      rw [heq1]
      have hm := mul_le_mul hl1e8.1 (by linarith only [hlog_z1e8.1] : 2.58 * (2.9134 - 1) - 1.23 ≤ 2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 18.420) hl1e8.1)
      linarith only [hm]
    have hFl_hi : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) ≤
        -1.23 * 11.514 + 2.58 * (11.514 * (2.4437 - 1)) := by
      have heq1 : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) =
          log 100000 * (2.58 * (log (log 100000) - 1) - 1.23) := by ring
      rw [heq1]
      have hm := mul_le_mul hl100k.2 (by linarith only [hlog_z100k.2] : 2.58 * (log (log 100000) - 1) - 1.23 ≤ 2.58 * (2.4437 - 1) - 1.23) (by linarith only [hlog_z100k.1]) (by norm_num)
      linarith only [hm]
    have hts2 : s2Wlogw * log s2Wlogw - s2Wlogw + 1 ≤ 18.921 * 2.9403 - 18.920 + 1 := by
      have hm := mul_le_mul hs2.2 hlogs2_hi (Real.log_nonneg (by linarith [hs2.1] : (1 : ℝ) ≤ s2Wlogw)) (by norm_num)
      linarith only [hs2.1, hm]
    linarith only [hIG_s1, hFl_lo, hFl_hi, hts2]
  exact (sub_nonneg.mp (hd_end.trans (hanti ⟨hw1, hw2⟩ ⟨by linarith [hs1.2, hs2.1], le_rfl⟩ hw2))).trans hS2

private lemma hIG_s2_wlogw : (75.58 : ℝ) ≤ IG s2Wlogw := by
  have hs1 := hs1_bounds_wlogw
  have hs2 := hs2_bounds_wlogw
  have h := IG_wlogw_S2 (by linarith [hs1.2, hs2.1]) le_rfl
  have hs1_eq : s1Wlogw - 1 / 2 = log 100000 := by dsimp [s1Wlogw]; ring
  have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
  dsimp [FLin] at h; rw [hs1_eq, hs2_eq] at h
  have hl100k := hl100k_wlogw
  have hl1e8 := hl1e8_wlogw
  have hFl_lo : (-1.23 : ℝ) * 18.420 + 2.58 * (18.420 * (2.9134 - 1)) ≤
      -1.23 * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) := by
    have heq1 : (-1.23 : ℝ) * log ((10 : ℝ) ^ 8) + 2.58 * (log ((10 : ℝ) ^ 8) * (log (log ((10 : ℝ) ^ 8)) - 1)) =
        log ((10 : ℝ) ^ 8) * (2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) := by ring
    rw [heq1]
    have hm := mul_le_mul hl1e8.1 (by linarith only [hz_brk_1e8.1] : 2.58 * (2.9134 - 1) - 1.23 ≤ 2.58 * (log (log ((10 : ℝ) ^ 8)) - 1) - 1.23) (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 18.420) hl1e8.1)
    linarith only [hm]
  have hFl_hi : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) ≤
      -1.23 * 11.514 + 2.58 * (11.514 * (2.4437 - 1)) := by
    have heq1 : (-1.23 : ℝ) * log 100000 + 2.58 * (log 100000 * (log (log 100000) - 1)) =
        log 100000 * (2.58 * (log (log 100000) - 1) - 1.23) := by ring
    rw [heq1]
    have hm := mul_le_mul hl100k.2 (by linarith only [hz_brk_100k.2] : 2.58 * (log (log 100000) - 1) - 1.23 ≤ 2.58 * (2.4437 - 1) - 1.23) (by linarith only [hz_brk_100k.1]) (by norm_num)
    linarith only [hm]
  linarith only [h, hIG_s1_wlogw, hFl_lo, hFl_hi]

private lemma IG_wlogw_p3 {w : ℝ} (hw1 : s2Wlogw ≤ w) (hw2 : w ≤ 40) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have hIG_s2 := hIG_s2_wlogw
  have hs2 := hs2_bounds_wlogw
  have hlogs2_hi := hlogs2_hi_wlogw
  have hS3 : IG s2Wlogw + 0.92 * (FLin (-1.85) 2.81 w - FLin (-1.85) 2.81 s2Wlogw) ≤ IG w :=
    IG_bootstrap_seg (by linarith [hs2.1]) hw1 fun s hs1 hs2' =>
      IG_piecewise_bounds.2.2 (log (s - 1 / 2))
        (Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18.420) hl1e8_wlogw.1) (by dsimp [s2Wlogw] at hs1; linarith : log ((10 : ℝ) ^ 8) ≤ s - 1 / 2))
        ((Real.log_le_log (by linarith [hs2.1]) (by linarith : s - 1 / 2 ≤ 39.5)).trans (by linarith [hlog_395_wlogw.2]))
  let d : ℝ → ℝ := fun u => IG s2Wlogw + 0.92 * (FLin (-1.85) 2.81 u - FLin (-1.85) 2.81 s2Wlogw) - 2 * (u * log u - u + 1)
  let d' : ℝ → ℝ := fun u => 0.92 * (-1.85 + 2.81 * log (u - 1 / 2)) - 2 * log u
  have hderiv : ∀ u ∈ Set.Icc s2Wlogw 40, HasDerivAt d (d' u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x : ℝ => FLin (-1.85) 2.81 x) (-1.85 + 2.81 * log (u - 1 / 2)) u := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
        (hsub.log (by linarith [hu.1, hs2.1])).congr_deriv (by ring)
      exact ((hsub.const_mul (-1.85)).add (((hsub.mul hlg).sub hsub).const_mul 2.81)).congr_deriv (by rw [mul_one_div_cancel (by linarith [hu.1, hs2.1])]; ring)
    have hd2 : HasDerivAt (fun x : ℝ => x * log x - x + 1) (log u) u :=
      (((hasDerivAt_id u).mul (Real.hasDerivAt_log (by linarith [hu.1, hs2.1]))).sub (hasDerivAt_id u) |>.add_const 1).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [hu.1, hs2.1])]; ring)
    exact (((hd1.sub_const _).const_mul 0.92).const_add (IG s2Wlogw) |>.sub (hd2.const_mul 2))
  have hderiv2 : ∀ u ∈ Set.Icc s2Wlogw 40, HasDerivAt d' (0.92 * 2.81 / (u - 1 / 2) - 2 / u) u := by
    intro u hu
    have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
    have hlg : HasDerivAt (fun x : ℝ => log (x - 1 / 2)) (1 / (u - 1 / 2)) u :=
      (hsub.log (by linarith [hu.1, hs2.1])).congr_deriv (by ring)
    exact (((hlg.const_mul 2.81).const_add (-1.85)).const_mul 0.92 |>.sub ((Real.hasDerivAt_log (by linarith [hu.1, hs2.1])).const_mul 2)).congr_deriv (by ring)
  have hmono' : MonotoneOn d' (Set.Icc s2Wlogw 40) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hderiv2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hderiv2 u (interior_subset hu)).deriv]
        have h1 := (interior_subset hu).1
        rw [sub_nonneg, div_le_div_iff₀ (by linarith [hs2.1]) (by linarith [hs2.1])]; linarith)
  have hd'_pos : 0 ≤ d' 21.5 := by
    have h210_lo : (3.044 : ℝ) ≤ log 21 := hlog_21_wlogw.1
    have h215u : log (21.5 : ℝ) ≤ 3.069 := hlog_215_wlogw
    have hsub_eq : (21.5 : ℝ) - 1 / 2 = 21 := by norm_num
    dsimp [d']; rw [hsub_eq]; linarith
  have hIG_s2_d : 0.14 ≤ d s2Wlogw := by
    dsimp [d, FLin]
    rw [sub_self, mul_zero, add_zero]
    have hts2 : s2Wlogw * log s2Wlogw - s2Wlogw + 1 ≤ 18.921 * 2.9403 - 18.920 + 1 := by
      have hm := mul_le_mul hs2.2 hlogs2_hi (Real.log_nonneg (by linarith [hs2.1] : (1 : ℝ) ≤ s2Wlogw)) (by norm_num)
      linarith only [hs2.1, hm]
    linarith only [hIG_s2, hts2]
  have hd'_s2 : -0.051 ≤ d' s2Wlogw := by
    have hs2_eq : s2Wlogw - 1 / 2 = log ((10 : ℝ) ^ 8) := by dsimp [s2Wlogw]; ring
    dsimp [d']; rw [hs2_eq]; linarith [hz_brk_1e8.1, hlogs2_hi]
  have hsub_t : ∀ u ∈ Set.Icc s2Wlogw 40, d s2Wlogw + d' s2Wlogw * (u - s2Wlogw) ≤ d u := by
    intro u hu
    let g : ℝ → ℝ := fun v => d v - d' s2Wlogw * (v - s2Wlogw)
    have hgd : ∀ v ∈ Set.Icc s2Wlogw 40, HasDerivAt g (d' v - d' s2Wlogw) v := fun v hv =>
      ((hderiv v hv).sub (((hasDerivAt_id v).sub_const s2Wlogw).const_mul (d' s2Wlogw))).congr_deriv (by ring)
    have hmg : MonotoneOn g (Set.Icc s2Wlogw 40) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun v hv => (hgd v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hgd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
        (fun v hv => by
          rw [(hgd v (interior_subset hv)).deriv]
          have := hmono' ⟨le_rfl, by linarith [hs2.2]⟩ (interior_subset hv) (interior_subset hv).1; linarith)
    have := hmg ⟨le_rfl, by linarith [hs2.2]⟩ hu hu.1
    dsimp [g] at this; linarith
  have hdw : 0 ≤ d w := by
    by_cases hw21 : w ≤ 21.5
    · have ht_ge := hsub_t w ⟨hw1, hw2⟩
      have hm1 : (-0.051 : ℝ) * (w - s2Wlogw) ≤ d' s2Wlogw * (w - s2Wlogw) := mul_le_mul_of_nonneg_right hd'_s2 (by linarith)
      linarith only [ht_ge, hm1, hIG_s2_d, hw21, hs2.1]
    · push Not at hw21
      have hd_215 : 0 ≤ d 21.5 := by
        have := hsub_t 21.5 ⟨by linarith [hs2.2], by norm_num⟩
        have hm1 : (-0.051 : ℝ) * (21.5 - s2Wlogw) ≤ d' s2Wlogw * (21.5 - s2Wlogw) := mul_le_mul_of_nonneg_right hd'_s2 (by linarith [hs2.2])
        linarith only [this, hm1, hIG_s2_d, hs2.1]
      have hmd : MonotoneOn d (Set.Icc 21.5 40) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun v hv => (hderiv v ⟨by linarith [hv.1, hs2.2], hv.2⟩).continuousAt.continuousWithinAt)
          (fun v hv => (hderiv v ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hderiv v ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩).deriv]
            have := hmono' ⟨by linarith [hs2.2], by norm_num⟩ ⟨by linarith [(interior_subset hv).1, hs2.2], (interior_subset hv).2⟩ (interior_subset hv).1
            linarith)
      exact hd_215.trans (hmd ⟨le_rfl, by norm_num⟩ ⟨hw21.le, hw2⟩ hw21.le)
  dsimp [d] at hdw; linarith

private lemma IG_wlogw_p4 {w : ℝ} (hw40 : 40 ≤ w) :
    2 * (w * log w - w + 1) ≤ IG w := by
  have h40 := IG_wlogw_p3 (by linarith [hs2_bounds_wlogw.2]) le_rfl
  have hsub := IG_sub_IG (a := 40) (b := w)
  have hint_log : ∫ t in (40 : ℝ)..w, 2 * log t = 2 * (w * log w - w + 1) - 2 * (40 * log 40 - 40 + 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * (t * log t - t + 1)) (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hw40] at ht
      exact ((((hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith [ht.1]))).sub (hasDerivAt_id t) |>.add_const 1).const_mul 2).congr_deriv
        (by dsimp only [id]; rw [one_mul, mul_inv_cancel₀ (by linarith [ht.1])]; ring)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hw40]
      exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id' (Set.Icc 40 w)) fun t ht => by linarith [ht.1])
  have hmono : ∫ t in (40 : ℝ)..w, 2 * log t ≤ ∫ t in (40 : ℝ)..w, G t :=
    intervalIntegral.integral_mono_on hw40
      (by refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hw40]; exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id' (Set.Icc 40 w)) fun t ht => by linarith [ht.1]))
      (G_intervalIntegrable 40 w)
      fun t ht => G_ge_2_log_of_40 ht.1
  linarith

/-- Unconditional 3-piece analytic proof: `2 * (w * log w - w + 1) ≤ IG w` for all `w ≥ log 39.5`. -/
theorem IG_ge_2_wlogw {w : ℝ} (hw : log 39.5 ≤ w) :
    2 * (w * log w - w + 1) ≤ IG w := by
  by_cases hw6 : w ≤ 6.5
  · exact IG_wlogw_p0 hw hw6
  by_cases hw1 : w ≤ s1Wlogw
  · exact IG_wlogw_p1 (le_of_not_ge hw6) hw1
  by_cases hw2 : w ≤ s2Wlogw
  · exact IG_wlogw_p2 (le_of_not_ge hw1) hw2
  by_cases hw40 : w ≤ 40
  · exact IG_wlogw_p3 (le_of_not_ge hw2) hw40
  exact IG_wlogw_p4 (le_of_not_ge hw40)

/-! ## Section 4: BGMS25 Iterated Lower Bounds `h_k`, `T_k`, Lemmas 7C, 8C, and 9C -/

/-- Shifted tower `h_1 = 1`, `h_{k+1} = exp (h_k) + 1/2` (BGMS25 with `c = 1/2`). -/
noncomputable def hSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => exp (hSeq (k + 1)) + 1 / 2

lemma hSeq_one : hSeq 1 = 1 := rfl
lemma hSeq_two : hSeq 2 = exp 1 + 1 / 2 := rfl
lemma hSeq_succ {k : ℕ} (hk : 1 ≤ k) : hSeq (k + 1) = exp (hSeq k) + 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma hSeq_ge_expTower {k : ℕ} (hk : 1 ≤ k) : expTower (k - 1) ≤ hSeq k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [hSeq, expTower_zero]
    · have h1 := ih (by omega)
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, expTower_succ, hSeq_succ (by omega)]
      linarith [Real.exp_le_exp.mpr h1]

/-- Stronger inductive form: `hSeq k + 1 ≤ expTower k` for all `k ≥ 2`! -/
lemma hSeq_add_one_le_expTower {k : ℕ} (hk : 2 ≤ k) : hSeq k + 1 ≤ expTower k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [hSeq_two, expTower_succ, expTower_succ, expTower_zero]
      linarith [exp_exp_one_ge_1515, Real.exp_one_lt_d9]
    · have h1 := ih (by omega)
      rw [hSeq_succ (by omega), expTower_succ]
      have hmul : exp (hSeq k) + 2 ≤ exp (hSeq k + 1) := by
        have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        have hge2 : (2 : ℝ) ≤ exp (hSeq k) := le_trans he (Real.exp_le_exp.mpr (le_trans (expTower_ge_one _) (hSeq_ge_expTower (by omega))))
        rw [Real.exp_add]; nlinarith
      linarith [Real.exp_le_exp.mpr h1]

lemma hSeq_le_expTower {k : ℕ} (hk : 1 ≤ k) : hSeq k ≤ expTower k := by
  by_cases hk1 : k = 1
  · subst hk1; rw [hSeq_one, expTower_succ, expTower_zero]; linarith [Real.add_one_le_exp (1 : ℝ)]
  · linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ k)]

lemma hSeq_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ hSeq k :=
  le_trans (expTower_ge_one _) (hSeq_ge_expTower hk)

/-- Iterated integral lower bound `T_k` (BGMS25, `c = 1/2`). -/
noncomputable def TSeq : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, z => if hSeq 1 < z then log z else 0
  | k + 2, z => if hSeq (k + 2) < z then ∫ w in hSeq (k + 1)..log (z - 1 / 2), TSeq (k + 1) w else 0

lemma TSeq_nonneg (k : ℕ) (z : ℝ) : 0 ≤ TSeq k z := by
  induction k generalizing z with
  | zero => simp [TSeq]
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : (1 : ℝ) < z
      · simp [TSeq, hSeq_one, h]; exact Real.log_nonneg h.le
      · simp [TSeq, hSeq_one, h]
    | succ m =>
      simp only [TSeq]; split_ifs with h
      · have hle : hSeq (m + 1) ≤ log (z - 1 / 2) := by
          have : exp (hSeq (m + 1)) < z - 1 / 2 := by rw [hSeq_succ (by omega)] at h; linarith
          exact ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)).mpr this).le
        exact intervalIntegral.integral_nonneg hle fun w _ => ih w
      · exact le_rfl

lemma TSeq_eq_zero_of_le {k : ℕ} {z : ℝ} (h : z ≤ hSeq k) : TSeq k z = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [TSeq, not_lt.mpr h]
    | succ m => simp [TSeq, not_lt.mpr h]

lemma TSeq_continuous {k : ℕ} (hk : 1 ≤ k) : Continuous (TSeq k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change Continuous (fun z : ℝ => if (1 : ℝ) < z then log z else 0)
      refine continuous_iff_continuousAt.mpr fun z => ?_
      rcases lt_trichotomy z 1 with hlt | rfl | hgt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun w (hw : w < 1) => by simp [not_lt.mpr hw.le])
      · rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (exp ε - 1), lt_min (by norm_num) (by linarith [Real.add_one_lt_exp hε.ne']), fun w hw => ?_⟩
        simp only [ite_eq_right (lt_irrefl _), Real.dist_eq, sub_zero] at hw ⊢
        split_ifs with h
        · rw [abs_of_nonneg (Real.log_nonneg h.le)]
          have : w < exp ε := by
            have := lt_of_lt_of_le hw (min_le_right _ _)
            rw [abs_of_pos (by linarith)] at this; linarith
          exact (Real.log_lt_iff_lt_exp (by linarith)).mpr this
        · simpa using hε
      · exact (Real.continuousAt_log (by linarith)).congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun w (hw : (1 : ℝ) < w) => by simp [hw])
    | succ m =>
      have hcont_prev : Continuous (TSeq (m + 1)) := ih (by omega)
      let F : ℝ → ℝ := fun u => ∫ w in hSeq (m + 1)..u, TSeq (m + 1) w
      have hF_cont : Continuous F := intervalIntegral.continuous_primitive (fun a b => hcont_prev.intervalIntegrable a b) _
      have hF_zero : F (hSeq (m + 1)) = 0 := by dsimp [F]; simp
      have hcomp_eq : ∀ z : ℝ, TSeq (m + 2) z = if hSeq (m + 2) < z then F (log (z - 1 / 2)) else 0 := fun _ => rfl
      refine continuous_iff_continuousAt.mpr fun z => ?_
      rw [show TSeq (m + 2) = fun w => if hSeq (m + 2) < w then F (log (w - 1 / 2)) else 0 from funext hcomp_eq]
      have hpos_h : 0 < hSeq (m + 2) - 1 / 2 := by rw [hSeq_succ (by omega)]; linarith [Real.exp_pos (hSeq (m + 1))]
      rcases lt_trichotomy z (hSeq (m + 2)) with hlt | rfl | hgt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun w (hw : w < hSeq (m + 2)) => by simp [not_lt.mpr hw.le])
      · have hlim : Tendsto (fun w : ℝ => F (log (w - 1 / 2))) (nhds (hSeq (m + 2))) (nhds 0) := by
          have hl : log (hSeq (m + 2) - 1 / 2) = hSeq (m + 1) := by rw [hSeq_succ (by omega)]; ring_nf; exact Real.log_exp _
          rw [← hF_zero, ← hl]
          have hlog_c : ContinuousAt (fun w : ℝ => log (w - 1 / 2)) (hSeq (m + 2)) :=
            (continuousAt_id.sub continuousAt_const).log hpos_h.ne'
          exact hF_cont.continuousAt.comp hlog_c
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
        refine ⟨δ, hδ, fun w hw => ?_⟩
        simp only [ite_eq_right (lt_irrefl _), Real.dist_eq, sub_zero]
        split_ifs with hgt'
        · simpa [Real.dist_eq] using h hw
        · simpa using hε
      · have hlog_c : ContinuousAt (fun w : ℝ => log (w - 1 / 2)) z :=
          (continuousAt_id.sub continuousAt_const).log (show z - 1 / 2 ≠ 0 by linarith [hpos_h, hgt])
        exact (hF_cont.continuousAt.comp hlog_c).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun w (hw : hSeq (m + 2) < w) => by simp [hw])

lemma TSeq_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (TSeq k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro a b hab
    cases k with
    | zero =>
      by_cases ha : (1 : ℝ) < a <;> by_cases hb : (1 : ℝ) < b
      · simp [TSeq, hSeq_one, ha, hb]; exact Real.log_le_log (by linarith) hab
      · linarith
      · simp [TSeq, hSeq_one, ha, hb]; exact Real.log_nonneg hb.le
      · simp [TSeq, hSeq_one, ha, hb]
    | succ m =>
      simp only [TSeq]; split_ifs with ha hb
      · have hpos_a : 0 < a - 1 / 2 := by
          have : exp (hSeq (m + 1)) < a - 1 / 2 := by rw [hSeq_succ (by omega)] at ha; linarith
          linarith [Real.exp_pos (hSeq (m + 1))]
        have ha' : hSeq (m + 1) ≤ log (a - 1 / 2) := by
          have : exp (hSeq (m + 1)) < a - 1 / 2 := by rw [hSeq_succ (by omega)] at ha; linarith
          exact ((Real.lt_log_iff_exp_lt hpos_a).mpr this).le
        have hle : log (a - 1 / 2) ≤ log (b - 1 / 2) := Real.log_le_log hpos_a (by linarith)
        have hc := TSeq_continuous (k := m + 1) (by omega)
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) (hSeq (m + 1)) (log (a - 1 / 2)))
          (hc.intervalIntegrable (μ := volume) (log (a - 1 / 2)) (log (b - 1 / 2)))
        have hnn : 0 ≤ ∫ w in log (a - 1 / 2)..log (b - 1 / 2), TSeq (m + 1) w :=
          intervalIntegral.integral_nonneg hle fun w _ => TSeq_nonneg _ w
        linarith
      · linarith
      · have hb' : hSeq (m + 1) ≤ log (b - 1 / 2) := by
          rename_i hb
          have : exp (hSeq (m + 1)) < b - 1 / 2 := by rw [hSeq_succ (by omega)] at hb; linarith
          exact ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)).mpr this).le
        exact intervalIntegral.integral_nonneg hb' fun w _ => TSeq_nonneg _ w
      · exact le_rfl

/-- Exact formula for `T_2`: `T_2 z = u * log u - u + 1` where `u = log (z - 1/2)` for `z > h_2`. -/
lemma TSeq_two_eq {z : ℝ} (hz : hSeq 2 < z) :
    TSeq 2 z = log (z - 1 / 2) * log (log (z - 1 / 2)) - log (z - 1 / 2) + 1 := by
  have hstep : TSeq 2 z = ∫ w in (1 : ℝ)..log (z - 1 / 2), if (1 : ℝ) < w then log w else 0 := by
    simp only [TSeq, ite_eq_left hz, hSeq_one]; rfl
  rw [hstep]
  have hu : 1 ≤ log (z - 1 / 2) := by
    have : exp 1 < z - 1 / 2 := by rw [hSeq_two] at hz; linarith
    exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
  have hcongr : (∫ w in (1 : ℝ)..log (z - 1 / 2), if (1 : ℝ) < w then log w else 0) =
      ∫ w in (1 : ℝ)..log (z - 1 / 2), log w := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hu] at hw
    by_cases h1 : 1 < w
    · exact ite_eq_left h1
    · have : w = 1 := le_antisymm (le_of_not_gt h1) hw.1
      subst this; simp
  rw [hcongr]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := log (z - 1 / 2))
    (f := fun w => w * log w - w) (f' := log)
    (fun w hw => by
      rw [Set.uIcc_of_le hu] at hw
      exact (((hasDerivAt_id w).mul (Real.hasDerivAt_log (by linarith [hw.1]))).sub (hasDerivAt_id w)).congr_deriv (by dsimp only [id]; field_simp [show w ≠ 0 by linarith [hw.1]]; ring))
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hu]; exact ContinuousOn.log continuousOn_id fun w hw => by linarith [hw.1]))
  simp

/-- **BGMS25 Lemma 7C** (`c = 1/2`): `2 * T_k z ≤ G z` for all `k ≥ 2` and `z : ℝ`. -/
theorem lemma_7C {k : ℕ} (hk : 2 ≤ k) (z : ℝ) : 2 * TSeq k z ≤ G z := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hz : z ≤ hSeq 2
      · rw [TSeq_eq_zero_of_le hz]; linarith [G_nonneg z]
      push Not at hz
      have hlog_ge1 : 1 ≤ log (z - 1 / 2) := by
        have : exp 1 < z - 1 / 2 := by rw [hSeq_two] at hz; linarith
        exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
      have hT2 := TSeq_two_eq hz
      by_cases hz6 : z ≤ 6.5
      · have hG2 := G_ge_2_of_ge_one (le_trans (hSeq_ge_one (by omega)) hz.le)
        have hT2_le : TSeq 2 z ≤ 1 := by
          have hu : log (z - 1 / 2) ≤ 2 := (Real.log_le_log (by rw [hSeq_two] at hz; linarith [Real.exp_one_gt_d9]) (by linarith : z - 1 / 2 ≤ 6)).trans
            (by
              have : (6 : ℝ) ≤ exp 2 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 2
                rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
              exact (Real.log_le_iff_le_exp (by norm_num)).mpr this)
          rw [hT2]
          have hll : log (log (z - 1 / 2)) ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.exp_one_gt_d9])
          have hll_nn : 0 ≤ log (log (z - 1 / 2)) := Real.log_nonneg hlog_ge1
          nlinarith
        linarith
      push Not at hz6
      by_cases hz40 : z ≤ 40
      · have hG := G_ge_092_IG hz6.le
        have hIG := IG_ge_linear_global hlog_ge1
        set u := log (z - 1 / 2)
        have hu_le : u ≤ 3.68 := (Real.log_le_log (by linarith) (by linarith : z - 1 / 2 ≤ 39.5)).trans
          ((log_rat_bounds (x := 39.5) (k := 5) (lo := 3.676) (hi := 3.68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
        -- 2*(u*log u - u + 1) ≤ 0.92*(2*u + 0.20) = 1.84*u + 0.184 for u ∈ [1, 3.68]!
        have hlu : log u ≤ 1.31 := (Real.log_le_log (by linarith) hu_le).trans
          ((log_rat_bounds (x := 3.68) (k := 1) (lo := 1.30) (hi := 1.31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
        rw [hT2]
        have hcomp : 2 * (u * log u - u + 1) ≤ 0.92 * (2 * u + 0.20) := by
          by_cases hu2 : u ≤ 2
          · have hlu2 : log u ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.exp_one_gt_d9])
            have hll_nn : 0 ≤ log u := Real.log_nonneg hlog_ge1
            nlinarith
          · push Not at hu2; nlinarith
        linarith
      push Not at hz40
      have hG := G_ge_IG hz40.le
      have hIG := IG_ge_2_wlogw (Real.log_le_log (by norm_num) (by linarith : 39.5 ≤ z - 1 / 2))
      rw [hT2]; linarith
    · by_cases hz : z ≤ hSeq (k + 1)
      · rw [TSeq_eq_zero_of_le hz]; linarith [G_nonneg z]
      push Not at hz
      have hlog_ge : hSeq k ≤ log (z - 1 / 2) := by
        have : exp (hSeq k) < z - 1 / 2 := by rw [hSeq_succ (by omega)] at hz; linarith
        exact ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)).mpr this).le
      by_cases hk2 : k = 2
      · subst hk2
        by_cases hz40 : z ≤ 40
        · have hG2 := G_ge_2_of_ge_one (le_trans (hSeq_ge_one (by omega)) hz.le)
          have hT3 : TSeq 3 z ≤ 1 := by
            simp only [TSeq, ite_eq_left hz]
            have hu : log (z - 1 / 2) ≤ 3.68 := (Real.log_le_log (by rw [hSeq_succ (by omega : 1 ≤ 2)] at hz; linarith [Real.exp_pos (hSeq 2)]) (by linarith : z - 1 / 2 ≤ 39.5)).trans
              ((log_rat_bounds (x := 39.5) (k := 5) (lo := 3.676) (hi := 3.68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
            have hh2 : (3.21 : ℝ) ≤ hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]
            have hT2_bd : ∀ w ≤ 3.68, TSeq 2 w ≤ 1 := fun w hw => by
              by_cases hw2 : w ≤ hSeq 2
              · rw [TSeq_eq_zero_of_le hw2]; norm_num
              push Not at hw2
              rw [TSeq_two_eq hw2]
              have hv : log (w - 1 / 2) ≤ 1.2 := (Real.log_le_log (by rw [hSeq_two] at hw2; linarith [Real.exp_one_gt_d9]) (by linarith : w - 1 / 2 ≤ 3.18)).trans
                ((log_rat_bounds (x := 3.18) (k := 1) (lo := 1.15) (hi := 1.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2)
              have hv_ge : 1 ≤ log (w - 1 / 2) := by
                have : exp 1 < w - 1 / 2 := by rw [hSeq_two] at hw2; linarith
                exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])).mpr this).le
              have hlv : log (log (w - 1 / 2)) ≤ 0.2 := (Real.log_le_sub_one_of_pos (x := log (w - 1 / 2)) (by linarith)).trans (by linarith)
              nlinarith [Real.log_nonneg hv_ge]
            calc ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w
                ≤ ∫ _w in hSeq 2..log (z - 1 / 2), (1 : ℝ) :=
                  intervalIntegral.integral_mono_on hlog_ge ((TSeq_continuous (by omega)).intervalIntegrable _ _) intervalIntegrable_const
                    (fun w hw => hT2_bd w (hw.2.trans hu))
              _ = log (z - 1 / 2) - hSeq 2 := by simp
              _ ≤ 1 := by linarith
          linarith
        push Not at hz40
        have hG := G_ge_IG hz40.le
        have hlow_nn : 0 ≤ ∫ w in (1 : ℝ)..hSeq 2, G w :=
          intervalIntegral.integral_nonneg (hSeq_ge_one (by omega)) fun w _ => G_nonneg w
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (G_intervalIntegrable 1 (hSeq 2)) (G_intervalIntegrable (hSeq 2) (log (z - 1 / 2)))
        have hmono : 2 * ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w ≤ ∫ w in hSeq 2..log (z - 1 / 2), G w := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hlog_ge
            (((TSeq_continuous (by omega)).intervalIntegrable _ _).const_mul 2)
            (G_intervalIntegrable _ _)
            fun w _ => ih (by omega) w
        have hT3 : TSeq 3 z = ∫ w in hSeq 2..log (z - 1 / 2), TSeq 2 w := by simp only [TSeq, ite_eq_left hz]
        unfold IG at hG; rw [hT3]; linarith
      · have hk3 : 3 ≤ k := by omega
        have hmono_h : ∀ m : ℕ, 4 ≤ m → hSeq 4 ≤ hSeq m := fun m hm => by
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm3 : m = 3
            · subst hm3; exact le_rfl
            · have h1 := ihm (by omega)
              have hm1 : 1 ≤ m := by omega
              rw [hSeq_succ hm1]
              exact h1.trans (by linarith [Real.add_one_le_exp (hSeq m)])
        have h4_ge40 : (40 : ℝ) ≤ hSeq 4 := by
          rw [hSeq_succ (by omega)]
          have h3a : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
          have h3 : (15.15 : ℝ) ≤ hSeq 3 := h3a.trans (hSeq_ge_expTower (k := 3) (by omega))
          have h15 : (40 : ℝ) ≤ exp 15.15 := by
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 4
            rw [← Real.exp_nat_mul] at hp; norm_num at hp
            exact (by linarith : (40 : ℝ) ≤ exp 4).trans (Real.exp_le_exp.mpr (by norm_num))
          linarith [Real.exp_le_exp.mpr h3]
        have hz40 : 40 ≤ z := by linarith [hmono_h (k + 1) (by omega), h4_ge40]
        have hG := G_ge_IG hz40
        have hlow_nn : 0 ≤ ∫ w in (1 : ℝ)..hSeq k, G w :=
          intervalIntegral.integral_nonneg (hSeq_ge_one (by omega)) fun w _ => G_nonneg w
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (G_intervalIntegrable 1 (hSeq k)) (G_intervalIntegrable (hSeq k) (log (z - 1 / 2)))
        have hmono : 2 * ∫ w in hSeq k..log (z - 1 / 2), TSeq k w ≤ ∫ w in hSeq k..log (z - 1 / 2), G w := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hlog_ge
            (((TSeq_continuous (by omega)).intervalIntegrable _ _).const_mul 2)
            (G_intervalIntegrable _ _)
            fun w _ => ih (by omega) w
        have hTk : TSeq (k + 1) z = ∫ w in hSeq k..log (z - 1 / 2), TSeq k w := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
          simp only [TSeq, ite_eq_left hz]
        unfold IG at hG; rw [hTk]; linarith

/-- Helper: `log t / t ≤ 1 / exp 1` for all `t > 0`. -/
private lemma log_div_self_le_inv_exp {t : ℝ} (ht : 0 < t) : log t / t ≤ 1 / exp 1 := by
  have h1 := Real.log_le_sub_one_of_pos (x := t / exp 1) (by positivity)
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  rw [div_le_div_iff₀ ht (Real.exp_pos 1)]
  have hmul : t / exp 1 * exp 1 = t := div_mul_cancel₀ t (Real.exp_pos 1).ne'
  nlinarith [Real.exp_pos 1]

/-- **BGMS25 Lemma 9C** for `k = 2` (`c = 1/2`, `a₂ = 1`): `log z * log_2 z - log z ≤ T_2 z` for `z ≥ e_2`. -/
theorem lemma_9C_two {z : ℝ} (hz : expTower 2 ≤ z) :
    log z * log (log z) - log z ≤ TSeq 2 z := by
  have hh2 : hSeq 2 < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ 2)]) hz
  rw [TSeq_two_eq hh2]
  set v := log z
  set u := log (z - 1 / 2)
  have hz_ge15 : (15.15 : ℝ) ≤ z := exp_exp_one_ge_1515.trans (by simpa [expTower_succ, expTower_zero] using hz)
  have hv_ge_e : exp 1 ≤ v := by
    simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz
  have hu_ge1 : 1 ≤ u := by
    have : exp 1 ≤ z - 1 / 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have huv : u ≤ v := Real.log_le_log (by linarith) (by linarith)
  have hdiff : v * log v - v - (u * log u - u) ≤ (v - u) * log v := by
    have h1 : ∫ t in u..v, log t = (v * log v - v) - (u * log u - u) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le huv] at ht
        exact (((hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith [ht.1]))).sub (hasDerivAt_id t)).congr_deriv (by dsimp only [id]; field_simp [show t ≠ 0 by linarith [ht.1]]; ring))
        ((ContinuousOn.log (continuousOn_id' (Set.Icc u v)) fun t (ht : t ∈ Set.Icc u v) => by linarith [ht.1]).intervalIntegrable_of_Icc huv)
    rw [← h1]
    calc ∫ t in u..v, log t ≤ ∫ _t in u..v, log v :=
          intervalIntegral.integral_mono_on huv
            ((ContinuousOn.log (continuousOn_id' (Set.Icc u v)) fun t (ht : t ∈ Set.Icc u v) => by linarith [ht.1]).intervalIntegrable_of_Icc huv)
            intervalIntegrable_const fun t ht => Real.log_le_log (by linarith [ht.1]) ht.2
      _ = (v - u) * log v := by simp
  have hvmu : (v - u) * log v ≤ 1 := by
    have h1 : v - u ≤ 0.5 / (z - 1 / 2) := by
      dsimp [v, u]; rw [← Real.log_div (by linarith) (by linarith)]
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
      have : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
        have hne2 : z * 2 - 1 ≠ 0 := by linarith
        field_simp [show z - 1 / 2 ≠ 0 by linarith, hne2]; ring
      linarith
    have h2 : log v ≤ v := by linarith [Real.log_le_sub_one_of_pos (x := v) (by linarith [Real.exp_pos 1])]
    have h3 : log z ≤ 2 * sqrt z := by
      have := Real.log_le_rpow_div (x := z) (ε := 1 / 2) (by linarith) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have h4 : (0.5 : ℝ) / (z - 1 / 2) * (2 * sqrt z) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      have := Real.sq_sqrt (by linarith : 0 ≤ z)
      nlinarith [Real.sqrt_nonneg z]
    have hv_nn : 0 ≤ log v := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc (v - u) * log v ≤ (0.5 / (z - 1 / 2)) * log v := mul_le_mul_of_nonneg_right h1 hv_nn
      _ ≤ (0.5 / (z - 1 / 2)) * (2 * sqrt z) := mul_le_mul_of_nonneg_left (h2.trans h3) (div_nonneg (by norm_num) (by linarith))
      _ ≤ 1 := h4
  linarith

/-- **BGMS25 Lemma 9C** for `k = 3` (`c = 1/2`, `a₃ = 1.37`):
`log z * log_2 z * log_3 z - 1.37 * log z * log_2 z ≤ T_3 z` for `z ≥ e_3`. -/
theorem lemma_9C_three {z : ℝ} (hz : expTower 3 ≤ z) :
    log z * log (log z) * log (log (log z)) - 1.37 * (log z * log (log z)) ≤ TSeq 3 z := by
  have hh3 : hSeq 3 < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ 3)]) hz
  set v := log z
  set w := log (z - 1 / 2)
  have he2_ge : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
  have hz_ge : (3 * 10 ^ 6 : ℝ) ≤ z := by
    have h15 : (3 * 10 ^ 6 : ℝ) ≤ exp 15.15 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 15
      rw [← Real.exp_nat_mul] at hp; norm_num at hp
      exact (by linarith : (3 * 10 ^ 6 : ℝ) ≤ exp 15).trans (Real.exp_le_exp.mpr (by norm_num))
    exact (h15.trans (Real.exp_le_exp.mpr he2_ge)).trans (by simpa [expTower_succ] using hz)
  have hv_ge : expTower 2 ≤ v := by simpa [expTower_succ, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz
  have hv_ge15 : (15.15 : ℝ) ≤ v := he2_ge.trans hv_ge
  have hw_ge_h2 : hSeq 2 ≤ w := by
    have : exp (hSeq 2) ≤ z - 1 / 2 := by have h1 := hh3.le; rw [hSeq_succ (by omega)] at h1; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have hlogv_ge_e : exp 1 ≤ log v := by
    simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hv_ge
  have hllv_ge1 : 1 ≤ log (log v) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hlogv_ge_e
  have hvw : w ≤ v := Real.log_le_log (by linarith) (by linarith)
  have hw_ge3 : (3.2 : ℝ) ≤ w := le_trans (by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]) hw_ge_h2
  -- Step 1: TSeq 2 u ≥ log u * (log (log u) - 1) for all u ≥ hSeq 2!
  have hT2_all : ∀ u : ℝ, hSeq 2 ≤ u → log u * log (log u) - log u ≤ TSeq 2 u := by
    intro u hu
    by_cases h2 : expTower 2 ≤ u
    · exact lemma_9C_two h2
    · push Not at h2
      have hlu_pos : 0 < log u := Real.log_pos (by linarith [show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])
      have hll_le : log (log u) ≤ 1 := (Real.log_le_iff_le_exp hlu_pos).mpr
        (by simpa [expTower_succ, expTower_zero, Real.log_exp] using Real.log_le_log (by linarith [hSeq_ge_one (by omega : 1 ≤ 2)]) h2.le)
      have hneg : log u * log (log u) - log u ≤ 0 := by nlinarith
      exact hneg.trans (TSeq_nonneg 2 u)
  -- Step 2: Antiderivative F3(u) = u * log u * log (log u) - u * log u - u * log (log u)
  let F3 : ℝ → ℝ := fun u => u * log u * log (log u) - u * log u - u * log (log u)
  have hF3_deriv : ∀ u ∈ Set.Icc (hSeq 2) w, HasDerivAt F3 (log u * log (log u) - log u - 1 / log u) u := by
    intro u hu
    have hu_ge : (3.2 : ℝ) ≤ u := le_trans (by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]) hu.1
    have hu0 : u ≠ 0 := by linarith
    have hlu_pos : 0 < log u := Real.log_pos (by linarith)
    have hlu0 : log u ≠ 0 := hlu_pos.ne'
    have hll : HasDerivAt (fun t : ℝ => log (log t)) (1 / (u * log u)) u :=
      ((Real.hasDerivAt_log hu0).log hlu0).congr_deriv (by field_simp [hu0, hlu0])
    have hd1 : HasDerivAt (fun t : ℝ => t * log t) (log u + 1) u :=
      ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)).congr_deriv (by dsimp only [id]; field_simp [hu0])
    have hd2 : HasDerivAt (fun t : ℝ => t * log t * log (log t)) ((log u + 1) * log (log u) + 1) u :=
      (hd1.mul hll).congr_deriv (by field_simp [hu0, hlu0])
    have hd3 : HasDerivAt (fun t : ℝ => t * log (log t)) (log (log u) + 1 / log u) u :=
      ((hasDerivAt_id u).mul hll).congr_deriv (by dsimp only [id]; field_simp [hu0, hlu0])
    exact ((hd2.sub hd1).sub hd3).congr_deriv (by ring)
  have hT3_ge_F3 : F3 w - F3 (hSeq 2) ≤ TSeq 3 z := by
    have hT3_eq : TSeq 3 z = ∫ u in hSeq 2..w, TSeq 2 u := by
      change (if hSeq 3 < z then ∫ u in hSeq 2..log (z - 1 / 2), TSeq 2 u else 0) = _
      exact ite_eq_left hh3
    rw [hT3_eq]
    have hcont_g : ContinuousOn (fun u : ℝ => log u * log (log u) - log u) (Set.Icc (hSeq 2) w) := by
      have hlu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, log u ≠ 0 := fun u hu =>
        (Real.log_pos (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])).ne'
      have hu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, u ≠ 0 := fun u hu => by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]
      exact ((ContinuousOn.log continuousOn_id hu_ne).mul (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).sub (ContinuousOn.log continuousOn_id hu_ne)
    have hcont_F3' : ContinuousOn (fun u : ℝ => log u * log (log u) - log u - 1 / log u) (Set.Icc (hSeq 2) w) := by
      have hlu_ne : ∀ u ∈ Set.Icc (hSeq 2) w, log u ≠ 0 := fun u hu =>
        (Real.log_pos (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]])).ne'
      exact hcont_g.sub (continuousOn_const.div (ContinuousOn.log continuousOn_id fun u hu => by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]) hlu_ne)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hF3_deriv u (by rwa [Set.uIcc_of_le hw_ge_h2] at hu))
      (hcont_F3'.intervalIntegrable_of_Icc hw_ge_h2)
    calc F3 w - F3 (hSeq 2) = ∫ u in hSeq 2..w, (log u * log (log u) - log u - 1 / log u) := hftc.symm
      _ ≤ ∫ u in hSeq 2..w, (log u * log (log u) - log u) :=
          intervalIntegral.integral_mono_on hw_ge_h2 (hcont_F3'.intervalIntegrable_of_Icc hw_ge_h2) (hcont_g.intervalIntegrable_of_Icc hw_ge_h2) fun u hu => by
            have : 0 ≤ 1 / log u := div_nonneg zero_le_one (Real.log_nonneg (by linarith [hu.1, show (3.2 : ℝ) ≤ hSeq 2 by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]]))
            linarith
      _ ≤ ∫ u in hSeq 2..w, TSeq 2 u :=
          intervalIntegral.integral_mono_on hw_ge_h2 (hcont_g.intervalIntegrable_of_Icc hw_ge_h2) ((TSeq_continuous (by omega)).intervalIntegrable _ _) fun u hu => hT2_all u hu.1
  -- Step 3: F3 (hSeq 2) ≤ 0!
  have hF3_h2_neg : F3 (hSeq 2) ≤ 0 := by
    dsimp [F3]
    have hh2_pos : 0 < hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_pos 1]
    have hh2_lt : hSeq 2 < 3.22 := by rw [hSeq_two]; linarith [Real.exp_one_lt_d9]
    have hh2_gt : 3.21 < hSeq 2 := by rw [hSeq_two]; linarith [Real.exp_one_gt_d9]
    have hlh2_gt : 1 < log (hSeq 2) := (Real.lt_log_iff_exp_lt hh2_pos).mpr (by linarith [Real.exp_one_lt_d9])
    have hlh2_lt : log (hSeq 2) < exp 1 := by
      have : hSeq 2 < exp (exp 1) := by linarith [exp_exp_one_ge_1515]
      exact (Real.log_lt_iff_lt_exp hh2_pos).mpr this
    have hllh2_pos : 0 ≤ log (log (hSeq 2)) := Real.log_nonneg hlh2_gt.le
    have hllh2_lt1 : log (log (hSeq 2)) ≤ 1 := (Real.log_le_iff_le_exp (by linarith)).mpr hlh2_lt.le
    have h1 : log (hSeq 2) * (log (log (hSeq 2)) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : log (hSeq 2) * (log (log (hSeq 2)) - 1) - log (log (hSeq 2)) ≤ 0 := by linarith
    have h3 : hSeq 2 * (log (hSeq 2) * (log (log (hSeq 2)) - 1) - log (log (hSeq 2))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh2_pos.le h2
    linarith
  -- Step 4: Compare F3 w against v * log v * log (log v) - 1.37 * (v * log v)
  have hlogw_ge1 : 1 ≤ log w := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogw_le : log w ≤ log v := Real.log_le_log (by linarith) hvw
  have hllw_le : log (log w) ≤ log (log v) := Real.log_le_log (by linarith) hlogw_le
  have hterm1 : w * log w ≤ v * log v := mul_le_mul hvw hlogw_le (by linarith) (by linarith)
  have hterm2 : w * log (log w) ≤ 0.368 * (v * log v) := by
    have h1 : log (log v) / log v ≤ 1 / exp 1 := log_div_self_le_inv_exp (by linarith [Real.exp_pos 1])
    have h2 : (1 : ℝ) / exp 1 ≤ 0.368 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
    have h3 : log (log v) ≤ 0.368 * log v := by
      have := h1.trans h2; exact (div_le_iff₀ (by linarith [Real.exp_pos 1])).mp this
    calc w * log (log w) ≤ v * log (log v) := mul_le_mul hvw hllw_le (Real.log_nonneg hlogw_ge1) (by linarith)
      _ ≤ v * (0.368 * log v) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 0.368 * (v * log v) := by ring
  have hterm3 : v * log v * log (log v) - w * log w * log (log w) ≤ 0.002 * (v * log v) := by
    let g : ℝ → ℝ := fun u => u * log u * log (log u)
    have hg_diff : g v - g w ≤ (v - w) * (3 * (v * log v)) := by
      have hdg : ∀ u ∈ Set.Icc w v, HasDerivAt g (log u * log (log u) + log (log u) + 1) u := by
        intro u hu
        have hu_ge : (3.2 : ℝ) ≤ u := hw_ge3.trans hu.1
        have hu0 : u ≠ 0 := by linarith
        have hlu0 : log u ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hll : HasDerivAt (fun t : ℝ => log (log t)) (1 / (u * log u)) u :=
          ((Real.hasDerivAt_log hu0).log hlu0).congr_deriv (by field_simp [hu0, hlu0])
        have hd1 : HasDerivAt (fun t : ℝ => t * log t) (log u + 1) u :=
          ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)).congr_deriv (by dsimp only [id]; field_simp [hu0])
        exact (hd1.mul hll).congr_deriv (by field_simp [hu0, hlu0])
      have hcg : ContinuousOn (fun u : ℝ => log u * log (log u) + log (log u) + 1) (Set.Icc w v) := by
        have hu_ne : ∀ u ∈ Set.Icc w v, u ≠ 0 := fun u hu => by linarith [hw_ge3, hu.1]
        have hlu_ne : ∀ u ∈ Set.Icc w v, log u ≠ 0 := fun u hu => (Real.log_pos (by linarith [hw_ge3, hu.1])).ne'
        exact (((ContinuousOn.log continuousOn_id hu_ne).mul (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).add
          (ContinuousOn.log (ContinuousOn.log continuousOn_id hu_ne) hlu_ne)).add continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hdg u (by rwa [Set.uIcc_of_le hvw] at hu))
        (hcg.intervalIntegrable_of_Icc hvw)
      rw [← hftc]
      calc ∫ u in w..v, (log u * log (log u) + log (log u) + 1)
          ≤ ∫ _u in w..v, 3 * (v * log v) := by
            refine intervalIntegral.integral_mono_on hvw (hcg.intervalIntegrable_of_Icc hvw) intervalIntegrable_const fun u hu => ?_
            have hlu_le : log u ≤ log v := Real.log_le_log (by linarith [hu.1]) hu.2
            have hllu_le : log (log u) ≤ log (log v) := Real.log_le_log (by linarith [hlogw_ge1, Real.log_le_log (by linarith) hu.1]) hlu_le
            have hllu_nn : 0 ≤ log (log u) := Real.log_nonneg (hlogw_ge1.trans (Real.log_le_log (by linarith) hu.1))
            have h1 : log (log v) ≤ v := (Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos 1])).trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < v)])
            have h2 : log (log v) ≤ v * log v := by nlinarith [hllv_ge1, hlogv_ge_e, Real.exp_one_gt_d9]
            have h3 : 1 ≤ v * log v := by nlinarith [hlogv_ge_e, Real.exp_one_gt_d9]
            have h4 : log u * log (log u) ≤ v * log v := by nlinarith [hlogw_ge1]
            linarith
        _ = (v - w) * (3 * (v * log v)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hvw_le : v - w ≤ 1 / z := by
      dsimp [v, w]; rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
      have h2 : z / (z - 1 / 2) - 1 = 0.5 / (z - 1 / 2) := by
        have hne2 : z * 2 - 1 ≠ 0 := by linarith
        field_simp [show z - 1 / 2 ≠ 0 by linarith, hne2]; ring
      have h3 : (0.5 : ℝ) / (z - 1 / 2) ≤ 1 / z := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    have h3z : (1 / z) * 3 ≤ 0.002 := by
      have hz_pos : 0 < z := by linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hz_pos]; linarith
    have hvlog_nn : 0 ≤ v * log v := mul_nonneg (by linarith) (by linarith [Real.exp_pos 1])
    calc g v - g w ≤ (v - w) * (3 * (v * log v)) := hg_diff
      _ ≤ (1 / z) * (3 * (v * log v)) := mul_le_mul_of_nonneg_right hvw_le (by linarith)
      _ = ((1 / z) * 3) * (v * log v) := by ring
      _ ≤ 0.002 * (v * log v) := mul_le_mul_of_nonneg_right h3z hvlog_nn
  linarith

/-! ## Section 4b: BGMS25 Lemma 8C and `erdos_320_variants_lower` -/

private lemma expTower_mono {a b : ℕ} (hab : a ≤ b) : expTower a ≤ expTower b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [expTower_succ]; linarith [Real.add_one_le_exp (expTower m)])

private lemma prod_log_iter_deriv {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : expTower (m - 1) < w) :
    HasDerivAt (fun t : ℝ => t * ∏ j ∈ Finset.Icc 1 m, log^[j] t)
      ((∏ j ∈ Finset.Icc 1 m, log^[j] w) +
        ∑ i ∈ Finset.Icc 2 (m + 1), ∏ j ∈ Finset.Icc i m, log^[j] w) w := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hw0 : 0 < w := lt_of_lt_of_le (expTower_pos 0) hw.le
      simp only [Finset.Icc_self, Finset.prod_singleton, Function.iterate_one]
      rw [Finset.sum_singleton, show Finset.Icc 2 (0 + 1) = ∅ by decide, Finset.prod_empty]
      exact ((hasDerivAt_id w).mul (Real.hasDerivAt_log hw0.ne')).congr_deriv (by dsimp only [id]; field_simp [hw0.ne'])
    · have hm1 : 1 ≤ m := by omega
      have hwm : expTower (m - 1) < w := lt_of_le_of_lt (expTower_mono (by omega : m - 1 ≤ m)) (by simpa using hw)
      have hih := ih hm1 hwm
      have hlm_gt1 : 1 < log^[m] w := by
        have hexp : expTower m < w := by simpa using hw
        have hiter : ∀ r : ℕ, ∀ x : ℝ, expTower r < x → 1 < log^[r] x := fun r => by
          induction r with
          | zero => intro x hx; simpa [expTower_zero] using hx
          | succ r ihr =>
            intro x hx; rw [expTower_succ] at hx
            rw [log_iter_succ]
            exact ihr (log x) ((Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) hx.le)).mpr hx)
        exact hiter m w hexp
      have hpos_j : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < log^[j] w := fun j hj1 hjm => by
        have hiter : ∀ r : ℕ, ∀ x : ℝ, expTower r ≤ x → 1 ≤ log^[r] x := fun r => by
          induction r with
          | zero => intro x hx; simpa [expTower_zero] using hx
          | succ r ihr =>
            intro x hx; rw [expTower_succ] at hx
            rw [log_iter_succ]
            exact ihr (log x) ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx)
        have hle : expTower j ≤ w := (expTower_mono hjm).trans (by simpa using hw.le)
        exact lt_of_lt_of_le zero_lt_one (hiter j w hle)
      have hderiv_iter : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
          HasDerivAt (fun t : ℝ => log^[r] t) (1 / (w * ∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w)) w := by
        intro r hr1 hrm
        induction r with
        | zero => omega
        | succ r ihr =>
          by_cases hr0 : r = 0
          · subst hr0; simp only [
              show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, mul_one]
            exact (Real.hasDerivAt_log (lt_of_lt_of_le (expTower_pos _) hw.le).ne').congr_deriv (by ring)
          · have hprev := ihr (by omega) (by omega)
            have hpos_r : 0 < log^[r] w := hpos_j r (by omega) (by omega)
            have hcomp : HasDerivAt (fun t : ℝ => log (log^[r] t))
                ((log^[r] w)⁻¹ * (1 / (w * ∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w))) w :=
              (Real.hasDerivAt_log hpos_r.ne').comp w hprev
            have heq_fn : (fun t : ℝ => log^[r + 1] t) = fun t : ℝ => log (log^[r] t) :=
              funext fun t => log_iter_succ' r t
            rw [heq_fn]
            refine hcomp.congr_deriv ?_
            rw [show r + 1 - 1 = r by omega,
                show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
            have h1 : w ≠ 0 := (lt_of_lt_of_le (expTower_pos _) hw.le).ne'
            have h2 : log^[r] w ≠ 0 := hpos_r.ne'
            have h3 : (∏ j ∈ Finset.Icc 1 (r - 1), log^[j] w) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
            field_simp
      have hd_last := hderiv_iter (m + 1) (by omega) le_rfl
      rw [show m + 1 - 1 = m by omega] at hd_last
      have hsplit_prod : (fun t : ℝ => t * ∏ j ∈ Finset.Icc 1 (m + 1), log^[j] t) =
          fun t : ℝ => (t * ∏ j ∈ Finset.Icc 1 m, log^[j] t) * log^[m + 1] t := by
        ext t; rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]; ring
      rw [hsplit_prod]
      refine (hih.mul hd_last).congr_deriv ?_
      have h1 : w ≠ 0 := (lt_of_lt_of_le (expTower_pos _) hw.le).ne'
      have h2 : (∏ j ∈ Finset.Icc 1 m, log^[j] w) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).ne'
      have hprod_add : (∏ j ∈ Finset.Icc 1 (m + 1), log^[j] w) = (∏ j ∈ Finset.Icc 1 m, log^[j] w) * log^[m + 1] w := by
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]; ring
      have hsum_add : ∑ i ∈ Finset.Icc 2 (m + 2), ∏ j ∈ Finset.Icc i (m + 1), log^[j] w =
          (∑ i ∈ Finset.Icc 2 (m + 1), ∏ j ∈ Finset.Icc i m, log^[j] w) * log^[m + 1] w + 1 := by
        rw [show Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), show Finset.Icc (m + 2) (m + 1) = ∅ by simp, Finset.prod_empty, add_comm, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [show Finset.Icc i (m + 1) = insert (m + 1) (Finset.Icc i m) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp)]; ring
      rw [hprod_add, hsum_add]; field_simp; ring

private lemma continuousOn_finset_prod_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    {ι : Type*} (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∏ i ∈ I, f i x) s := by
  induction I using Finset.cons_induction with
  | empty => simp [continuousOn_const]
  | cons a I ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self _ _)).mul (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_finset_sum_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    {ι : Type*} (I : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ I, f i x) s := by
  induction I using Finset.cons_induction with
  | empty => simp [continuousOn_const]
  | cons a I ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma log_iter_ge_one_of_expTower_le {r : ℕ} {x : ℝ} (h : expTower r ≤ x) : 1 ≤ log^[r] x := by
  induction r generalizing x with
  | zero => simpa [expTower_zero] using h
  | succ r ih =>
    rw [expTower_succ] at h; rw [log_iter_succ]
    exact ih ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h)

private lemma log_iter_ge_expTower_of_expTower_le {r k : ℕ} (hrk : r ≤ k) {x : ℝ} (h : expTower k ≤ x) :
    expTower (k - r) ≤ log^[r] x := by
  induction r generalizing k x with
  | zero => simpa using h
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [expTower_succ] at h
      have h1 : expTower k' ≤ log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
      rw [log_iter_succ]
      simpa [Nat.succ_sub_succ] using ih (by omega) h1

private lemma finset_prod_le_prod_aux {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self _ _))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      ((hf a (Finset.mem_cons_self _ _)).trans (hfg a (Finset.mem_cons_self _ _)))

/-- **BGMS25 Lemma 8C** (`c = 1/2`): induction step from `k - 1` to `k` for `k ≥ 3`. -/
theorem lemma_8C {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : 1 ≤ a)
    (hprev : ∀ z : ℝ, expTower (k - 1) ≤ z →
      (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] z) ≤ TSeq (k - 1) z)
    {z : ℝ} (hz : expTower k ≤ z) :
    (∏ j ∈ Finset.Icc 1 k, log^[j] z) -
      (a + 1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) *
        (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) ≤ TSeq k z := by
  -- Extend hprev to all w ≥ expTower (k - 2)
  have hprev_all : ∀ w : ℝ, expTower (k - 2) ≤ w →
      (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] w) - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) ≤ TSeq (k - 1) w := by
    intro w hw
    by_cases h1 : expTower (k - 1) ≤ w
    · exact hprev w h1
    push Not at h1
    have hlast_le1 : log^[k - 1] w ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hall1 : ∀ i ≤ k - 1, 1 ≤ log^[i] w := fun i hi => by
        by_cases heq : i = k - 1
        · rw [heq]; exact hgt.le
        · exact log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : i ≤ k - 2)).trans hw)
      have := expTower_le_iff_le_log_iter.mpr hall1
      linarith
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w :=
      Finset.prod_nonneg fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : j ≤ k - 2)).trans hw))
    have hfac : (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] w) = (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) * log^[k - 1] w := by
      rw [show Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hfac]
    have hneg : (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) * log^[k - 1] w - a * (∏ j ∈ Finset.Icc 1 (k - 2), log^[j] w) ≤ 0 := by nlinarith
    exact hneg.trans (TSeq_nonneg (k - 1) w)
  have hhk : hSeq k < z := lt_of_lt_of_le (by linarith [hSeq_add_one_le_expTower (by omega : 2 ≤ k)]) hz
  set w := log (z - 1 / 2)
  have hz_ge1 : (15 : ℝ) ≤ z := by
    have h3 := expTower_mono (by omega : 2 ≤ k)
    have h2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
    linarith
  have hw_ge_h : hSeq (k - 1) ≤ w := by
    have : exp (hSeq (k - 1)) ≤ z - 1 / 2 := by
      have h1 : hSeq k ≤ z := hhk.le
      rw [show k = (k - 1) + 1 by omega, hSeq_succ (by omega)] at h1; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have he_le_h : expTower (k - 2) ≤ hSeq (k - 1) := by
    have := hSeq_ge_expTower (k := k - 1) (by omega)
    simpa [show k - 1 - 1 = k - 2 by omega] using this
  have he_le_w : expTower (k - 2) ≤ w := he_le_h.trans hw_ge_h
  have hw_le_logz : w ≤ log z := Real.log_le_log (by linarith) (by linarith)
  have hTk_eq : TSeq k z = ∫ t in hSeq (k - 1)..w, TSeq (k - 1) t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    change (if hSeq (m + 2) < z then ∫ t in hSeq (m + 1)..log (z - 1 / 2), TSeq (m + 1) t else 0) = _
    exact ite_eq_left hhk
  have hTk_ext : TSeq k z = ∫ t in expTower (k - 2)..w, TSeq (k - 1) t := by
    rw [hTk_eq]
    have hzero : ∫ t in expTower (k - 2)..hSeq (k - 1), TSeq (k - 1) t = 0 := by
      calc ∫ t in expTower (k - 2)..hSeq (k - 1), TSeq (k - 1) t
          = ∫ _t in expTower (k - 2)..hSeq (k - 1), (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le he_le_h] at ht; exact TSeq_eq_zero_of_le ht.2
        _ = 0 := by simp
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) (expTower (k - 2)) (hSeq (k - 1)))
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) (hSeq (k - 1)) w)
    linarith
  have hcont_log_iter : ∀ r : ℕ, r ≤ k - 1 →
      ContinuousOn (fun t : ℝ => log^[r] t) (Set.Icc (expTower (k - 2)) (log z)) := fun r => by
    induction r with
    | zero => intro _; simpa [Function.iterate_zero] using continuousOn_id' (Set.Icc (expTower (k - 2)) (log z))
    | succ r ihr =>
      intro hr
      have hpos_r : ∀ t ∈ Set.Icc (expTower (k - 2)) (log z), log^[r] t ≠ 0 := fun t ht => by
        linarith [log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : r ≤ k - 2)).trans ht.1)]
      have heq : (fun t : ℝ => log^[r + 1] t) = fun t : ℝ => log (log^[r] t) := funext fun t => log_iter_succ' r t
      rw [heq]; exact ContinuousOn.log (ihr (by omega)) hpos_r
  have hcont_p1 : ContinuousOn (fun t : ℝ => ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (Finset.mem_Icc.mp hj).2
  have hcont_p2 : ContinuousOn (fun t : ℝ => ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t) (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hcont_sum : ContinuousOn (fun t : ℝ => ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t)
      (Set.Icc (expTower (k - 2)) (log z)) :=
    continuousOn_finset_sum_aux _ _ fun i _ =>
      continuousOn_finset_prod_aux _ _ fun j hj => hcont_log_iter j (Finset.mem_Icc.mp hj).2
  set A := ∫ t in expTower (k - 2)..w, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  set B := ∫ t in expTower (k - 2)..w, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t
  have hTk_AB : A - a * B ≤ TSeq k z := by
    rw [hTk_ext]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      (((hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w).const_mul a)
    rw [intervalIntegral.integral_const_mul] at hsub
    have : A - a * B = ∫ t in expTower (k - 2)..w, ((∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) - a * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t) :=
      hsub.symm
    rw [this]
    exact intervalIntegral.integral_mono_on he_le_w
      (by
        have heq_p := (hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).sub ((continuousOn_const (c := a)).mul (hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)))
        exact heq_p.intervalIntegrable_of_Icc he_le_w)
      ((TSeq_continuous (k := k - 1) (by omega)).intervalIntegrable (μ := volume) _ _)
      fun t ht => hprev_all t ht.1
  -- Rewrite A = A1 - A2
  set A1 := ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  set A2 := ∫ t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t
  have hA_eq : A = A1 - A2 := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_p1.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      ((hcont_p1.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc (μ := volume) hw_le_logz)
    linarith
  -- Shift helper: ∏ j ∈ Icc r (k-1), log^[j] (log z) = ∏ j ∈ Icc (r+1) k, log^[j] z
  have hprod_shift : ∀ (r : ℕ), ∏ j ∈ Finset.Icc r (k - 1), log^[j] (log z) = ∏ j ∈ Finset.Icc (r + 1) k, log^[j] z := fun r => by
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rw [log_iter_succ]
  -- Bound A2 ≤ (∏ j ∈ Icc 3 k, log^[j] z)
  have hA2_le : A2 ≤ ∏ j ∈ Finset.Icc 3 k, log^[j] z := by
    have hmono_int : A2 ≤ (log z - w) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) := by
      calc A2 ≤ ∫ _t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) :=
            intervalIntegral.integral_mono_on hw_le_logz
              ((hcont_p1.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc hw_le_logz)
              intervalIntegrable_const fun t ht =>
                finset_prod_le_prod_aux _
                  (fun j hj => by
                    by_cases hjm : j = k - 1
                    · rw [hjm, show k - 1 = (k - 2) + 1 by omega, log_iter_succ']
                      exact Real.log_nonneg (log_iter_ge_one_of_expTower_le (r := k - 2) (he_le_w.trans ht.1))
                    · exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans ht.1))))
                  (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans (he_le_w.trans ht.1))))
        _ = (log z - w) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) := by simp
    rw [hprod_shift 1] at hmono_int
    have hdiff_le : log z - w ≤ 1 / (log^[2] z) := by
      have h1 : log z - w ≤ 1 / (2 * z - 1) := by
        dsimp [w]; rw [← Real.log_div (by linarith) (by linarith)]
        have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < z / (z - 1 / 2))
        have h3 : z / (z - 1 / 2) - 1 = 1 / (2 * z - 1) := by
          rw [div_sub_one (by linarith : z - 1 / 2 ≠ 0),
              div_eq_div_iff (by linarith : z - 1 / 2 ≠ 0) (by linarith : 2 * z - 1 ≠ 0)]
          ring
        linarith
      have h2 : log^[2] z ≤ 2 * z - 1 := by
        have hll : log (log z) ≤ log z := by linarith [Real.log_le_sub_one_of_pos (x := log z) (Real.log_pos (by linarith))]
        have hl : log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
        rw [show log^[2] z = log (log z) by rfl]; linarith
      exact h1.trans (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : 2 ≤ k)).trans hz))) h2)
    have hprod2_split : ∏ j ∈ Finset.Icc 2 k, log^[j] z = log^[2] z * ∏ j ∈ Finset.Icc 3 k, log^[j] z := by
      rw [show Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
    have hlog2_pos : 0 < log^[2] z := lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : 2 ≤ k)).trans hz))
    have hprod3_nn : 0 ≤ ∏ j ∈ Finset.Icc 3 k, log^[j] z := Finset.prod_nonneg fun j hj =>
      le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz))
    calc A2 ≤ (log z - w) * ∏ j ∈ Finset.Icc 2 k, log^[j] z := hmono_int
      _ ≤ (1 / log^[2] z) * (log^[2] z * ∏ j ∈ Finset.Icc 3 k, log^[j] z) := by
          rw [hprod2_split]; exact mul_le_mul_of_nonneg_right hdiff_le (mul_nonneg hlog2_pos.le hprod3_nn)
      _ = ∏ j ∈ Finset.Icc 3 k, log^[j] z := by field_simp
  -- Bound A1 via integration by parts (using prod_log_iter_deriv)
  have hA1_ge : (∏ j ∈ Finset.Icc 1 k, log^[j] z) -
      log z * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) +
      expTower (k - 2) * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) ≤ A1 := by
    have hftc : (log z * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z)) -
        (expTower (k - 2) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (expTower (k - 2))) =
        A1 + ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t := by
      have hderiv_I : ∀ t ∈ Set.Ioo (expTower (k - 2)) (log z),
          HasDerivAt (fun s : ℝ => s * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] s)
            ((∏ j ∈ Finset.Icc 1 (k - 1), log^[j] t) +
              ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t) t := by
        intro t ht
        simpa [show (k - 1) - 1 = k - 2 by omega, show (k - 1) + 1 = k by omega] using
          prod_log_iter_deriv (m := k - 1) (by omega) ht.1
      have hcont_F : ContinuousOn (fun s : ℝ => s * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] s)
          (Set.Icc (expTower (k - 2)) (log z)) := continuousOn_id.mul hcont_p1
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (he_le_w.trans hw_le_logz)
        hcont_F hderiv_I ((hcont_p1.add hcont_sum).intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))
      rw [intervalIntegral.integral_add (hcont_p1.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))
            (hcont_sum.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz))] at h1
      exact h1.symm
    have hlow0 : ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (expTower (k - 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by
        rw [show k - 1 = (k - 2) + 1 by omega, log_iter_succ', log_iter_expTower_self, Real.log_one])
    have htop : log z * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] (log z) = ∏ j ∈ Finset.Icc 1 k, log^[j] z := by
      rw [hprod_shift 1, show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), Function.iterate_one]
    have hsum_le : ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t ≤
        (log z - expTower (k - 2)) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z := by
      have hconst_eq : ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) =
          ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z :=
        Finset.sum_congr rfl fun i _ => hprod_shift i
      rw [← hconst_eq]
      calc ∫ t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] t
          ≤ ∫ _t in expTower (k - 2)..log z, ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) := by
            refine intervalIntegral.integral_mono_on (he_le_w.trans hw_le_logz)
              (hcont_sum.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz)) intervalIntegrable_const fun t ht =>
                Finset.sum_le_sum fun i _ => finset_prod_le_prod_aux _
                  (fun j hj => by
                    by_cases hjm : j = k - 1
                    · subst hjm; rw [show k - 1 = (k - 2) + 1 by omega, log_iter_succ']
                      exact Real.log_nonneg (log_iter_ge_one_of_expTower_le ht.1)
                    · exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans ht.1)))
                  (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans ht.1)))
        _ = (log z - expTower (k - 2)) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc i (k - 1), log^[j] (log z) := by simp
    rw [hlow0, mul_zero, sub_zero, htop] at hftc
    linarith
  -- Bound B ≤ ∏ j ∈ Icc 1 (k - 1), log^[j] z
  have hB_le1 : B ≤ ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont_p2.mono (Set.Icc_subset_Icc_right hw_le_logz)).intervalIntegrable_of_Icc (μ := volume) he_le_w)
      ((hcont_p2.mono (Set.Icc_subset_Icc_left he_le_w)).intervalIntegrable_of_Icc (μ := volume) hw_le_logz)
    have hnn : 0 ≤ ∫ t in w..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t :=
      intervalIntegral.integral_nonneg hw_le_logz fun t ht => Finset.prod_nonneg fun j hj =>
        le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans ht.1)))
    exact (le_add_of_nonneg_right hnn).trans_eq hsp
  have hB_le : B ≤ ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
    calc B ≤ ∫ t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] t := hB_le1
      _ ≤ ∫ _t in expTower (k - 2)..log z, ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) :=
          intervalIntegral.integral_mono_on (he_le_w.trans hw_le_logz)
            (hcont_p2.intervalIntegrable_of_Icc (he_le_w.trans hw_le_logz)) intervalIntegrable_const fun t ht =>
              finset_prod_le_prod_aux _
                (fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans ht.1)))
                (fun j hj => log_iter_mono_of_ge ht.2 fun r hr =>
                    lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : r ≤ k - 2)).trans ht.1)))
      _ = (log z - expTower (k - 2)) * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) := by simp
      _ ≤ log z * ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) :=
          mul_le_mul_of_nonneg_right (by linarith [expTower_pos (k - 2)]) (Finset.prod_nonneg fun j hj =>
            le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ k - 2)).trans (he_le_w.trans hw_le_logz))))
      _ = ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
          have : ∏ j ∈ Finset.Icc 1 (k - 2), log^[j] (log z) = ∏ j ∈ Finset.Icc 2 (k - 1), log^[j] z := by
            refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ _ j₂ _ h; omega
            · intro i hi; simp only [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; rw [log_iter_succ]
          rw [this, show Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.prod_insert (by simp), Function.iterate_one]
  -- Cancel A2 against e_{k-2} * sum ≥ ∏_{j=3}^k log^[j] z
  have he_sum : ∏ j ∈ Finset.Icc 3 k, log^[j] z ≤
      expTower (k - 2) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z := by
    have hmem2 : 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 := Finset.single_le_sum (f := fun i => ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z)
      (fun i _ => Finset.prod_nonneg fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz))) hmem2
    calc ∏ j ∈ Finset.Icc 3 k, log^[j] z = 1 * ∏ j ∈ Finset.Icc 3 k, log^[j] z := (one_mul _).symm
      _ ≤ expTower (k - 2) * ∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z :=
          mul_le_mul (expTower_ge_one _) h1
            (Finset.prod_nonneg fun j hj => le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (Finset.mem_Icc.mp hj).2).trans hz)))
            (expTower_pos _).le
  -- Bound log z * ∑_{i=2}^k ∏_{j=i+1}^k log^[j] z ≤ (1/e_{k-2} + (k-2)/(e_{k-2}*e_{k-3})) * ∏_{j=1}^{k-1} log^[j] z
  have hratio_sum : log z * (∑ i ∈ Finset.Icc 2 k, ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z) ≤
      (1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) *
        ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
    have hterm : ∀ i ∈ Finset.Icc 2 k,
        log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z ≤
        (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) *
          ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hpos_j : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < log^[j] z := fun j _ hjk =>
        lt_of_lt_of_le zero_lt_one (log_iter_ge_one_of_expTower_le ((expTower_mono hjk).trans hz))
      have hsplit_lhs : log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z =
          (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) * (log^[k] z / ∏ j ∈ Finset.Icc 2 i, log^[j] z) := by
        have hd_ne : (∏ j ∈ Finset.Icc 2 i, log^[j] z) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (by have := (Finset.mem_Icc.mp hj).1; omega) (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
        by_cases hik : i = k
        · rw [hik]
          have hI1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hI2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have he : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
          rw [he, Finset.prod_empty, mul_one, hI1, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), Function.iterate_one,
              hI2, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
          have hk_ne : log^[k] z ≠ 0 := (hpos_j k (by omega) le_rfl).ne'
          have hmid_ne : (∏ j ∈ Finset.Icc 2 (k - 1), log^[j] z) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j hj => (hpos_j j (by have := (Finset.mem_Icc.mp hj).1; omega) (by have := (Finset.mem_Icc.mp hj).2; omega)).ne'
          field_simp
        · have hi_le : i ≤ k - 1 := by omega
          have h1 : ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z =
              log z * (∏ j ∈ Finset.Icc 2 i, log^[j] z) * (∏ j ∈ Finset.Icc (i + 1) (k - 1), log^[j] z) := by
            have hI1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hI2 : Finset.Icc 2 (k - 1) = Finset.Icc 2 i ∪ Finset.Icc (i + 1) (k - 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            rw [hI1, Finset.prod_insert (by simp), Function.iterate_one, hI2,
                Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega)]; ring
          have h2 : ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z = (∏ j ∈ Finset.Icc (i + 1) (k - 1), log^[j] z) * log^[k] z := by
            rw [show Finset.Icc (i + 1) k = insert k (Finset.Icc (i + 1) (k - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
          rw [h1, h2]; field_simp
      rw [hsplit_lhs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j hj => (hpos_j j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)).le)
      -- Bound log^[k] z / ∏_{j=2}^i log^[j] z
      have hratio_dec : ∀ r : ℕ, r < k → log^[r + 1] z / log^[r] z ≤ expTower (k - r - 1) / expTower (k - r) := by
        intro r hrk
        have hlr_ge : expTower (k - r) ≤ log^[r] z := log_iter_ge_expTower_of_expTower_le hrk.le hz
        have hlr_pos : 0 < log^[r] z := lt_of_lt_of_le (expTower_pos _) hlr_ge
        have he_ge_e : exp 1 ≤ expTower (k - r) := by
          simpa [expTower_succ, expTower_zero] using expTower_mono (by omega : 1 ≤ k - r)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlr_pos (expTower_pos (k - r)))
        rw [Real.log_div hlr_pos.ne' (expTower_pos _).ne'] at h1
        have hlog_e : log (expTower (k - r)) = expTower (k - r - 1) := by
          have heq : expTower (k - r) = exp (expTower (k - r - 1)) := by
            conv_lhs => rw [show k - r = (k - r - 1) + 1 by omega, expTower_succ]
          rw [heq, Real.log_exp]
        rw [hlog_e] at h1
        rw [log_iter_succ' r z, div_le_div_iff₀ hlr_pos (expTower_pos _)]
        have hle_e : expTower (k - r - 1) ≤ expTower (k - r) := expTower_mono (by omega)
        have hpos_e : 0 < expTower (k - r) := expTower_pos _
        -- Need: log (log^[r] z) * e ≤ e' * log^[r] z, wait: e' ≥ 1 so (e'/e)*t - log t ≥ 0 iff e'/e ≥ 1/e (true since e' ≥ 1!)
        have he'_ge1 : 1 ≤ expTower (k - r - 1) := expTower_ge_one _
        have hq_ge1 : 1 ≤ log^[r] z / expTower (k - r) := (one_le_div hpos_e).mpr hlr_ge
        have hmul_c : log^[r] z / expTower (k - r) * expTower (k - r) = log^[r] z := div_mul_cancel₀ _ hpos_e.ne'
        nlinarith
      have htelescope : ∀ i : ℕ, 2 ≤ i → i ≤ k → log^[k] z / log^[i] z ≤ 1 / expTower (k - i) := by
        intro i hi2 hik
        have hstep : ∀ d : ℕ, i + d ≤ k → log^[i + d] z / log^[i] z ≤ expTower (k - (i + d)) / expTower (k - i) := fun d => by
          induction d with
          | zero => intro _; simp [div_self (hpos_j i (by omega) hik).ne', div_self (expTower_pos _).ne']
          | succ d ihd =>
            intro hid
            have h1 := ihd (by omega)
            have h2 := hratio_dec (i + d) (by omega)
            have hpos1 : 0 < log^[i + d] z := hpos_j (i + d) (by omega) (by omega)
            calc log^[i + (d + 1)] z / log^[i] z
                = (log^[i + d + 1] z / log^[i + d] z) * (log^[i + d] z / log^[i] z) := by
                  rw [show i + (d + 1) = i + d + 1 by omega]; field_simp
              _ ≤ (expTower (k - (i + d) - 1) / expTower (k - (i + d))) * (expTower (k - (i + d)) / expTower (k - i)) :=
                  mul_le_mul h2 h1 (div_nonneg hpos1.le (hpos_j i (by omega) hik).le) (div_nonneg (expTower_pos _).le (expTower_pos _).le)
              _ = expTower (k - (i + (d + 1))) / expTower (k - i) := by
                  rw [show k - (i + d) - 1 = k - (i + (d + 1)) by omega]
                  field_simp [(expTower_pos (k - (i + d))).ne', (expTower_pos (k - i)).ne']
        have := hstep (k - i) (by omega)
        simpa [show i + (k - i) = k by omega, expTower_zero] using this
      by_cases hi2 : i = 2
      · subst hi2; simp only [Finset.Icc_self, Finset.prod_singleton]
        exact htelescope 2 le_rfl (by omega)
      · rw [ite_eq_right hi2]
        have hi3 : 3 ≤ i := by omega
        have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 i := fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj; simp only [Finset.mem_Icc]; rcases hj with rfl|rfl <;> omega
        have hprod_ge : log^[2] z * log^[3] z ≤ ∏ j ∈ Finset.Icc 2 i, log^[j] z := by
          calc log^[2] z * log^[3] z = ∏ j ∈ ({2, 3} : Finset ℕ), log^[j] z := by simp
            _ ≤ ∏ j ∈ Finset.Icc 2 i, log^[j] z := by
                have hone_prod : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ log^[j] z) → 1 ≤ ∏ j ∈ s, log^[j] z := fun s hs => by
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons a s' ha ih =>
                    rw [Finset.prod_cons]
                    exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_cons_self _ _)) (ih fun j hj => hs j (Finset.mem_cons_of_mem hj))
                have hdiff_ge : 1 ≤ ∏ j ∈ Finset.Icc 2 i \ ({2, 3} : Finset ℕ), log^[j] z :=
                  hone_prod _ fun j hj =>
                    log_iter_ge_one_of_expTower_le ((expTower_mono (by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).2; omega : j ≤ k)).trans hz)
                have hsp := (Finset.prod_sdiff hsub (f := fun j => log^[j] z)).symm
                have h23_nn : 0 ≤ ∏ j ∈ ({2, 3} : Finset ℕ), log^[j] z := Finset.prod_nonneg fun j hj =>
                  le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl|rfl <;> omega : j ≤ k)).trans hz))
                rw [hsp]; nlinarith
        have hfac2 : log^[2] z ≥ expTower (k - 2) := log_iter_ge_expTower_of_expTower_le (by omega) hz
        have hfac3 : log^[k] z / log^[3] z ≤ 1 / expTower (k - 3) := htelescope 3 (by omega) (by omega)
        calc log^[k] z / ∏ j ∈ Finset.Icc 2 i, log^[j] z
            ≤ log^[k] z / (log^[2] z * log^[3] z) :=
              div_le_div_of_nonneg_left (hpos_j k (by omega) le_rfl).le (mul_pos (hpos_j 2 (by omega) (by omega)) (hpos_j 3 (by omega) (by omega))) hprod_ge
          _ = (1 / log^[2] z) * (log^[k] z / log^[3] z) := by ring
          _ ≤ (1 / expTower (k - 2)) * (1 / expTower (k - 3)) :=
              mul_le_mul (one_div_le_one_div_of_le (expTower_pos _) hfac2) hfac3 (div_nonneg (hpos_j k (by omega) le_rfl).le (hpos_j 3 (by omega) (by omega)).le) (one_div_nonneg.mpr (expTower_pos _).le)
          _ = 1 / (expTower (k - 2) * expTower (k - 3)) := by ring
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Icc 2 k, log z * ∏ j ∈ Finset.Icc (i + 1) k, log^[j] z
        ≤ ∑ i ∈ Finset.Icc 2 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.Icc 2 k, if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 / expTower (k - 2) + ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3))) * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z := by
          congr 1
          rw [show Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) by ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ite_eq_left rfl]
          have hsum_rest : ∑ i ∈ Finset.Icc 3 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) =
              ((k - 2 : ℕ) : ℝ) / (expTower (k - 2) * expTower (k - 3)) := by
            have hc : ∀ i ∈ Finset.Icc 3 k, (if i = 2 then 1 / expTower (k - 2) else 1 / (expTower (k - 2) * expTower (k - 3))) =
                1 / (expTower (k - 2) * expTower (k - 3)) := fun i hi => ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show k + 1 - 3 = k - 2 by omega]; ring
          rw [hsum_rest]
  have haB : a * B ≤ a * ∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z :=
    mul_le_mul_of_nonneg_left hB_le (by linarith)
  linarith

private lemma expTower_three_ge : (3 * 10 ^ 6 : ℝ) ≤ expTower 3 := by
  have he2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
  have h15 : (3 * 10 ^ 6 : ℝ) ≤ exp 15 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1) 15
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  exact h15.trans (by rw [expTower_succ]; exact Real.exp_le_exp.mpr (by linarith))

private lemma expTower_ge_double (m : ℕ) : 2 * expTower m ≤ expTower (m + 1) := by
  rw [expTower_succ]
  have h1 : 1 ≤ expTower m := expTower_ge_one m
  have h2 := Real.add_one_le_exp (expTower m - 1)
  have h3 : exp (expTower m) = exp 1 * exp (expTower m - 1) := by rw [← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_one_gt_d9]

private lemma aSeq_le_15 (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ 3 / 2 ∧
      ∀ z : ℝ, expTower k ≤ z →
        (∏ j ∈ Finset.Icc 1 k, log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (k - 1), log^[j] z) ≤ TSeq k z := by
  have hmain : ∀ m : ℕ, 3 ≤ m →
      ∃ a : ℝ, 1 ≤ a ∧ a ≤ 1.49 - (1 / (2 ^ (m - 3) : ℝ)) * 0.005 ∧
        ∀ z : ℝ, expTower m ≤ z →
          (∏ j ∈ Finset.Icc 1 m, log^[j] z) - a * (∏ j ∈ Finset.Icc 1 (m - 1), log^[j] z) ≤ TSeq m z := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 2
      · subst hm2
        refine ⟨1.37, by norm_num, by norm_num, fun z hz => ?_⟩
        rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
            show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide]
        simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2,3}:Finset ℕ)),
                   Finset.prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),
                   Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
                   Finset.prod_singleton, Function.iterate_one]
        simpa [show log^[2] z = log (log z) from rfl, show log^[3] z = log (log (log z)) from rfl, mul_assoc] using lemma_9C_three hz
      by_cases hm3 : m = 3
      · subst hm3
        have hstep4 : 1 / expTower 2 + (2 : ℝ) / (expTower 2 * expTower 1) ≤ 0.116 := by
          have he1 : (2.718 : ℝ) ≤ expTower 1 := by simpa [expTower_succ, expTower_zero] using (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ exp 1)
          have he2 : (15.15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using exp_exp_one_ge_1515
          have h1 : 1 / expTower 2 ≤ 1 / 15.15 := one_div_le_one_div_of_le (by norm_num) he2
          have h2 : (2 : ℝ) / (expTower 2 * expTower 1) ≤ 2 / (15.15 * 2.718) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul he2 he1 (by norm_num) (by linarith))
          linarith
        refine ⟨1.37 + (1 / expTower 2 + (2 : ℝ) / (expTower 2 * expTower 1)),
          by linarith [div_pos zero_lt_one (expTower_pos 2), div_pos (by norm_num : (0:ℝ) < 2) (mul_pos (expTower_pos 2) (expTower_pos 1))],
          by linarith, fun z hz => ?_⟩
        have h3 : ∀ w : ℝ, expTower 3 ≤ w →
            (∏ j ∈ Finset.Icc 1 3, log^[j] w) - 1.37 * (∏ j ∈ Finset.Icc 1 2, log^[j] w) ≤ TSeq 3 w := fun w hw => by
          rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
              show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
          simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2,3}:Finset ℕ)),
                     Finset.prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),
                     Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
                     Finset.prod_singleton, Function.iterate_one]
          simpa [show log^[2] w = log (log w) from rfl, show log^[3] w = log (log (log w)) from rfl, mul_assoc] using lemma_9C_three hw
        have h8 := lemma_8C (k := 4) (by omega) (a := 1.37) (by norm_num) h3 hz
        simpa [add_assoc] using h8
      · obtain ⟨a, ha1, ha2, hpa⟩ := ih (by omega)
        set δ := 1 / expTower (m - 1) + ((m - 1 : ℕ) : ℝ) / (expTower (m - 1) * expTower (m - 2))
        have hδ_le : δ ≤ (1 / (2 ^ (m - 3) : ℝ)) * 0.005 - (1 / (2 ^ (m + 1 - 3) : ℝ)) * 0.005 := by
          -- m ≥ 4 => e_{m-1} ≥ 3e6 * 2^(m-4), e_{m-2} ≥ 15.15, (m-1)/e_{m-2} ≤ 1 + (m-4) ≤ 2^(m-4)
          have hm4 : 4 ≤ m := by omega
          have he_grow : ∀ d : ℕ, (3 * 10 ^ 6 : ℝ) * 2 ^ d ≤ expTower (3 + d) := fun d => by
            induction d with
            | zero => simpa using expTower_three_ge
            | succ d ihd =>
              calc (3 * 10 ^ 6 : ℝ) * 2 ^ (d + 1) = 2 * ((3 * 10 ^ 6 : ℝ) * 2 ^ d) := by ring
                _ ≤ 2 * expTower (3 + d) := by linarith
                _ ≤ expTower (3 + d + 1) := expTower_ge_double (3 + d)
          have he_m1 : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) ≤ expTower (m - 1) := by
            simpa [show 3 + (m - 4) = m - 1 by omega] using he_grow (m - 4)
          have he_m2 : (15 : ℝ) ≤ expTower (m - 2) := by
            have he2 : (15 : ℝ) ≤ expTower 2 := by simpa [expTower_succ, expTower_zero] using (by linarith [exp_exp_one_ge_1515] : (15 : ℝ) ≤ exp (exp 1))
            exact he2.trans (expTower_mono (by omega))
          have hlin : ((m - 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (m - 4) := by
            have hnat : ∀ d : ℕ, d + 3 ≤ 4 * 2 ^ d := fun d => by
              induction d with
              | zero => decide
              | succ d ihd => rw [pow_succ]; omega
            have h1 : m - 1 ≤ 4 * 2 ^ (m - 4) := by simpa [show m - 4 + 3 = m - 1 by omega] using hnat (m - 4)
            exact_mod_cast h1
          have hδ_bd : δ ≤ 1 / (10 ^ 5 * (2 : ℝ) ^ (m - 4)) := by
            dsimp [δ]
            have h1 : 1 / expTower (m - 1) ≤ 1 / ((3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4)) :=
              one_div_le_one_div_of_le (by positivity) he_m1
            have h1_alt : ((m - 1 : ℕ) : ℝ) / (expTower (m - 1) * expTower (m - 2)) ≤ 4 / ((3 * 10 ^ 6 : ℝ) * 15 * 2 ^ (m - 4)) := by
              have hd_grow : ∀ d : ℕ, (3 * 10 ^ 6 : ℝ) * 2 ^ (2 * d) ≤ expTower (3 + d) := fun d => by
                induction d with
                | zero => simpa using expTower_three_ge
                | succ d ihd =>
                  have hge : 4 * expTower (3 + d) ≤ expTower (3 + d + 1) := by
                    rw [expTower_succ]
                    have ht : (3 * 10 ^ 6 : ℝ) ≤ expTower (3 + d) := by
                      exact expTower_three_ge.trans (expTower_mono (by omega))
                    have hstep := Real.add_one_le_exp (expTower (3 + d) - 2)
                    have he2 : (7 : ℝ) ≤ exp 2 := by
                      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 2
                      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
                    have hex : exp (expTower (3 + d)) = exp 2 * exp (expTower (3 + d) - 2) := by rw [← Real.exp_add]; congr 1; ring
                    nlinarith
                  calc (3 * 10 ^ 6 : ℝ) * 2 ^ (2 * (d + 1)) = 4 * ((3 * 10 ^ 6 : ℝ) * 2 ^ (2 * d)) := by ring
                    _ ≤ 4 * expTower (3 + d) := by linarith
                    _ ≤ expTower (3 + d + 1) := hge
              have he_m1_sq : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) * 2 ^ (m - 4) ≤ expTower (m - 1) := by
                have h := hd_grow (m - 4)
                rw [show 3 + (m - 4) = m - 1 by omega, show 2 * (m - 4) = (m - 4) + (m - 4) by omega, pow_add] at h
                linarith
              rw [div_le_div_iff₀ (mul_pos (expTower_pos _) (expTower_pos _)) (by positivity)]
              have hprod_lb : (3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4) * 2 ^ (m - 4) * 15 ≤ expTower (m - 1) * expTower (m - 2) :=
                mul_le_mul he_m1_sq he_m2 (by norm_num) (expTower_pos _).le
              have hp := pow_pos (by norm_num : (0 : ℝ) < 2) (m - 4)
              nlinarith
            have h3 : (4 : ℝ) / ((3 * 10 ^ 6 : ℝ) * 15 * 2 ^ (m - 4)) ≤ 1 / (10 ^ 6 * 2 ^ (m - 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m - 4)]
            have hsum_bd : 1 / ((3 * 10 ^ 6 : ℝ) * 2 ^ (m - 4)) + 1 / (10 ^ 6 * 2 ^ (m - 4)) ≤ 1 / (10 ^ 5 * 2 ^ (m - 4)) := by
              have hpos : (0 : ℝ) < 2 ^ (m - 4) := pow_pos (by norm_num) _
              field_simp; linarith
            linarith
          have hpow : (1 / (2 ^ (m - 3) : ℝ)) * 0.005 - (1 / (2 ^ (m + 1 - 3) : ℝ)) * 0.005 = 0.0025 / (2 ^ (m - 3) : ℝ) := by
            rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; field_simp; ring
          rw [hpow]
          have hcmp : 1 / (10 ^ 5 * (2 : ℝ) ^ (m - 4)) ≤ 0.0025 / (2 ^ (m - 3) : ℝ) := by
            rw [show m - 3 = (m - 4) + 1 by omega, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
            have hp : (0 : ℝ) < (2 : ℝ) ^ (m - 4) := pow_pos (by norm_num) _
            have hrw : (2 : ℝ) ^ (m - 4 + 1) = (2 : ℝ) ^ (m - 4) * 2 := pow_succ (2 : ℝ) (m - 4)
            rw [hrw]; linarith
          exact hδ_bd.trans hcmp
        refine ⟨a + δ, by linarith [show 0 ≤ δ by dsimp [δ]; positivity [expTower_pos (m - 1), expTower_pos (m - 2)]], by linarith, fun z hz => ?_⟩
        have h8 := lemma_8C (k := m + 1) (by omega) ha1 hpa hz
        dsimp only [δ] at *; simpa [add_assoc] using h8
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨1, le_rfl, by norm_num, fun z hz => ?_⟩
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        show Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide]
    simp only [Finset.prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),
               Finset.prod_singleton, Function.iterate_one]
    simpa [show log^[2] z = log (log z) from rfl] using lemma_9C_two hz
  · obtain ⟨a, ha1, ha2, hpa⟩ := hmain k (by omega)
    exact ⟨a, ha1, by linarith [show 0 ≤ (1 / (2 ^ (k - 3) : ℝ)) * 0.005 by positivity], hpa⟩

/-- **BGMS25 Theorem (Lower Bound)** matching `Erdos320.erdos_320.variants.lower` verbatim. -/
theorem erdos_320_variants_lower (N k : ℕ) (hk : 4 ≤ k) (hkN : ∀ i ≤ k, (3 : ℝ) / 2 ≤ log^[i] N) :
    (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤
      log (S N : ℝ) := by
  set z : ℝ := log^[2] N
  set k' : ℕ := k - 2
  have hk' : 2 ≤ k' := by omega
  have hN_ge_32 : (3 : ℝ) / 2 ≤ (N : ℝ) := by simpa using hkN 0 (by omega)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_ge : (3 : ℝ) / 2 ≤ log (N : ℝ) := by simpa [Function.iterate_one] using hkN 1 (by omega)
  have hz_ge : (3 : ℝ) / 2 ≤ z := hkN 2 (by omega)
  have hlog_iter_k' : log^[k'] z = log^[k] N := by
    show log^[k - 2] (log^[2] (N : ℝ)) = log^[k] (N : ℝ)
    rw [← Function.iterate_add_apply, show k - 2 + 2 = k by omega]
  have hz_tower : expTower k' ≤ z :=
    expTower_le_iff_le_log_iter.mpr fun i hi => by
      have := hkN (i + 2) (by omega)
      have hiter : log^[i] z = log^[i + 2] N := by
        show log^[i] (log^[2] (N : ℝ)) = log^[i + 2] (N : ℝ)
        rw [← Function.iterate_add_apply]
      rw [hiter]; linarith
  obtain ⟨a, _, ha_le, hT⟩ := aSeq_le_15 k' hk'
  have h7 := lemma_7C hk' z
  have hprod_eq : ∏ j ∈ Finset.Icc 1 k', log^[j] z = ∏ i ∈ Finset.Icc 3 k, log^[i] N := by
    refine Finset.prod_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact ⟨i - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      show log^[j] (log^[2] (N : ℝ)) = log^[j + 2] (N : ℝ)
      rw [← Function.iterate_add_apply]
  have hprod_split : ∏ j ∈ Finset.Icc 1 k', log^[j] z = (∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k'] z := by
    rw [show Finset.Icc 1 k' = insert k' (Finset.Icc 1 (k' - 1)) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hlogk_pos : 0 < log^[k] N := by linarith [hkN k le_rfl]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z :=
    Finset.prod_nonneg fun j hj => by
      have hj' := Finset.mem_Icc.mp hj
      exact le_trans zero_le_one (log_iter_ge_one_of_expTower_le ((expTower_mono (by omega : j ≤ k')).trans hz_tower))
  have hG_lb : 2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N) ≤ G z := by
    have h1 := hT z hz_tower
    rw [hprod_split, hlog_iter_k'] at h1
    have h2 : (1 - 3 / 2 / log^[k] N) * ((∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k] N) ≤
        (∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z) * log^[k] N - a * ∏ j ∈ Finset.Icc 1 (k' - 1), log^[j] z := by
      have h3 : (1 - 3 / 2 / log^[k] N) * log^[k] N = log^[k] N - 3 / 2 := by field_simp
      nlinarith
    rw [← hprod_eq, hprod_split, hlog_iter_k']
    linarith
  have hG_eq_N : G z = log (N : ℝ) / (N : ℝ) * (UCard (N : ℝ) : ℝ) := by
    unfold G; dsimp [z]
    have h1 : exp (log (log (N : ℝ))) = log (N : ℝ) := Real.exp_log (by linarith)
    rw [h1, Real.exp_log hN_pos]
  rw [hG_eq_N] at hG_lb
  have hU_lb : (N : ℝ) / log (N : ℝ) * (2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)) ≤ (UCard (N : ℝ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hG_lb (div_nonneg hN_pos.le (by linarith : 0 ≤ log (N : ℝ)))
    have hcancel : (N : ℝ) / log (N : ℝ) * (log (N : ℝ) / (N : ℝ) * (UCard (N : ℝ) : ℝ)) = (UCard (N : ℝ) : ℝ) := by
      field_simp
    rwa [hcancel] at h
  have hlog2 := UCard_mul_log_two_le_log_S N
  have hU_eq : UCard (N : ℝ) = UCard (N : ℝ) := rfl
  have hmul := mul_le_mul_of_nonneg_right hU_lb (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  calc (N : ℝ) / log (N : ℝ) * (2 * log 2 * (1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)
      = (N : ℝ) / log (N : ℝ) * (2 * ((1 - 3 / 2 / log^[k] N) * ∏ i ∈ Finset.Icc 3 k, log^[i] N)) * log 2 := by ring
    _ ≤ (UCard (N : ℝ) : ℝ) * log 2 := hmul
    _ ≤ log (S N : ℝ) := by
        simpa [UCard_eq_UCard_floor] using hlog2

end Erdos320Proofs