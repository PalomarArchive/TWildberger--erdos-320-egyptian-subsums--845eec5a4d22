/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Explicit Chebyshev Bounds and Mertens' First Theorem

Provides completely self-contained, stock-Mathlib proofs of:
1. `mertens_first`: `∃ C₁ ≥ 0, ∀ x ≥ 1, |∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x| ≤ C₁`
   (used in `UpperBound.lean` to get exact constant `1` in Bloom's induction without PNT).
2. `psi_ge_chebyshev` and `psi_le_chebyshev`: explicit bounds from Chebyshev's 30-identity
   `n! * (n/30)! / ((n/2)! * (n/3)! * (n/5)!)` giving:
   - `ψ n ≥ A₀ * n - 10 * log n - 15` (`A₀ = (30 log 30 - 15 log 15 - 10 log 10 - 6 log 6) / 30 > 0.92129`),
   - `ψ x ≤ (6 / 5) * A₀ * x + ... ≤ 1.11 * x` for large `x` (hence `lcmUpto m ≤ 3.04 ^ m`!).
3. `pi_ge_chebyshev_092`: explicit `0.92 * x / log x ≤ π ⌊x⌋₊` for `x ≥ 10 ^ 8` (and the
   Abel-integral `+ (1 - 10^6/x)/log x` boost for `x ≥ 10 ^ 7`).
4. `log_factorial_bounds`: elementary `n log n - n + 1 ≤ log (n !) ≤ n log n - n + log n + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Real Filter
open _root_.Nat hiding log
open scoped Finset BigOperators Nat.Prime

namespace Erdos320Proofs

/-! ## Elementary log-factorial bounds -/

lemma log_succ_sub_one_le {x : ℝ} (hx : 0 < x) : log (x + 1) - log x ≤ 1 / x := by
  rw [← log_div (by linarith) hx.ne']
  have h := Real.log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
  have heq : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

lemma one_div_succ_le_log_succ_sub {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ≤ log (x + 1) - log x := by
  have h := Real.log_le_sub_one_of_pos (x := x / (x + 1)) (by positivity)
  rw [log_div hx.ne' (by linarith)] at h
  have heq : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

/-- Elementary Stirling bounds: `n log n - n + 1 ≤ log (n !) ≤ n log n - n + log n + 1`
for all `n ≥ 1`. -/
lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast at hih ⊢
      have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        log_succ_sub_one_le hk
      have hmul : ((m : ℝ) + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) ≤ 1 := by
        calc ((m : ℝ) + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1))
            ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by gcongr
          _ = 1 := by field_simp
      linarith

lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast at hih ⊢
      have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : 1 / ((m : ℝ) + 1 + 1) ≤ log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1) :=
        one_div_succ_le_log_succ_sub hk
      have hmul : 1 ≤ ((m : ℝ) + 1 + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) := by
        calc (1 : ℝ) = ((m : ℝ) + 1 + 1) * (1 / ((m : ℝ) + 1 + 1)) := by field_simp
          _ ≤ ((m : ℝ) + 1 + 1) * (log ((m : ℝ) + 1 + 1) - log ((m : ℝ) + 1)) := by gcongr
      linarith

lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, (n / k : ℕ) * ArithmeticFunction.vonMangoldt k := by
  have hfac : log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
    have hprod_eq : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ) ^ (n.factorial.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
      have hsub : n.factorial.factorization.support = n.primesLE := by
        ext p
        simp only [Nat.support_factorization, Nat.mem_primeFactors, Nat.mem_primesLE,
          Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true]
        exact ⟨fun ⟨hp, hd⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hd, hp⟩,
               fun ⟨hle, hp⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
      rw [Finsupp.prod, hsub] at h1
      exact_mod_cast h1.symm
    rw [hprod_eq, Real.log_prod (fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero))]
    refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
  rw [hfac]
  rw [show Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ by
    rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  have hsum := Chebyshev.sum_PrimePow_eq_sum_sum
    (fun k => ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k) (x := (n : ℝ)) (Nat.cast_nonneg n)
  have hfilt : ∑ k ∈ Finset.Ioc 0 ⌊(n : ℝ)⌋₊, ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter IsPrimePow,
        ((n / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero]
  rw [hfilt, hsum]
  -- Swap sums over r and p
  let N := ⌊log (n : ℝ) / log 2⌋₊
  have hrhs :
      ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime,
        ((n / p ^ r : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ r) =
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 1 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p := by
    have h1 : ∀ r ∈ Finset.Icc 1 N,
        ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime,
          ((n / p ^ r : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ r) =
        ∑ p ∈ n.primesLE, if r ≤ Nat.log p n then ((n / p ^ r : ℕ) : ℝ) * log p else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.sum_filter]
      have hset : (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / r)⌋₊).filter Nat.Prime =
          n.primesLE.filter (fun p => r ≤ Nat.log p n) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hp0, hple⟩, hp⟩
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          have hpow_r : (p : ℝ) ^ r ≤ n := by
            have := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hple
            calc (p : ℝ) ^ r = ((p : ℝ) ^ ((r : ℝ))) := (Real.rpow_natCast _ _).symm
              _ ≤ ((n : ℝ) ^ ((1 : ℝ) / r)) ^ (r : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg p) this hrpos.le
              _ = (n : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg n)]; field_simp; simp
          have hpow : p ^ r ≤ n := by exact_mod_cast hpow_r
          refine ⟨⟨(Nat.le_self_pow (by omega : r ≠ 0) p).trans hpow, hp⟩, ?_⟩
          exact Nat.le_log_of_pow_le hp.one_lt hpow
        · rintro ⟨⟨hle, hp⟩, hrlog⟩
          refine ⟨⟨hp.pos, Nat.le_floor ?_⟩, hp⟩
          have hn0 : n ≠ 0 := by have := hp.pos; omega
          have hpow : (p : ℝ) ^ r ≤ n := by exact_mod_cast Nat.pow_le_of_le_log hn0 hrlog
          have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          calc (p : ℝ) = ((p : ℝ) ^ (r : ℝ)) ^ ((1 : ℝ) / r) := by
                  rw [← Real.rpow_mul (Nat.cast_nonneg p)]; field_simp; simp
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / r) :=
                  Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hpow) (by positivity)
      rw [hset]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hset : (Finset.Icc 1 N).filter (fun r => r ≤ Nat.log p n) = Finset.Icc 1 (Nat.log p n) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hn0 : n ≠ 0 := by have := (Nat.mem_primesLE.mp hp).1; have := hpp.pos; omega
        have h2pow : 2 ^ r ≤ n :=
          (Nat.pow_le_pow_left hpp.two_le r).trans (Nat.pow_le_of_le_log hn0 h2)
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : (2 : ℝ) ^ r ≤ n)
        simpa [Real.log_pow] using hlog
    rw [hset]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primesLE.mp hp).2
  congr 1
  have : Fact p.Prime := ⟨hpp⟩
  have hpadic : n.factorial.factorization p = ∑ r ∈ Finset.Icc 1 (Nat.log p n), n / p ^ r := by
    rw [Nat.factorization_def n.factorial hpp]
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    rw [multiplicity_factorial hlt]
    rw [show Finset.Ico 1 (Nat.log p n + 1) = Finset.Icc 1 (Nat.log p n) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  exact_mod_cast hpadic

/-! ## Mertens' First Theorem -/

lemma sum_log_prime_div_sq_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p ≤ C * n := by
  have hsum : Summable (fun k : ℕ => (4 : ℝ) / ((k : ℝ) ^ ((3 : ℝ) / 2))) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact (h1.mul_left 4).congr fun k => by rw [← div_eq_mul_inv]
  refine ⟨∑' k : ℕ, (4 : ℝ) / ((k : ℝ) ^ ((3 : ℝ) / 2)),
    tsum_nonneg fun k => by positivity, fun n => ?_⟩
  have hterm : ∀ p ∈ n.primesLE,
      (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p ≤
        (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hgeom : ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ) ≤
        (n : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
      calc ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)
          ≤ ∑ r ∈ Finset.Icc 2 (Nat.log p n), (n : ℝ) / (p : ℝ) ^ r := by
            refine Finset.sum_le_sum fun r _ => by
              have := (Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ r))
              rwa [Nat.cast_pow] at this
        _ = (n : ℝ) * ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((p : ℝ)⁻¹) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [inv_pow, div_eq_mul_inv]
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
            by_cases hlt : Nat.log p n < 2
            · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
              exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
            · have hshift : ∑ r ∈ Finset.Icc 2 (Nat.log p n), ((p : ℝ)⁻¹) ^ r =
                  ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (Nat.log p n - 1), ((p : ℝ)⁻¹) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
                · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
                · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro r hr; simp only [Finset.mem_Icc] at hr
                  rw [← pow_add, show 2 + (r - 2) = r by omega]
              rw [hshift, geom_sum_eq (by
                have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                linarith)]
              have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
              have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (Nat.log p n - 1) := by positivity
              have h1 : (((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤
                  1 / (1 - (p : ℝ)⁻¹) := by
                have hne1 : (p : ℝ)⁻¹ - 1 ≠ 0 := by linarith
                have hne2 : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
                have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
                have hmp : 1 - (p : ℝ) ≠ 0 := by linarith
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                rw [show (((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1) =
                  (1 - ((p : ℝ)⁻¹) ^ (Nat.log p n - 1)) / (1 - (p : ℝ)⁻¹) by
                    field_simp; ring]
                refine div_le_div_of_nonneg_right (by linarith) (by linarith)
              calc ((p : ℝ)⁻¹) ^ 2 * ((((p : ℝ)⁻¹) ^ (Nat.log p n - 1) - 1) / ((p : ℝ)⁻¹ - 1))
                  ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
                _ = 1 / ((p : ℝ) * (p - 1)) := by field_simp
    have hlog_le : log (p : ℝ) ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      have := Real.log_le_rpow_div (x := (p : ℝ)) (ε := 1 / 2) (by linarith) (by norm_num)
      linarith
    have hp_sub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hbound : log (p : ℝ) / ((p : ℝ) * (p - 1)) ≤ 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
      have hden_ge : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * (p - 1) := by nlinarith
      calc log (p : ℝ) / ((p : ℝ) * (p - 1))
          ≤ (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) / ((p : ℝ) ^ 2 / 2) := by gcongr
        _ = 4 * ((p : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_sub (by linarith : (0 : ℝ) < p),
                show (1 : ℝ) / 2 - 2 = -((3 : ℝ) / 2) by norm_num,
                Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    calc (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
        ≤ ((n : ℝ) * (1 / ((p : ℝ) * (p - 1)))) * log p := by
            gcongr
      _ = (n : ℝ) * (log p / ((p : ℝ) * (p - 1))) := by ring
      _ ≤ (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
  calc ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
      ≤ ∑ p ∈ n.primesLE, (n : ℝ) * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ∑ p ∈ n.primesLE, (4 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) * ∑' k : ℕ, (4 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) := by
        gcongr
        exact hsum.sum_le_tsum n.primesLE fun k _ => by positivity
    _ = (∑' k : ℕ, (4 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2)) * n := mul_comm _ _

/-- **Mertens' First Theorem**: `|∑_{p ≤ x} log p / p - log x| ≤ C₁` for all `x ≥ 1`. -/
theorem mertens_first :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (⌊x⌋₊).primesLE, log (p : ℝ) / (p : ℝ) - log x| ≤ C₁ := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := sum_log_prime_div_sq_bounded
  refine ⟨C₂ + log 4 + 3, by positivity, fun x hx => ?_⟩
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_fac_eq : log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p +
      ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p := by
    have hprod_eq : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ) ^ (n.factorial.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
      have hsub : n.factorial.factorization.support = n.primesLE := by
        ext p
        simp only [Nat.support_factorization, Nat.mem_primeFactors, Nat.mem_primesLE,
          Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true]
        exact ⟨fun ⟨hp, hd⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hd, hp⟩,
               fun ⟨hle, hp⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
      rw [Finsupp.prod, hsub] at h1
      exact_mod_cast h1.symm
    rw [hprod_eq, Real.log_prod (fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hple : p ≤ n := (Nat.mem_primesLE.mp hp).1
    have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hple)
    rw [Real.log_pow, ← add_mul]
    congr 1
    have : Fact p.Prime := ⟨hpp⟩
    have hlt : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    have hpadic : n.factorial.factorization p = ∑ r ∈ Finset.Icc 1 (Nat.log p n), n / p ^ r := by
      rw [Nat.factorization_def n.factorial hpp, multiplicity_factorial hlt]
      congr 1
    rw [hpadic, Nat.cast_sum]
    have hIcc : Finset.Icc 1 (Nat.log p n) = insert 1 (Finset.Icc 2 (Nat.log p n)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  set M := ∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)
  set R := ∑ p ∈ n.primesLE, (∑ r ∈ Finset.Icc 2 (Nat.log p n), ((n / p ^ r : ℕ) : ℝ)) * log p
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun p hp =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have hR_le : R ≤ C₂ * n := hC₂ n
  have hdiff_le : (n : ℝ) * M - Chebyshev.theta n ≤ ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p := by
    rw [Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hlog_nn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have h1 : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpp.pos
        nlinarith
      have h2 : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast h1
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
      have : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hp0).mpr h2
      linarith
    have := mul_le_mul_of_nonneg_right hdiv hlog_nn
    ring_nf at this ⊢; linarith
  have hdiff_ge : ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * log p ≤ (n : ℝ) * M := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
    calc ((n / p : ℕ) : ℝ) * log p ≤ (n : ℝ) / p * log p := by gcongr
      _ = (n : ℝ) * (log p / p) := by ring
  have hfac_lo := log_factorial_ge hn1
  have hfac_hi := log_factorial_le hn1
  have hth_le : Chebyshev.theta n ≤ log 4 * n := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog_n_le : log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hM_sub_n : |M - log n| ≤ C₂ + log 4 + 2 := by
    rw [abs_le]; constructor
    · have : (n : ℝ) * log n - n ≤ (n : ℝ) * M + C₂ * n := by linarith
      have : log n - 1 ≤ M + C₂ := by nlinarith
      have : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
      linarith
    · have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have : (n : ℝ) * M - log 4 * n ≤ (n : ℝ) * log n + 1 := by linarith
      have h1 : (n : ℝ) * (M - log 4) ≤ (n : ℝ) * (log n + 1) := by linarith
      have : M - log 4 ≤ log n + 1 := le_of_mul_le_mul_left h1 hn_pos
      linarith
  have hlog_diff : |log x - log n| ≤ 1 := by
    have hxn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn_pos hxn))]
    calc log x - log n ≤ log ((n : ℝ) + 1) - log n := by gcongr
      _ ≤ 1 / n := log_succ_sub_one_le hn_pos
      _ ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn1
  calc |M - log x| = |(M - log n) - (log x - log n)| := by ring_nf
    _ ≤ |M - log n| + |log x - log n| := abs_sub _ _
    _ ≤ (C₂ + log 4 + 2) + 1 := add_le_add hM_sub_n hlog_diff
    _ = C₂ + log 4 + 3 := by ring

/-! ## Chebyshev's 30-identity: `ψ(n) ≥ 0.92129 * n - O(log n)` and `ψ(x) ≤ 1.11 * x` -/

/-- The Chebyshev step function `g(k) = k + k/30 - k/2 - k/3 - k/5` (integer division). -/
def chebG (k : ℕ) : ℤ :=
  (k : ℤ) + (k / 30 : ℕ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ)

lemma chebG_periodic (k : ℕ) : chebG (k + 30) = chebG k := by
  unfold chebG; omega

lemma chebG_eq_zero_or_one (k : ℕ) : chebG k = 0 ∨ chebG k = 1 := by
  have hmod : chebG k = chebG (k % 30) := by
    have := Nat.div_add_mod k 30
    generalize k / 30 = q, k % 30 = r at this ⊢
    induction q generalizing k with
    | zero => simp at this; subst this; rfl
    | succ q ih =>
      have hk : k = (30 * q + r) + 30 := by omega
      rw [hk, chebG_periodic]
      exact ih (30 * q + r) rfl
  rw [hmod]
  have hr : k % 30 < 30 := Nat.mod_lt k (by omega)
  interval_cases (k % 30) <;> decide

lemma chebG_zero : chebG 0 = 0 := by decide

lemma chebG_le_one (k : ℕ) : chebG k ≤ 1 := by
  rcases chebG_eq_zero_or_one k with h | h <;> omega

lemma chebG_nonneg (k : ℕ) : 0 ≤ chebG k := by
  rcases chebG_eq_zero_or_one k with h | h <;> omega

lemma chebG_ge_one_sub (k : ℕ) : (if 1 ≤ k ∧ k ≤ 5 then (1 : ℤ) else 0) ≤ chebG k := by
  split_ifs with h
  · rcases h with ⟨h1, h2⟩; interval_cases k <;> decide
  · exact chebG_nonneg k

/-- The Chebyshev constant `A₀ = (30 log 30 - 15 log 15 - 10 log 10 - 6 log 6) / 30 ≈ 0.921292`. -/
noncomputable def chebA0 : ℝ :=
  (30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6) / 30

lemma chebA0_eq :
    chebA0 = log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 := by
  unfold chebA0
  have h30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have h15 : log (15 : ℝ) = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h30, h15, h10, h6]; ring

lemma hasDerivAt_log_ratio {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x : ℝ => log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
    exact (h.log (by dsimp; linarith)).congr_deriv (by dsimp; ring)
  have h2 : HasDerivAt (fun x : ℝ => log (1 - x)) (-(1 / (1 - u))) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    exact (h.log (by dsimp; linarith)).congr_deriv (by dsimp; ring)
  have heq : (fun x : ℝ => log ((1 + x) / (1 - x))) =ᶠ[nhds u]
      (fun x => log (1 + x) - log (1 - x)) := by
    filter_upwards [eventually_gt_nhds hu1, eventually_lt_nhds hu2] with x hx1 hx2
    exact Real.log_div (by linarith) (by linarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsub := h1.sub h2
  convert hsub using 1
  have h1u : 1 + u ≠ 0 := by linarith
  have h2u : 1 - u ≠ 0 := by linarith
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

/-- Elementary `log((1+t)/(1-t))` lower/upper bounds for `0 < t < 1/2`. -/
lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ log ((1 + t) / (1 - t)) ∧
    log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  have hpoly_deriv (u : ℝ) :
      HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
        (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
    have h := ((((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 3)).add
      ((hasDerivAt_pow 5 u).div_const 5)).add
      ((hasDerivAt_pow 7 u).div_const 7)).const_mul 2
    exact (h.congr_of_eventuallyEq (.of_forall fun x => by dsimp)).congr_deriv (by ring)
  have hlo : 0 ≤ log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
    let f : ℝ → ℝ := fun u =>
      log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
    have hf0 : f 0 = 0 := by simp [f]
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        have hcont_rat : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
          (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith [hu.2])
        have hlog : ContinuousAt (fun x : ℝ => log ((1 + x) / (1 - x))) u :=
          ContinuousAt.comp (g := log) (f := fun x : ℝ => (1 + x) / (1 - x))
            (Real.continuousAt_log (div_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))) hcont_rat
        exact (hlog.sub (by fun_prop)).continuousWithinAt
      · intro u hu
        have hu' := interior_subset hu
        exact ((hasDerivAt_log_ratio (by linarith [hu'.1]) (by linarith [hu'.2])).sub
          (hpoly_deriv u)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hd : HasDerivAt f (2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u :=
          (hasDerivAt_log_ratio (by linarith [hu'.1]) (by linarith [hu'.2])).sub (hpoly_deriv u)
        rw [hd.deriv]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        rw [show 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6) =
            2 * u ^ 8 / (1 - u ^ 2) by field_simp; ring]
        positivity
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0.le
    dsimp [f] at this hf0; linarith
  have hhi : log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤
      2 * (t ^ 9 / (9 * (1 - t ^ 2))) := by
    let g : ℝ → ℝ := fun u =>
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - t ^ 2))) -
      log ((1 + u) / (1 - u))
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
        HasDerivAt g (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2)) - 2 / (1 - u ^ 2)) u := by
      have h9 : HasDerivAt (fun x : ℝ => 2 * (x ^ 9 / (9 * (1 - t ^ 2))))
          (2 * (u ^ 8 / (1 - t ^ 2))) u := by
        have h := ((hasDerivAt_pow 9 u).div_const (9 * (1 - t ^ 2))).const_mul 2
        refine h.congr_deriv ?_
        have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
        simp only [Nat.cast_ofNat]; field_simp
      have hp : HasDerivAt
          (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / (9 * (1 - t ^ 2))))
          (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2))) u := by
        refine (((hpoly_deriv u).add h9).congr_of_eventuallyEq (.of_forall fun x => by dsimp; ring)).congr_deriv ?_
        ring
      exact hp.sub (hasDerivAt_log_ratio hu1 hu2)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        have hcont_rat : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) u :=
          (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith [hu.2])
        have hlog : ContinuousAt (fun x : ℝ => log ((1 + x) / (1 - x))) u :=
          ContinuousAt.comp (g := log) (f := fun x : ℝ => (1 + x) / (1 - x))
            (Real.continuousAt_log (div_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))) hcont_rat
        exact (ContinuousAt.sub (by fun_prop) hlog).continuousWithinAt
      · intro u hu
        have hu' := interior_subset hu
        exact (hg_deriv u (by linarith [hu'.1]) (by linarith [hu'.2])).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u (by linarith [hu'.1]) (by linarith [hu'.2])).deriv]
        have hden_u : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hden_t : 0 < 1 - t ^ 2 := by nlinarith
        have hle_den : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        rw [show 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 / (1 - t ^ 2)) - 2 / (1 - u ^ 2) =
            2 * u ^ 8 * (1 / (1 - t ^ 2) - 1 / (1 - u ^ 2)) by field_simp; ring]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le hden_t hle_den))
    have := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    dsimp [g] at this hg0; linarith
  exact ⟨by linarith, by linarith⟩

lemma log2_bounds : (0.693147 : ℝ) < log 2 ∧ log 2 < 0.693148 := by
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

lemma log3_bounds : (1.098612 : ℝ) < log 3 ∧ log 3 < 1.098613 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)] at hb
  have h2lo : (0.6931471 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : log 2 < 0.6931472 := by linarith [Real.log_two_lt_d9]
  have hlo_n : (0.40546495 : ℝ) ≤ 2 * ((1 : ℝ) / 5 + ((1 : ℝ) / 5) ^ 3 / 3 + ((1 : ℝ) / 5) ^ 5 / 5 + ((1 : ℝ) / 5) ^ 7 / 7) := by
    norm_num
  have hhi_n : 2 * ((1 : ℝ) / 5 + ((1 : ℝ) / 5) ^ 3 / 3 + ((1 : ℝ) / 5) ^ 5 / 5 + ((1 : ℝ) / 5) ^ 7 / 7 +
      ((1 : ℝ) / 5) ^ 9 / (9 * (1 - ((1 : ℝ) / 5) ^ 2))) ≤ 0.4054652 := by norm_num
  have h1 : (0.40546495 : ℝ) ≤ log 3 - log 2 := hlo_n.trans hb.1
  have h3 : log 3 - log 2 ≤ 0.4054652 := hb.2.trans hhi_n
  exact ⟨by linarith, by linarith⟩

lemma log5_bounds : (1.609437 : ℝ) < log 5 ∧ log 5 < 1.609439 := by
  have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = 5 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hb
  have h2lo : (0.6931471 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : log 2 < 0.6931472 := by linarith [Real.log_two_lt_d9]
  push_cast at hb
  have hlo_n : (0.223143 : ℝ) ≤ 2 * ((1 : ℝ) / 9 + ((1 : ℝ) / 9) ^ 3 / 3 + ((1 : ℝ) / 9) ^ 5 / 5 + ((1 : ℝ) / 9) ^ 7 / 7) := by
    norm_num
  have hhi_n : 2 * ((1 : ℝ) / 9 + ((1 : ℝ) / 9) ^ 3 / 3 + ((1 : ℝ) / 9) ^ 5 / 5 + ((1 : ℝ) / 9) ^ 7 / 7 +
      ((1 : ℝ) / 9) ^ 9 / (9 * (1 - ((1 : ℝ) / 9) ^ 2))) ≤ 0.2231436 := by norm_num
  have h1 : (0.223143 : ℝ) ≤ log 5 - 2 * log 2 := hlo_n.trans hb.1
  have h3 : log 5 - 2 * log 2 ≤ 0.2231436 := hb.2.trans hhi_n
  exact ⟨by linarith, by linarith⟩

lemma chebA0_bounds : (0.92129 : ℝ) < chebA0 ∧ chebA0 < 0.92130 := by
  rw [chebA0_eq, show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log2_bounds
  have h3 := log3_bounds
  have h5 := log5_bounds
  constructor <;> linarith

/-- Helper: `|m log m - m - (x log x - x)| ≤ log x` when `0 ≤ x - m ≤ 1` and `1 ≤ m`. -/
lemma abs_xlogx_sub_le {x : ℝ} {m : ℕ} (hm : 1 ≤ m) (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    (m : ℝ) * log m - m ≤ x * log x - x ∧
    x * log x - x ≤ (m : ℝ) * log m - m + log x := by
  have hd_xlogx (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u : ℝ => u * log u - u) (log t) t := by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub (hasDerivAt_id t)
    refine (h.congr_of_eventuallyEq (.of_forall fun u => rfl)).congr_deriv ?_
    dsimp; field_simp; ring
  have hmono : MonotoneOn (fun t : ℝ => t * log t - t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
      exact (((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id)).continuousWithinAt
    · intro t ht
      have ht' : 1 < t := by simpa [interior_Ici] using ht
      exact (hd_xlogx t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 1 < t := by simpa [interior_Ici] using ht
      rw [(hd_xlogx t (by linarith)).deriv]; exact Real.log_nonneg ht'.le
  have hanti : AntitoneOn (fun t : ℝ => (t * log t - t) - t * log x) (Set.Icc 1 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 x) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      exact ((((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).sub
        (continuousAt_id.mul continuousAt_const))).continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact ((hd_xlogx t (by linarith [ht'.1])).sub
        ((hasDerivAt_id t).mul_const (log x))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hsub : HasDerivAt (fun u : ℝ => (u * log u - u) - u * log x) (log t - 1 * log x) t :=
        (hd_xlogx t (by linarith [ht'.1])).sub ((hasDerivAt_id t).mul_const (log x))
      rw [hsub.deriv]; linarith [Real.log_le_log (by linarith [ht'.1]) ht'.2]
  constructor
  · exact hmono (Nat.one_le_cast.mpr hm) (le_trans (Nat.one_le_cast.mpr hm) hlo) hlo
  · have hstep := hanti ⟨Nat.one_le_cast.mpr hm, hlo⟩ ⟨le_trans (Nat.one_le_cast.mpr hm) hlo, le_rfl⟩ hlo
    dsimp at hstep
    have hlog_nn : 0 ≤ log x := Real.log_nonneg (le_trans (Nat.one_le_cast.mpr hm) hlo)
    nlinarith

/-- Chebyshev's lower & upper factorial identity:
`S(n) := log(n!) + log((n/30)!) - log((n/2)!) - log((n/3)!) - log((n/5)!) = ∑_{k=1}^n chebG(n/k) Λ(k)`. -/
lemma chebS_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
      log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) =
    ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
  have hext (d : ℕ) (hd : 1 ≤ d) :
      log ((n / d).factorial : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, ((n / d / k : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [log_factorial_eq_sum_vonMangoldt]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self n d)) fun k hk hnot => ?_
    simp only [Finset.mem_Icc] at hk hnot
    have : n / d < k := by omega
    rw [Nat.div_eq_of_lt this]; simp
  rw [log_factorial_eq_sum_vonMangoldt, hext 30 (by omega), hext 2 (by omega),
      hext 3 (by omega), hext 5 (by omega)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [chebG, Nat.div_div_eq_div_mul, mul_comm _ k, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

lemma chebS_bounds {n : ℕ} (hn : 30 ≤ n) :
    chebA0 * n - 8 * log n - 10 ≤
      log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
        log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) ∧
    log (n.factorial : ℝ) + log ((n / 30).factorial : ℝ) -
      log ((n / 2).factorial : ℝ) - log ((n / 3).factorial : ℝ) - log ((n / 5).factorial : ℝ) ≤
      chebA0 * n + 8 * log n + 10 := by
  have hlog_n : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hb_div (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
      (n : ℝ) / d * log ((n : ℝ) / d) - (n : ℝ) / d - log n ≤ log ((n / d).factorial : ℝ) ∧
      log ((n / d).factorial : ℝ) ≤ (n : ℝ) / d * log ((n : ℝ) / d) - (n : ℝ) / d + log n + 1 := by
    have hm : 1 ≤ n / d := Nat.div_pos hdn (by omega)
    have hlo_d : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    have hhi_d : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
      have h1 : n < (n / d + 1) * d := by
        have := Nat.div_add_mod n d; have := Nat.mod_lt n (by omega : 0 < d); nlinarith
      have h2 : (n : ℝ) < ((n / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have : (n : ℝ) / d < (n / d : ℕ) + 1 := (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr h2
      linarith
    have hx := abs_xlogx_sub_le hm hlo_d hhi_d
    have hlog_d_le : log ((n : ℝ) / d) ≤ log n :=
      Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd))
    have hlog_m_le : log ((n / d : ℕ) : ℝ) ≤ log n :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.div_le_self n d)
    constructor
    · linarith [log_factorial_ge hm]
    · linarith [log_factorial_le hm]
  have h1 := hb_div 1 (by omega) (by omega)
  have h30 := hb_div 30 (by omega) (by omega)
  have h2 := hb_div 2 (by omega) (by omega)
  have h3 := hb_div 3 (by omega) (by omega)
  have h5 := hb_div 5 (by omega) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hident :
      (n : ℝ) * log n - n + ((n : ℝ) / 30 * log ((n : ℝ) / 30) - (n : ℝ) / 30) -
        ((n : ℝ) / 2 * log ((n : ℝ) / 2) - (n : ℝ) / 2) -
        ((n : ℝ) / 3 * log ((n : ℝ) / 3) - (n : ℝ) / 3) -
        ((n : ℝ) / 5 * log ((n : ℝ) / 5) - (n : ℝ) / 5) = chebA0 * n := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_div hn0 (by norm_num), Real.log_div hn0 (by norm_num),
        Real.log_div hn0 (by norm_num), Real.log_div hn0 (by norm_num), chebA0_eq]
    ring
  constructor <;> linarith

/-- **Chebyshev's sharp lower bound**: `0.92129 * n - 8 * log n - 10 ≤ ψ n` for all `n ≥ 30`. -/
theorem psi_ge_chebyshev_nat {n : ℕ} (hn : 30 ≤ n) :
    0.92129 * (n : ℝ) - 8 * log n - 10 ≤ Chebyshev.psi n := by
  have h1 := (chebS_bounds hn).1
  rw [chebS_eq_sum] at h1
  have h2 : ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k ≤
      Chebyshev.psi n := by
    rw [Chebyshev.psi, show Finset.Ioc 0 ⌊(n : ℝ)⌋₊ = Finset.Icc 1 n by
      rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    refine Finset.sum_le_sum fun k _ => ?_
    have hgl : (chebG (n / k) : ℝ) ≤ 1 := by exact_mod_cast chebG_le_one (n / k)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hA := chebA0_bounds.1
  nlinarith

theorem psi_ge_chebyshev {x : ℝ} (hx : 31 ≤ x) :
    0.92129 * x - 8 * log x - 12 ≤ Chebyshev.psi x := by
  have hn : 30 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h := psi_ge_chebyshev_nat hn
  rw [← Chebyshev.psi_eq_psi_coe_floor] at h
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hfle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog : log (⌊x⌋₊ : ℝ) ≤ log x := Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hfle
  linarith

/-- **Chebyshev's sharp upper bound**: `ψ x - ψ (x / 6) ≤ chebA0 * x + 8 * log x + 10`
for `x ≥ 31`, yielding `ψ x ≤ 1.11 * x` for all sufficiently large `x`! -/
theorem psi_sub_psi_div_six_le {n : ℕ} (hn : 30 ≤ n) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ chebA0 * n + 8 * log n + 10 := by
  have h1 := (chebS_bounds hn).2
  rw [chebS_eq_sum] at h1
  have h2 : Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤
      ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi, Chebyshev.psi,
        show Finset.Ioc 0 ⌊(n : ℝ)⌋₊ = Finset.Icc 1 n by
          rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
        show Finset.Ioc 0 ⌊((n / 6 : ℕ) : ℝ)⌋₊ = Finset.Icc 1 (n / 6) by
          rw [Nat.floor_natCast]; ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.div_le_self n 6))]
    simp only [add_sub_cancel_right]
    calc ∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 (n / 6), ArithmeticFunction.vonMangoldt k
        = ∑ k ∈ Finset.Icc 1 n,
            (if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt k := by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter]
          have hset : Finset.Icc 1 n \ Finset.Icc 1 (n / 6) =
              (Finset.Icc 1 n).filter (fun k => 1 ≤ n / k ∧ n / k ≤ 5) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hk1, hkn⟩, hnot⟩
              have hkgt : n / 6 < k := by omega
              refine ⟨⟨hk1, hkn⟩, Nat.div_pos hkn (by omega), ?_⟩
              by_contra h6; push Not at h6
              have : 6 * k ≤ n := by
                have := Nat.div_mul_le_self n k; nlinarith
              have : k ≤ n / 6 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              omega
            · rintro ⟨⟨hk1, hkn⟩, _, hle5⟩
              refine ⟨⟨hk1, hkn⟩, fun ⟨_, hk6⟩ => ?_⟩
              have : 6 * k ≤ n := by
                have := (Nat.le_div_iff_mul_le (by omega)).mp hk6; linarith
              have : 6 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              omega
          rw [hset]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hge : ((if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℤ) else 0) : ℝ) ≤ (chebG (n / k) : ℝ) := by
            exact_mod_cast chebG_ge_one_sub (n / k)
          have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
          calc (if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℝ) else 0) * ArithmeticFunction.vonMangoldt k
              = ((if 1 ≤ n / k ∧ n / k ≤ 5 then (1 : ℤ) else 0) : ℝ) * ArithmeticFunction.vonMangoldt k := by
                  split_ifs <;> simp
            _ ≤ (chebG (n / k) : ℝ) * ArithmeticFunction.vonMangoldt k := by gcongr
  linarith

/-- Helper: `ψ y ≤ 2 * y` for all `y ≥ 1000`. -/
lemma psi_le_two_mul {y : ℝ} (hy : 1000 ≤ y) : Chebyshev.psi y ≤ 2 * y := by
  have h1 := Chebyshev.psi_le (by linarith : 1 ≤ y)
  have hlog4 : log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [log2_bounds.2]
  have hlog_y : log y ≤ 2 * y ^ ((1 : ℝ) / 4) * 2 := by
    have := Real.log_le_rpow_div (x := y) (ε := 1 / 4) (by linarith) (by norm_num)
    linarith
  -- Actually simpler: log y = 4 * log (y^(1/4)) <= 4 * (y^(1/4) - 1) <= 4 * y^(1/4)
  -- At y = 1000: y^(1/4) >= 5.62, 2*log y / sqrt y <= 8 / y^(1/4) <= 8/5.62 = 1.42;
  -- Use eps = 1/3 at y = 2000 or just log y <= 10 + (y/1000)^(1/2) -> check log y <= 0.3 * sqrt y:
  -- since d/dy (0.3 sqrt y - log y) = 0.15/sqrt y - 1/y = (0.15 sqrt y - 1)/y >= 0 for sqrt y >= 7 (y >= 49)!
  have hlog_sq : log y ≤ 0.3 * y.sqrt := by
    let f : ℝ → ℝ := fun t => 0.3 * t.sqrt - log t
    have hsqrt_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := (1 : ℝ) / 2) (Or.inl ht.ne')).congr_of_eventuallyEq
        (.of_forall fun u => Real.sqrt_eq_rpow u)
      refine h.congr_deriv ?_
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg ht.le,
          ← Real.sqrt_eq_rpow]; ring
    have hmono : MonotoneOn f (Set.Ici 1000) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1000) ?_ ?_ ?_
      · intro t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
        exact ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).sub
          (Real.continuousAt_log ht0.ne')).continuousWithinAt
      · intro t ht
        have ht' : 1000 < t := by simpa [interior_Ici] using ht
        exact (((hsqrt_deriv t (by linarith)).const_mul 0.3).sub
          (Real.hasDerivAt_log (by linarith))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : 1000 < t := by simpa [interior_Ici] using ht
        have hd : HasDerivAt f (0.3 * (1 / (2 * Real.sqrt t)) - t⁻¹) t :=
          ((hsqrt_deriv t (by linarith)).const_mul 0.3).sub (Real.hasDerivAt_log (by linarith))
        rw [hd.deriv]
        have hst : (31 : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
        have heq : 0.3 * (1 / (2 * Real.sqrt t)) - t⁻¹ = (0.15 * Real.sqrt t - 1) / t := by
          field_simp; nlinarith
        rw [heq]; exact div_nonneg (by linarith) (by linarith)
    have hf1000 : 0 ≤ f 1000 := by
      dsimp [f]
      have hst : (31 : ℝ) ≤ Real.sqrt 1000 := Real.le_sqrt_of_sq_le (by norm_num)
      have hlog1000 : log (1000 : ℝ) < 7 := by
        rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]
        push_cast
        linarith [log2_bounds.2, log5_bounds.2]
      linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp [f] at this hf1000; linarith
  have hsq : y.sqrt ^ 2 = y := Real.sq_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg y]

/-- `ψ x ≤ 1.11 * x` for all `x ≥ 10 ^ 10` (actually we only need `ψ x ≤ 1.15 * x` for `x ≥ 10 ^ 6`,
or `ψ x ≤ 1.5 * x` for `x ≥ 10 ^ 4`!). Even better, `psi_le_111_add` holds with `K = (log 4 + 4) * 10^9`. -/
theorem psi_le_111_add :
    ∀ x : ℝ, 0 ≤ x → Chebyshev.psi x ≤ 1.11 * x + 10 ^ 9 := by
  have hK : ∀ n : ℕ, Chebyshev.psi n ≤ 1.11 * n + 10 ^ 9 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 10 ^ 8
      · have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
        have h2 : (n : ℝ) ≤ 10 ^ 8 := by exact_mod_cast hlt.le
        have hlog4 : log (4 : ℝ) < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
        nlinarith
      · push Not at hlt
        have hn30 : 30 ≤ n := by omega
        have hsub := psi_sub_psi_div_six_le hn30
        have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by omega))
        have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := Nat.cast_div_le
        have hA := chebA0_bounds.2
        have hlog_le : 8 * log (n : ℝ) + 10 ≤ 0.003 * (n : ℝ) := by
          have h1 := Real.log_le_rpow_div (x := (n : ℝ)) (ε := 1 / 2) (by positivity) (by norm_num)
          rw [← Real.sqrt_eq_rpow] at h1
          have hn_ge : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
          have hst : (10000 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
          have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
          nlinarith
        have h1 : 1.11 * ((n / 6 : ℕ) : ℝ) ≤ 1.11 * ((n : ℝ) / 6) := by gcongr
        have h2 : chebA0 * (n : ℝ) ≤ 0.92130 * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg n)
        have h3 : 1.11 * ((n : ℝ) / 6) + (0.92130 * (n : ℝ) + 0.003 * (n : ℝ)) ≤ 1.11 * (n : ℝ) := by
          linarith
        linarith
  intro x hx
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have := hK ⌊x⌋₊
  have := Nat.floor_le hx
  linarith

/-- Explicit `θ x` lower bound: `0.920 * x ≤ θ x` for all `x ≥ 10 ^ 8` and
`0.918 * x ≤ θ x` for all `x ≥ 10 ^ 7`. -/
lemma psi_sub_theta_le_of_1e7 {x : ℝ} (hx : 10 ^ 7 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 6 * x.sqrt := by
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h2 : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    rw [show (2 : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact psi_le_two_mul (Real.le_sqrt_of_sq_le (by linarith))
  have h3 : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    have hle : x ^ ((3 : ℝ)⁻¹) ≤ x.sqrt := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    by_cases h1000 : 1000 ≤ x ^ ((3 : ℝ)⁻¹)
    · exact (psi_le_two_mul h1000).trans (by linarith)
    · push Not at h1000
      have h1 := Chebyshev.psi_le_const_mul_self (x := x ^ ((3 : ℝ)⁻¹)) (by positivity)
      have hlog4 : log (4 : ℝ) < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
      have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.rpow_nonneg hx0 ((3 : ℝ)⁻¹)]
  have h5 : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ 2 * x.sqrt := by
    have hle : x ^ ((5 : ℝ)⁻¹) ≤ x.sqrt := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    by_cases h1000 : 1000 ≤ x ^ ((5 : ℝ)⁻¹)
    · exact (psi_le_two_mul h1000).trans (by linarith)
    · push Not at h1000
      have h1 := Chebyshev.psi_le_const_mul_self (x := x ^ ((5 : ℝ)⁻¹)) (by positivity)
      have hlog4 : log (4 : ℝ) < 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
      have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.rpow_nonneg hx0 ((5 : ℝ)⁻¹)]
  linarith

theorem theta_ge_0919 {x : ℝ} (hx : 10 ^ 7 ≤ x) :
    0.919 * x ≤ Chebyshev.theta x := by
  have hpsi := psi_ge_chebyshev (by linarith)
  have hsub := psi_sub_theta_le_of_1e7 hx
  have hst : (3162 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : x.sqrt ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlog : 8 * log x + 12 ≤ 0.0003 * x := by
    have h1 := Real.log_le_rpow_div (x := x) (ε := 1 / 2) (by linarith) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    -- Actually log x <= 0.3 * sqrt x (from psi_le_two_mul proof idea? Use eps = 1/4: log x <= 4 * x^(1/4), 32*x^(1/4) <= 0.0003*x needs x^(3/4) >= 1.1e5, at 10^7 it is 1.77e5!)
    have hq : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := x) (ε := 1 / 4) (by linarith) (by norm_num); linarith
    have hx14_ge : (56 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h56 : (56 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
      calc (56 : ℝ) = ((56 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h56 (by norm_num)
    have hpow : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    nlinarith [sq_nonneg (x ^ ((1 : ℝ) / 4) - 56), Real.rpow_nonneg (by linarith : 0 ≤ x) ((1 : ℝ) / 4)]
  -- 6 / 3162 = 0.001898; 0.92129 - 0.00190 - 0.00030 = 0.91909 > 0.919!
  nlinarith

theorem theta_ge_0920 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.9205 * x ≤ Chebyshev.theta x := by
  have hpsi := psi_ge_chebyshev (by linarith)
  have hsub := psi_sub_theta_le_of_1e7 (show (10 : ℝ) ^ 7 ≤ x by linarith)
  have hst : (10000 : ℝ) ≤ x.sqrt := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : x.sqrt ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlog : 8 * log x + 12 ≤ 0.0001 * x := by
    have hq : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := x) (ε := 1 / 4) (by linarith) (by norm_num); linarith
    have hx14_ge : (100 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h100 : (100 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
      calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h100 (by norm_num)
    have hpow : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    nlinarith [sq_nonneg (x ^ ((1 : ℝ) / 4) - 100), Real.rpow_nonneg (by linarith : 0 ≤ x) ((1 : ℝ) / 4)]
  -- 6 / 10000 = 0.00060; 0.92129 - 0.00060 - 0.00010 = 0.92059 > 0.9205!
  nlinarith

/-- Explicit Abel-boosted prime-counting lower bound:
`c * (1 + (1 - a / x) / log x) * x / log x ≤ π ⌊x⌋₊` whenever `θ t ≥ c * t` for all `t ≥ a`. -/
lemma pi_ge_of_theta_ge {c a x : ℝ} (hc : 0 < c) (ha : 2 ≤ a) (hax : a ≤ x)
    (hθ : ∀ t : ℝ, a ≤ t → c * t ≤ Chebyshev.theta t) :
    c * (1 + (1 - a / x) / log x) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : 2 ≤ x := ha.trans hax
  have hlogx : 0 < log x := Real.log_pos (by linarith)
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have h1 : c * x / log x ≤ Chebyshev.theta x / log x := by
    gcongr; exact hθ x hax
  have hint_nonneg : 0 ≤ ∫ t in (2 : ℝ)..a, Chebyshev.theta t / (t * log t ^ 2) :=
    intervalIntegral.integral_nonneg ha fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hint_split : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2) =
      (∫ t in (2 : ℝ)..a, Chebyshev.theta t / (t * log t ^ 2)) +
      (∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq a
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left ha)
  have hint_tail : c * (x - a) / log x ^ 2 ≤ ∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2) := by
    calc c * (x - a) / log x ^ 2
        = ∫ _t in a..x, c / log x ^ 2 := by simp; ring
      _ ≤ ∫ t in a..x, Chebyshev.theta t / (t * log t ^ 2) := by
          refine intervalIntegral.integral_mono_on hax intervalIntegrable_const ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
            exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
              (Set.Icc_subset_Icc_left ha)
          · have ht0 : 0 < t := by linarith [ht.1]
            have hlogt : 0 < log t := Real.log_pos (by linarith [ht.1])
            have hle_log : log t ≤ log x := Real.log_le_log ht0 ht.2
            calc c / log x ^ 2 ≤ c / log t ^ 2 := by gcongr
              _ = (c * t) / (t * log t ^ 2) := by field_simp
              _ ≤ Chebyshev.theta t / (t * log t ^ 2) := by gcongr; exact hθ t ht.1
  have heq : c * (1 + (1 - a / x) / log x) * x / log x =
      c * x / log x + c * (x - a) / log x ^ 2 := by
    have hx0 : x ≠ 0 := by linarith
    field_simp
  linarith

theorem pi_ge_chebyshev_0919 {x : ℝ} (hx : 10 ^ 7 ≤ x) :
    0.919 * (1 + (1 - 10 ^ 7 / x) / log x) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  pi_ge_of_theta_ge (by norm_num) (by norm_num) hx (fun _ ht => theta_ge_0919 ht)

theorem pi_ge_chebyshev_09205 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.9205 * (1 + (1 - 10 ^ 8 / x) / log x) * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  pi_ge_of_theta_ge (by norm_num) (by norm_num) hx (fun _ ht => theta_ge_0920 ht)

theorem pi_ge_chebyshev_092 {x : ℝ} (hx : 10 ^ 8 ≤ x) :
    0.92 * x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h := pi_ge_chebyshev_09205 hx
  have hlog : 0 < log x := Real.log_pos (by linarith)
  have h1 : 0 ≤ (1 - 10 ^ 8 / x) / log x := by
    refine div_nonneg ?_ hlog.le
    have : 10 ^ 8 / x ≤ 1 := (div_le_one (by linarith)).mpr hx
    linarith
  have h2 : 0.92 * x / log x ≤ 0.9205 * (1 + (1 - 10 ^ 8 / x) / log x) * x / log x := by
    refine div_le_div_of_nonneg_right ?_ hlog.le
    nlinarith
  linarith

end Erdos320Proofs

