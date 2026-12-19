/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos320Proofs.Basic
public import Erdos320Proofs.ChebyshevExplicit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Tight Upper Bound for Erdős Problem #320

Implements Thomas Bloom's simplification of Bleicher–Erdős (1976) [BlEr76b] (as outlined on
`erdosproblems.com/320`), using Mertens' First Theorem (`mertens_first`) to obtain exact leading
constant `1` in the recursive inequality

`s*(x) ≤ A + (log^[3] x + B) * s*(log x)`

for `x ≥ X₀`, where `s*(x) = sup_{3 ≤ n ≤ ⌊x⌋} (log n / n) * log (S n)`.
Iterating `rdepth x` times and bounding `∑_{j=3}^{rdepth x} 1 / log^[j] x ≤ 2` yields

`log (S N) ≤ C * erdos_320.answer N`

for all sufficiently large `N`, with zero dependence on the Prime Number Theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Real Filter
open _root_.Nat hiding log
open scoped Finset BigOperators

namespace Erdos320Proofs

/-! ## Smooth-part factorization bound for `S N` -/

lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hsub : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hih := ih hm
      have hstep := one_div_succ_le_log_succ_sub (x := (m + 1 : ℝ)) (by positivity)
      have h1 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [h1] at hstep
      have hih' : ∑ n ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / n ≤ 1 + log ((m : ℝ) + 1) := by
        simpa using hih
      push_cast; rw [h1]; linarith

/-- Smooth-vs-large-prime splitting bound: if `1 ≤ y ≤ N` and `N < y ^ 2` (so no integer `≤ N`
has two distinct prime factors `> y`), then
`S N ≤ (1 + ⌊L * (1 + log N)⌋₊) * ∏ p ∈ primesLE N \ primesLE ⌊y⌋₊, S (N / p)`,
where `L = ∏ p ∈ primesLE ⌊y⌋₊, p ^ (Nat.log p N)`. -/
lemma S_le_smooth_mul_large_primes {N : ℕ} {y : ℝ} (hy1 : 1 ≤ y) (hN : (N : ℝ) < y ^ 2) :
    let L : ℕ := ∏ p ∈ (⌊y⌋₊).primesLE, p ^ Nat.log p N
    let P_large : Finset ℕ := N.primesLE \ (⌊y⌋₊).primesLE
    S N ≤ (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) * ∏ p ∈ P_large, S (N / p) := by
  intro L P_large
  classical
  by_cases hN0 : N = 0
  · subst hN0
    have hS0 : S 0 = 1 := by simp [S]
    rw [hS0]
    have hprod1 : ∏ p ∈ P_large, S (0 / p) = 1 :=
      Finset.prod_eq_one fun p _ => by simp [S]
    rw [hprod1, mul_one]; omega
  have hN1 : 1 ≤ N := by omega
  have hL_pos : 0 < L :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  -- Every n ∈ Icc 1 N is either ⌊y⌋₊-smooth (divides L) or divisible by a unique p ∈ P_large
  let I_smooth : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P_large, ¬ p ∣ n)
  let I_p (p : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n => p ∣ n)
  have hno_two : ∀ n ∈ Finset.Icc 1 N, ∀ p ∈ P_large, ∀ q ∈ P_large, p ∣ n → q ∣ n → p = q := by
    intro n hn p hp q hq hpn hqn
    by_contra hne
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
    have hpgt : y < p := by
      by_contra hle; push Not at hle
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpp⟩)
    have hqgt : y < q := by
      by_contra hle; push Not at hle
      exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hqp⟩)
    have hcop : p.Coprime q := (Nat.coprime_primes hpp hqp).mpr hne
    have hmul_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    have hle_n : p * q ≤ N := (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hmul_dvd).trans (Finset.mem_Icc.mp hn).2
    have hle_r : (p : ℝ) * q ≤ N := by exact_mod_cast hle_n
    nlinarith
  have hdvd_L : ∀ n ∈ I_smooth, n ∣ L := by
    intro n hn
    obtain ⟨hnI, hnsm⟩ := Finset.mem_filter.mp hn
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hnN := (Finset.mem_Icc.mp hnI).2
    have hn0 : n ≠ 0 := by omega
    have hL0 : L ≠ 0 := hL_pos.ne'
    rw [← Nat.factorization_le_iff_dvd hn0 hL0]
    intro p
    by_cases hp : p.Prime
    · have hL_fac : L.factorization p = if p ∈ (⌊y⌋₊).primesLE then Nat.log p N else 0 := by
        dsimp [L]
        have hfac_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
            (∏ q ∈ s, q ^ Nat.log q N).factorization p =
              if p ∈ s then Nat.log p N else 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp
          | cons a s ha ih =>
            intro hprimes
            have hap : a.Prime := hprimes a (Finset.mem_cons_self _ _)
            have hrest : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_cons_of_mem hq)
            rw [Finset.prod_cons, Nat.factorization_mul (pow_ne_zero _ hap.ne_zero)
                  (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hrest q hq).ne_zero),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                hap.factorization, Finsupp.single_apply, ih hrest]
            by_cases hpa : a = p
            · subst hpa; simp [ha]
            · simp [hpa, Ne.symm hpa]
        exact hfac_prod (⌊y⌋₊).primesLE fun q hq => (Nat.mem_primesLE.mp hq).2
      rw [hL_fac]
      by_cases hd : p ∣ n
      · have hple_N : p ≤ N := (Nat.le_of_dvd hn1 hd).trans hnN
        have hpmem : p ∈ (⌊y⌋₊).primesLE := by
          by_contra hnot
          exact hnsm p (Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hple_N, hp⟩, hnot⟩) hd
        simp [hpmem]
        exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p)).trans hnN)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le _
  -- Bound the smooth image cardinality
  let E_sm : Finset ℚ := I_smooth.powerset.image fun (A : Finset ℕ) => ∑ n ∈ A, (1 : ℚ) / n
  have hEsm_card : #E_sm ≤ 1 + ⌊(L : ℝ) * (1 + log N)⌋₊ := by
    let f : ℚ → ℕ := fun q => (q * (L : ℚ)).num.toNat
    have hinj : Set.InjOn f E_sm := by
      intro q₁ hq₁ q₂ hq₂ hf
      have hden_one : ∀ q ∈ E_sm, ∃ k : ℕ, q * (L : ℚ) = k := by
        intro q hq
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
        refine ⟨∑ n ∈ A, L / n, ?_⟩
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hA hn)).1).1; omega)
        rw [Nat.cast_div hnd hn0]; ring
      obtain ⟨k₁, hk₁⟩ := hden_one q₁ hq₁
      obtain ⟨k₂, hk₂⟩ := hden_one q₂ hq₂
      have hf1 : f q₁ = k₁ := by simp [f, hk₁]
      have hf2 : f q₂ = k₂ := by simp [f, hk₂]
      rw [hf1, hf2] at hf
      have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
      have : q₁ * L = q₂ * L := by rw [hk₁, hk₂, hf]
      exact mul_right_cancel₀ hL0 this
    have hmap : E_sm.image f ⊆ Finset.range (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) := by
      intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
      have hsubA : A ⊆ Finset.Icc 1 N := (Finset.mem_powerset.mp hA).trans (Finset.filter_subset _ _)
      let k : ℕ := ∑ n ∈ A, L / n
      have hk_eq : (∑ n ∈ A, (1 : ℚ) / n) * (L : ℚ) = (k : ℚ) := by
        simp only [k, Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Icc.mp (hsubA hn)).1; omega)
        rw [Nat.cast_div hnd hn0]; ring
      have hfk : f (∑ n ∈ A, (1 : ℚ) / n) = k := by
        dsimp only [f]; rw [hk_eq, Rat.num_natCast, Int.toNat_natCast]
      rw [hfk, Finset.mem_range]
      have hk_le : (k : ℝ) ≤ (L : ℝ) * (1 + log N) := by
        calc (k : ℝ) = (L : ℝ) * ∑ n ∈ A, (1 : ℝ) / n := by
              simp only [k, Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              have hnd := hdvd_L n (Finset.mem_powerset.mp hA hn)
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
                have := (Finset.mem_Icc.mp (hsubA hn)).1; omega)
              rw [Nat.cast_div hnd hn0]; ring
          _ ≤ (L : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsubA fun _ _ _ => by positivity
          _ ≤ (L : ℝ) * (1 + log N) := by gcongr; exact harmonic_le_one_add_log hN1
      have : k ≤ ⌊(L : ℝ) * (1 + log N)⌋₊ := Nat.le_floor hk_le
      omega
    calc #E_sm = #(E_sm.image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range (1 + ⌊(L : ℝ) * (1 + log N)⌋₊)) := Finset.card_le_card hmap
      _ = 1 + ⌊(L : ℝ) * (1 + log N)⌋₊ := Finset.card_range _
  -- Map E_sm × Π_{p ∈ P_large} E (N / p) onto E N
  let T : Finset (ℚ × ((p : P_large) → ℚ)) := E_sm ×ˢ Fintype.piFinset (fun p : P_large => E (N / p.1))
  let Φ : (ℚ × ((p : P_large) → ℚ)) → ℚ := fun ⟨q₀, g⟩ =>
    q₀ + ∑ p : P_large, (1 : ℚ) / (p.1 : ℚ) * g p
  have hsub_img : E N ⊆ T.image Φ := by
    intro q hq
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
    have hA' : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA
    let A₀ : Finset ℕ := A.filter (fun n => ∀ p ∈ P_large, ¬ p ∣ n)
    let B (p : ℕ) : Finset ℕ := (A.filter (fun n => p ∣ n)).image (fun n => n / p)
    have hq0 : ∑ n ∈ A₀, (1 : ℚ) / n ∈ E_sm :=
      Finset.mem_image.mpr ⟨A₀, Finset.mem_powerset.mpr fun n hn => by
        obtain ⟨hnA, hns⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hA' hnA, hns⟩, rfl⟩
    have hgp : ∀ p : P_large, ∑ k ∈ B p.1, (1 : ℚ) / k ∈ E (N / p.1) := fun p => by
      refine Finset.mem_image.mpr ⟨B p.1, Finset.mem_powerset.mpr fun k hk => ?_, rfl⟩
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnA, hpd⟩ := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp (hA' hnA)
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp p.2).1).2
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hpd) hpp.pos,
        Nat.div_le_div_right hnI.2⟩
    refine Finset.mem_image.mpr ⟨⟨∑ n ∈ A₀, (1 : ℚ) / n, fun p => ∑ k ∈ B p.1, (1 : ℚ) / k⟩,
      Finset.mem_product.mpr ⟨hq0, Fintype.mem_piFinset.mpr hgp⟩, ?_⟩
    dsimp [Φ]
    -- Show A is the disjoint union of A₀ and {n ∈ A : p ∣ n} for p ∈ P_large
    have hsum_p : ∀ p : P_large,
        (1 : ℚ) / p.1 * ∑ k ∈ B p.1, (1 : ℚ) / k =
        ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n := fun p => by
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp p.2).1).2
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨_, m, rfl⟩ := Finset.mem_filter.mp hn
        have hp0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
        rw [Nat.mul_div_cancel_left m hpp.pos, Nat.cast_mul]; field_simp
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨_, m₁, rfl⟩ := Finset.mem_filter.mp hn₁
        obtain ⟨_, m₂, rfl⟩ := Finset.mem_filter.mp hn₂
        dsimp only at heq
        rw [Nat.mul_div_cancel_left m₁ hpp.pos, Nat.mul_div_cancel_left m₂ hpp.pos] at heq
        rw [heq]
    simp_rw [hsum_p]
    have hdisj_p : Pairwise fun p q : P_large =>
        Disjoint (A.filter (fun n => p.1 ∣ n)) (A.filter (fun n => q.1 ∣ n)) := by
      intro p q hne
      rw [Finset.disjoint_left]
      intro n hnp hnq
      obtain ⟨hnA, hpd⟩ := Finset.mem_filter.mp hnp
      obtain ⟨_, hqd⟩ := Finset.mem_filter.mp hnq
      exact hne (Subtype.ext (hno_two n (hA' hnA) p.1 p.2 q.1 q.2 hpd hqd))
    have hbiU_eq : ∑ p : P_large, ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n =
        ∑ n ∈ Finset.univ.biUnion (fun p : P_large => A.filter (fun n => p.1 ∣ n)), (1 : ℚ) / n := by
      symm
      exact Finset.sum_biUnion (fun p _ q _ hne => hdisj_p hne)
    rw [show (∑ x ∈ P_large.attach, ∑ n ∈ A.filter (fun n => x.1 ∣ n), (1 : ℚ) / n) =
        ∑ p : P_large, ∑ n ∈ A.filter (fun n => p.1 ∣ n), (1 : ℚ) / n from rfl, hbiU_eq]
    have hdisj0 : Disjoint A₀ (Finset.univ.biUnion (fun p : P_large => A.filter (fun n => p.1 ∣ n))) := by
      rw [Finset.disjoint_left]
      intro n hn0 hnb
      obtain ⟨_, hns⟩ := Finset.mem_filter.mp hn0
      obtain ⟨p, _, hnp⟩ := Finset.mem_biUnion.mp hnb
      exact hns p.1 p.2 (Finset.mem_filter.mp hnp).2
    rw [← Finset.sum_union hdisj0]
    congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, A₀]
    constructor
    · rintro (⟨hnA, _⟩ | ⟨_, hnA, _⟩) <;> exact hnA
    · intro hnA
      by_cases h : ∀ p ∈ P_large, ¬ p ∣ n
      · exact Or.inl ⟨hnA, h⟩
      · push Not at h; obtain ⟨p, hp, hpd⟩ := h
        exact Or.inr ⟨⟨p, hp⟩, hnA, hpd⟩
  calc S N = #(E N) := rfl
    _ ≤ #(T.image Φ) := Finset.card_le_card hsub_img
    _ ≤ #T := Finset.card_image_le
    _ = #E_sm * ∏ p : P_large, #(E (N / p.1)) := by
        rw [Finset.card_product, Fintype.card_piFinset]
    _ = #E_sm * ∏ p ∈ P_large, S (N / p) := by
        congr 1; exact Finset.prod_coe_sort P_large (fun p => S (N / p))
    _ ≤ (1 + ⌊(L : ℝ) * (1 + log N)⌋₊) * ∏ p ∈ P_large, S (N / p) :=
        Nat.mul_le_mul_right _ hEsm_card

/-! ## Log-form recursion and Abel summation with Mertens' First Theorem -/

lemma log_S_le_smooth_plus_large_10 {N : ℕ} (hN : 10 ^ 5 ≤ N) :
    let y : ℝ := (N : ℝ) / log N
    let P_large : Finset ℕ := N.primesLE \ (⌊y⌋₊).primesLE
    log (S N) ≤ 14 * (N : ℝ) / log N + ∑ p ∈ P_large, log (S (N / p)) := by
  intro y P_large
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN100 : (10 ^ 5 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge : 4 ≤ log (N : ℝ) := by
    have : Real.exp 4 ≤ (10 ^ 5 : ℝ) := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 4 := by gcongr
        _ ≤ 10 ^ 5 := by norm_num
    exact (Real.le_log_iff_exp_le hN_pos).mpr (this.trans hN100)
  have hlogN_pos : 0 < log (N : ℝ) := by linarith
  have hlogN_lt_sqrt : log (N : ℝ) < Real.sqrt N := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
    have h14 : (4 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
    have hsq : Real.sqrt N = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    nlinarith
  have hy_gt_sqrt : Real.sqrt N < y := by
    dsimp [y]; rw [lt_div_iff₀ hlogN_pos]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    nlinarith [Real.sqrt_pos.mpr hN_pos]
  have hy1 : 1 < y := by
    have : (10 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hN_lt_y2 : (N : ℝ) < y ^ 2 := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    nlinarith [Real.sqrt_nonneg N]
  have hcard := S_le_smooth_mul_large_primes hy1.le hN_lt_y2
  dsimp only at hcard
  set L : ℕ := ∏ p ∈ (⌊y⌋₊).primesLE, p ^ Nat.log p N
  have hL_pos : 0 < L :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have hlog_card : log (S N) ≤
      log (1 + (L : ℝ) * (1 + log N)) + ∑ p ∈ P_large, log (S (N / p)) := by
    have h1 : (S N : ℝ) ≤
        ((1 + ⌊(L : ℝ) * (1 + log N)⌋₊ : ℕ) : ℝ) * ∏ p ∈ P_large, (S (N / p) : ℝ) := by
      exact_mod_cast hcard
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (S_pos N)) h1
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ =>
          Nat.cast_ne_zero.mpr (S_pos _).ne'),
        Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (S_pos _).ne')] at h2
    have h3 : ((1 + ⌊(L : ℝ) * (1 + log N)⌋₊ : ℕ) : ℝ) ≤ 1 + (L : ℝ) * (1 + log N) := by
      push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (L : ℝ) * (1 + log N))]
    have h4 := Real.log_le_log (by positivity) h3
    linarith
  have hlogL : log (L : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := by
    dsimp [L]
    rw [Nat.cast_prod, Real.log_prod (fun p hp =>
          Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero))]
    calc ∑ p ∈ (⌊y⌋₊).primesLE, log ((p ^ Nat.log p N : ℕ) : ℝ)
        ≤ ∑ p ∈ (⌊y⌋₊).primesLE, log (N : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Nat.mem_primesLE.mp hp).2
          have hpow : (p ^ Nat.log p N : ℕ) ≤ N := Nat.pow_log_le_self p (by omega)
          exact Real.log_le_log (by exact_mod_cast pow_pos hpp.pos _) (by exact_mod_cast hpow)
      _ = (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_le_log4_mul_div hy1
  have hlog_sqrty : log N / 4 ≤ log (Real.sqrt y) := by
    rw [Real.log_sqrt (by linarith)]
    have : log N / 2 ≤ log y := by
      rw [show log N / 2 = log (Real.sqrt N) by rw [Real.log_sqrt hN_pos.le]]
      exact Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hy_gt_sqrt.le
    linarith
  have hlog4 : log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
  have hlogL_bound : log (L : ℝ) ≤ 10 * (N : ℝ) / log N := by
    have hpi' : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ log 4 * y / log (Real.sqrt y) + Real.sqrt y := hpi
    calc log (L : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * log N := hlogL
      _ ≤ (log 4 * y / log (Real.sqrt y) + Real.sqrt y) * log N := by
          exact mul_le_mul_of_nonneg_right hpi' hlogN_pos.le
      _ ≤ (1.4 * y / (log N / 4) + Real.sqrt y) * log N := by
          have h1 : log 4 * y / log (Real.sqrt y) ≤ 1.4 * y / (log N / 4) :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) hlog_sqrty
          nlinarith
      _ = 5.6 * y + Real.sqrt y * log N := by field_simp; ring
      _ ≤ 5.6 * y + 4 * y := by
          have : Real.sqrt y * log N ≤ 4 * y := by
            have h1 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
            have h2 : log N ≤ 4 * Real.sqrt y := by
              have hq := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4) (by linarith) (by norm_num)
              have hsy : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt y := by
                rw [Real.sqrt_eq_rpow]
                have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) = (Real.sqrt N) ^ ((1 : ℝ) / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
                rw [h1]
                exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hy_gt_sqrt.le (by norm_num)
              linarith
            nlinarith [Real.sqrt_nonneg y]
          linarith
      _ ≤ 10 * (N : ℝ) / log N := by
          have hy_nn : 0 ≤ (N : ℝ) / log N := div_nonneg hN_pos.le hlogN_pos.le
          have : 10 * (N : ℝ) / log N = 10 * y := by dsimp [y]; ring
          linarith
  have h1_le_L : (1 : ℝ) ≤ (L : ℝ) * (1 + log N) := by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL_pos
    nlinarith
  have hlog_add : log (1 + (L : ℝ) * (1 + log N)) ≤ log 2 + log L + log (1 + log N) := by
    calc log (1 + (L : ℝ) * (1 + log N))
        ≤ log (2 * (L : ℝ) * (1 + log N)) := Real.log_le_log (by linarith) (by linarith)
      _ = log 2 + log L + log (1 + log N) := by
            rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by norm_num) (by positivity)]
  have hsmall : log 2 + log (1 + log N) ≤ 4 * (N : ℝ) / log N := by
    have h1 : log (1 + log N) ≤ log N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : log 2 ≤ 1 := by linarith [log2_bounds.2]
    have h3 : (1 + log N) * log N ≤ 4 * N := by
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      have h1_lt : 1 ≤ Real.sqrt N := by linarith
      nlinarith [Real.sqrt_nonneg N]
    have h4 : log 2 + log (1 + log N) ≤ 1 + log N := by linarith
    have h5 : (1 + log N) * log N ≤ 4 * (N : ℝ) := h3
    rw [le_div_iff₀ hlogN_pos]; nlinarith
  have hcomb : log (S N) ≤ (log 2 + log L + log (1 + log N)) + ∑ p ∈ P_large, log (S (N / p)) := by
    linarith
  have hsum_eq : 10 * (N : ℝ) / log N + 4 * (N : ℝ) / log N = 14 * (N : ℝ) / log N := by ring
  linarith

/-! ## Abel summation bound for `∑_{p ∈ (N/log N, N/3]} (log p / p) / log (N / p)` -/

/-- For any finite decreasing list of real numbers `u_1 ≤ u_2 ≤ ... ≤ u_r` in `[3, M]` and a
nondecreasing function `F` with `F(u_i) ≤ log u_i + C` and `0 ≤ F(u_0)`:
`∑ (F(u_i) - F(u_{i-1})) / log u_i ≤ log (log M) + (1 + C / log 3 - log (log 3))`. -/
lemma abel_sum_inv_log {r : ℕ} (u : Fin (r + 1) → ℝ) (F : Fin (r + 1) → ℝ) (C M : ℝ)
    (hC : 0 ≤ C) (hu3 : ∀ i, 3 ≤ u i) (huM : ∀ i, u i ≤ M) (hmono_u : Monotone u)
    (hF_nn : 0 ≤ F 0) (hF_ub : ∀ i, F i ≤ log (u i) + C) :
    ∑ i : Fin r, (F i.succ - F i.castSucc) / log (u i.succ) ≤
      log (log M) + (1 + C / log 3 - log (log 3)) := by
  have hlog3_pos : 0 < log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlogu_pos : ∀ i, 0 < log (u i) := fun i =>
    lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) (hu3 i))
  have hlogM_ge : log (3 : ℝ) ≤ log M := Real.log_le_log (by norm_num) ((hu3 0).trans (huM 0))
  have hlogM_pos : 0 < log M := lt_of_lt_of_le hlog3_pos hlogM_ge
  cases r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : 0 ≤ log (log M) - log (log 3) :=
      sub_nonneg.mpr (Real.log_le_log hlog3_pos hlogM_ge)
    have h2 : 0 ≤ C / log 3 := div_nonneg hC hlog3_pos.le
    linarith
  | succ m =>
    -- Prove by induction on r:
    -- ∑_{i < r} (F(i+1) - F(i)) / log(u(i+1))
    --   = F(r) / log(u(r)) - F(0) / log(u(1)) + ∑_{i=1}^{r-1} F(i) * (1/log(u(i)) - 1/log(u(i+1)))
    have habel : ∀ (k : ℕ) (a : Fin (k + 1) → ℝ) (g : Fin (k + 1) → ℝ),
        (∀ i : Fin k, 0 ≤ g i.castSucc - g i.succ) →
        ∑ i : Fin k, (a i.succ - a i.castSucc) * g i.succ =
          a (Fin.last k) * g (Fin.last k) - a 0 * g 0 +
          ∑ i : Fin k, a i.castSucc * (g i.castSucc - g i.succ) := by
      intro k
      induction k with
      | zero => intro a g _; simp
      | succ k ih =>
        intro a g hg
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hih := ih (fun i => a i.castSucc) (fun i => g i.castSucc) (fun i => by
          have : i.castSucc.succ = i.succ.castSucc := rfl
          rw [← this]; exact hg i.castSucc)
        have hsum_eq1 : ∑ i : Fin k, (a i.castSucc.succ - a i.castSucc.castSucc) * g i.castSucc.succ =
            ∑ i : Fin k, (a i.succ.castSucc - a i.castSucc.castSucc) * g i.succ.castSucc := rfl
        have hsum_eq2 : ∑ i : Fin k, a i.castSucc.castSucc * (g i.castSucc.castSucc - g i.castSucc.succ) =
            ∑ i : Fin k, a i.castSucc.castSucc * (g i.castSucc.castSucc - g i.succ.castSucc) := rfl
        have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        rw [hsum_eq1, hsum_eq2, hih, Fin.castSucc_zero, hlast_eq]
        ring
    let g : Fin (m + 2) → ℝ := fun i => (log (u i))⁻¹
    have hg_anti : ∀ i : Fin (m + 1), 0 ≤ g i.castSucc - g i.succ := fun i => by
      dsimp [g]
      exact sub_nonneg.mpr (inv_anti₀ (hlogu_pos _) (Real.log_le_log (by linarith [hu3 i.castSucc]) (hmono_u i.castSucc_le_succ)))
    have hstep1 := habel (m + 1) F g hg_anti
    simp_rw [div_eq_mul_inv]
    change ∑ i : Fin (m + 1), (F i.succ - F i.castSucc) * g i.succ ≤ _
    rw [hstep1]
    have h1 : F (Fin.last (m + 1)) * g (Fin.last (m + 1)) ≤ (log (u (Fin.last (m + 1))) + C) * g (Fin.last (m + 1)) :=
      mul_le_mul_of_nonneg_right (hF_ub _) (inv_nonneg.mpr (hlogu_pos _).le)
    have h2 : 0 ≤ F 0 * g 0 := mul_nonneg hF_nn (inv_nonneg.mpr (hlogu_pos _).le)
    have h3 : ∑ i : Fin (m + 1), F i.castSucc * (g i.castSucc - g i.succ) ≤
        ∑ i : Fin (m + 1), (log (u i.castSucc) + C) * (g i.castSucc - g i.succ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hF_ub _) (hg_anti i)
    have htele : ∀ (k : ℕ) (b : Fin (k + 1) → ℝ),
        ∑ i : Fin k, (b i.castSucc - b i.succ) = b 0 - b (Fin.last k) := by
      intro k
      induction k with
      | zero => intro b; simp
      | succ k ih =>
        intro b
        rw [Fin.sum_univ_castSucc]
        have hsum_eq : ∑ i : Fin k, (b i.castSucc.castSucc - b i.castSucc.succ) =
            ∑ i : Fin k, (b i.castSucc.castSucc - b i.succ.castSucc) := rfl
        rw [hsum_eq, ih (fun i => b i.castSucc), Fin.castSucc_zero, Fin.succ_last]
        ring
    have hC_part : C * g (Fin.last (m + 1)) + ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) = C * g 0 := by
      rw [← Finset.mul_sum, htele]; ring
    have hC_ub : C * g 0 ≤ C / log 3 := by
      dsimp [g]; rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog3_pos (Real.log_le_log (by norm_num) (hu3 0))) hC
    have hlog_step : ∀ i : Fin (m + 1),
        log (u i.castSucc) * (g i.castSucc - g i.succ) ≤
          log (log (u i.succ)) - log (log (u i.castSucc)) := fun i => by
      dsimp [g]
      have ha : 0 < log (u i.castSucc) := hlogu_pos _
      have hb : 0 < log (u i.succ) := hlogu_pos _
      have hle : log (u i.castSucc) ≤ log (u i.succ) :=
        Real.log_le_log (by linarith [hu3 i.castSucc]) (hmono_u i.castSucc_le_succ)
      have h := Real.log_le_sub_one_of_pos (x := log (u i.castSucc) / log (u i.succ)) (by positivity)
      rw [Real.log_div ha.ne' hb.ne'] at h
      have heq : log (u i.castSucc) * ((log (u i.castSucc))⁻¹ - (log (u i.succ))⁻¹) =
          1 - log (u i.castSucc) / log (u i.succ) := by field_simp
      linarith
    have hlog_sum : ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ) ≤
        log (log (u (Fin.last (m + 1)))) - log (log (u 0)) := by
      calc ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ)
          ≤ ∑ i : Fin (m + 1), (log (log (u i.succ)) - log (log (u i.castSucc))) :=
            Finset.sum_le_sum fun i _ => hlog_step i
        _ = -(∑ i : Fin (m + 1), (log (log (u i.castSucc)) - log (log (u i.succ)))) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = log (log (u (Fin.last (m + 1)))) - log (log (u 0)) := by
            rw [htele (m + 1) (fun i => log (log (u i)))]; ring
    have hmain_one : log (u (Fin.last (m + 1))) * g (Fin.last (m + 1)) = 1 := by
      dsimp [g]; exact mul_inv_cancel₀ (hlogu_pos _).ne'
    have hlog_end : log (log (u (Fin.last (m + 1)))) - log (log (u 0)) ≤
        log (log M) - log (log 3) := by
      have ha : log (log (u (Fin.last (m + 1)))) ≤ log (log M) :=
        Real.log_le_log (hlogu_pos _) (Real.log_le_log (by linarith [hu3 (Fin.last (m + 1))]) (huM _))
      have hb : log (log 3) ≤ log (log (u 0)) :=
        Real.log_le_log hlog3_pos (Real.log_le_log (by norm_num) (hu3 0))
      linarith
    have hsplit : ∑ i : Fin (m + 1), (log (u i.castSucc) + C) * (g i.castSucc - g i.succ) =
        ∑ i : Fin (m + 1), log (u i.castSucc) * (g i.castSucc - g i.succ) +
        ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hC_rhs : ∑ i : Fin (m + 1), C * (g i.castSucc - g i.succ) = C * g 0 - C * g (Fin.last (m + 1)) := by
      linarith [hC_part]
    rw [add_mul] at h1
    linarith [div_eq_mul_inv C (log 3)]

lemma sum_log_div_p_log_N_div_p_le :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, expTower 3 ≤ x →
      ∑ p ∈ (⌊x / 3⌋₊).primesLE \ (⌊x / log x⌋₊).primesLE,
        log (p : ℝ) / ((p : ℝ) * log (x / p)) ≤ log^[3] x + C₂ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := mertens_first
  refine ⟨1 + (2 * C₁ + 1) / log 3 - log (log 3), ?_, fun x hx => ?_⟩
  · have hlog3 : (1 : ℝ) < log 3 := by linarith [log3_bounds.1]
    have hloglog3 : log (log 3) < 1 := by
      have := Real.log_le_sub_one_of_pos (x := log 3) (by linarith)
      linarith [log3_bounds.2]
    have : 0 ≤ (2 * C₁ + 1) / log 3 := div_nonneg (by linarith) (by linarith)
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (expTower_pos 3) hx
  have hlogx_ge : expTower 2 ≤ log x := by
    have h := log_iter_mono_of_ge (k := 1) hx (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simp; exact expTower_pos 3)
    rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
    exact (by simpa [show 3 - 1 = 2 by omega] using h : expTower 2 ≤ log^[1] x)
  have hlogx_ge_3 : 3 ≤ log x := by
    have : (3 : ℝ) < expTower 2 := by
      simp only [expTower_succ, expTower_zero]
      have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (3 : ℝ) < exp 2 := by
              have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
    linarith
  have hlogx_pos : 0 < log x := by linarith
  have hlog2x_ge_e : exp 1 ≤ log (log x) := by
    have h := log_iter_mono_of_ge (k := 2) hx (fun i hi => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
    rw [log_iter_expTower_eq (by omega : 2 ≤ 3)] at h
    simpa [log_iter_succ', expTower_succ, expTower_zero] using h
  set P := (⌊x / 3⌋₊).primesLE \ (⌊x / log x⌋₊).primesLE
  -- Sort P in decreasing order: p_0 > p_1 > ... > p_{r-1}
  let L : List ℕ := P.sort (· ≥ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ P := fun p => Finset.mem_sort _
  have hL_sorted : L.Pairwise (· ≥ ·) := Finset.pairwise_sort P (· ≥ ·)
  have hL_gt : ∀ p ∈ P, x / log x < (p : ℝ) ∧ (p : ℝ) ≤ x / 3 := by
    intro p hp
    have h1 := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hle : (p : ℝ) ≤ x / 3 := (Nat.le_floor_iff (by positivity)).mp h1
    have hgt : x / log x < (p : ℝ) := by
      by_contra hc; push Not at hc
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
    exact ⟨hgt, hle⟩
  set r := L.length
  let u : Fin (r + 1) → ℝ := fun i =>
    if h : i.val = 0 then 3 else x / (L.get ⟨i.val - 1, by omega⟩ : ℝ)
  let F : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val),
      log (L.get j : ℝ) / (L.get j : ℝ)
  have hmono_u : Monotone u := by
    intro i₁ i₂ hle
    dsimp [u]
    split_ifs with h1 h2
    · exact le_rfl
    · have hmemL : L.get ⟨i₂.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i₂.val - 1, by omega⟩)
      have hp := (hL_gt _ hmemL).2
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmemL).1).2
      have hp0 : (0 : ℝ) < (L.get ⟨i₂.val - 1, by omega⟩ : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hp' : (L[i₂.val - 1] : ℝ) ≤ x / 3 := by simpa [List.get_eq_getElem] using hp
      have hp0' : (0 : ℝ) < (L[i₂.val - 1] : ℝ) := by simpa [List.get_eq_getElem] using hp0
      rw [le_div_iff₀ hp0']; linarith
    · omega
    · have hidx : i₁.val - 1 ≤ i₂.val - 1 := by omega
      have hge_p : L.get ⟨i₂.val - 1, by omega⟩ ≤ L.get ⟨i₁.val - 1, by omega⟩ := by
        rcases hidx.eq_or_lt with heq | hlt
        · have : (⟨i₁.val - 1, by omega⟩ : Fin L.length) = ⟨i₂.val - 1, by omega⟩ := Fin.ext heq
          simp [this]
        · exact List.pairwise_iff_get.mp hL_sorted ⟨i₁.val - 1, by omega⟩ ⟨i₂.val - 1, by omega⟩ hlt
      have hmem2 : L.get ⟨i₂.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i₂.val - 1, by omega⟩)
      have hp2 := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmem2).1).2
      have hge' : (L[i₂.val - 1] : ℝ) ≤ (L[i₁.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hge_p : L[i₂.val - 1] ≤ L[i₁.val - 1])
      have hp2' : (0 : ℝ) < (L[i₂.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hp2.pos : 0 < L[i₂.val - 1])
      exact div_le_div_of_nonneg_left hx_pos.le hp2' hge'
  have hu3 : ∀ i : Fin (r + 1), 3 ≤ u i := fun i => (by simp [u] : u 0 = 3) ▸ hmono_u (Fin.zero_le i)
  have huM : ∀ i : Fin (r + 1), u i ≤ log x := fun i => by
    dsimp [u]
    split_ifs with h
    · exact hlogx_ge_3
    · have hmemL : L.get ⟨i.val - 1, by omega⟩ ∈ P := (hL_mem _).mp (List.get_mem L ⟨i.val - 1, by omega⟩)
      have hgt := (hL_gt _ hmemL).1
      have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hmemL).1).2
      have hp0' : (0 : ℝ) < (L[i.val - 1] : ℝ) := by
        exact_mod_cast (by simpa [List.get_eq_getElem] using hpp.pos : 0 < L[i.val - 1])
      have hgt' : x / log x < (L[i.val - 1] : ℝ) := by simpa [List.get_eq_getElem] using hgt
      rw [div_le_iff₀ hp0']
      have := (div_lt_iff₀ hlogx_pos).mp hgt'
      linarith
  have hF_nn : 0 ≤ F 0 := by simp [F]
  have hF_ub : ∀ i : Fin (r + 1), F i ≤ log (u i) + (2 * C₁ + 1) := fun i => by
    by_cases h0 : i.val = 0
    · have : F i = 0 := by simp [F, h0]
      rw [this]
      have : 0 ≤ log (u i) := Real.log_nonneg (by linarith [hu3 i])
      linarith
    · set p_last := L.get ⟨i.val - 1, by omega⟩
      have hp_last_mem : p_last ∈ P := (hL_mem _).mp (List.get_mem _ _)
      have hp_last_p := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp_last_mem).1).2
      have hp_last_pos : (0 : ℝ) < p_last := Nat.cast_pos.mpr hp_last_p.pos
      have hsub : (Finset.univ.filter (fun j : Fin r => j.val < i.val)).image L.get ⊆
          (⌊x⌋₊).primesLE \ (⌊(p_last : ℝ) - 1⌋₊).primesLE := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        have hjlt : j.val < i.val := (Finset.mem_filter.mp hj).2
        have hjmem : L.get j ∈ P := (hL_mem _).mp (List.get_mem _ _)
        have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hjmem).1).2
        have hqle : (L.get j : ℝ) ≤ x := by
          have := (hL_gt (L.get j) hjmem).2; linarith
        have hqge : p_last ≤ L.get j := by
          have hle_idx : j.val ≤ i.val - 1 := by omega
          rcases hle_idx.eq_or_lt with heq | hlt
          · have : j = ⟨i.val - 1, by omega⟩ := Fin.ext heq; simp [p_last, this]
          · exact List.pairwise_iff_get.mp hL_sorted j ⟨i.val - 1, by omega⟩ hlt
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqle, hqp⟩, fun hmem => ?_⟩
        have := (Nat.mem_primesLE.mp hmem).1
        have hle_sub : (L.get j : ℝ) ≤ (p_last : ℝ) - 1 :=
          (Nat.le_floor_iff (by linarith [show (2 : ℝ) ≤ p_last by exact_mod_cast hp_last_p.two_le])).mp this
        have : (p_last : ℝ) ≤ L.get j := by exact_mod_cast hqge
        linarith
      have hsum_le : F i ≤ ∑ q ∈ (⌊x⌋₊).primesLE, log (q : ℝ) / q -
          ∑ q ∈ (⌊(p_last : ℝ) - 1⌋₊).primesLE, log (q : ℝ) / q := by
        have hss : (⌊(p_last : ℝ) - 1⌋₊).primesLE ⊆ (⌊x⌋₊).primesLE := by
          intro q hq; refine Nat.mem_primesLE.mpr ⟨?_, (Nat.mem_primesLE.mp hq).2⟩
          exact (Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono (by linarith [(hL_gt p_last hp_last_mem).2]))
        rw [← Finset.sum_sdiff hss, add_sub_cancel_right]
        calc F i = ∑ q ∈ (Finset.univ.filter (fun j : Fin r => j.val < i.val)).image L.get,
                    log (q : ℝ) / q := by
                symm; exact Finset.sum_image fun j₁ _ j₂ _ heq =>
                  (List.nodup_iff_injective_get.mp hL_nodup) heq
          _ ≤ ∑ q ∈ (⌊x⌋₊).primesLE \ (⌊(p_last : ℝ) - 1⌋₊).primesLE, log (q : ℝ) / q := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
                have hqp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2
                exact div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)) (Nat.cast_nonneg _)
      have hM1 := (abs_le.mp (hC₁ x (by linarith [expTower_ge_one 3]))).2
      have hpm1 : 1 ≤ (p_last : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p_last := by exact_mod_cast hp_last_p.two_le
        linarith
      have hM2 := (abs_le.mp (hC₁ ((p_last : ℝ) - 1) hpm1)).1
      have hlog_step : log (p_last : ℝ) - log ((p_last : ℝ) - 1) ≤ 1 := by
        have := log_succ_sub_one_le (x := (p_last : ℝ) - 1) (by linarith)
        rw [sub_add_cancel] at this
        exact this.trans (div_le_one_of_le₀ hpm1 (by linarith))
      have hne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hui : u i = x / p_last := by dsimp [u, p_last]; simp [h0]
      rw [hui, Real.log_div hx_pos.ne' hp_last_pos.ne']
      linarith
  have habel := abel_sum_inv_log u F (2 * C₁ + 1) (log x) (by linarith) hu3 huM hmono_u hF_nn hF_ub
  have hsum_eq : ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) * log (x / p)) =
      ∑ i : Fin r, (F i.succ - F i.castSucc) / log (u i.succ) := by
    have hdiff_F : ∀ i : Fin r, F i.succ - F i.castSucc = log (L.get i : ℝ) / (L.get i : ℝ) := by
      intro i
      dsimp [F]
      have hset : Finset.univ.filter (fun j : Fin r => j.val < i.val + 1) =
          insert i (Finset.univ.filter (fun j : Fin r => j.val < i.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin r => j.val < i.val) := by
        simp
      change ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val + 1), log (L.get j : ℝ) / (L.get j : ℝ) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), log (L.get j : ℝ) / (L.get j : ℝ) =
        log (L.get i : ℝ) / (L.get i : ℝ)
      rw [hset, Finset.sum_insert hnot]; ring
    have hu_succ : ∀ i : Fin r, u i.succ = x / (L.get i : ℝ) := fun i => by
      simp [u, Fin.val_succ]
    simp_rw [hdiff_F, hu_succ, div_div]
    let g_fn : ℕ → ℝ := fun p => log (p : ℝ) / ((p : ℝ) * log (x / (p : ℝ)))
    calc ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) * log (x / p))
        = (P.toList.map g_fn).sum := (Finset.sum_map_toList P g_fn).symm
      _ = (L.map g_fn).sum := (((Finset.sort_perm_toList P (· ≥ ·)).symm).map g_fn).sum_eq
      _ = ∑ i : Fin r, log (L.get i : ℝ) / ((L.get i : ℝ) * log (x / L.get i)) := by
            rw [← List.sum_ofFn]; congr 1
            refine List.ext_get (by simp [r]) fun i h1 h2 => ?_
            simp [g_fn, List.get_eq_getElem]
  rw [hsum_eq]
  have hlog3_eq : log (log (log x)) = log^[3] x := by
    simp [log_iter_succ']
  rw [hlog3_eq] at habel
  exact habel

/-! ## Main Upper Bound Theorem (Bloom's induction) -/

/-- The normalized running maximum `s*(x) = max_{3 ≤ n ≤ ⌊x⌋₊} (log n / n) * log (S n)`. -/
noncomputable def sStar (x : ℝ) : ℝ :=
  if h : (Finset.Icc 3 ⌊x⌋₊).Nonempty then
    (Finset.Icc 3 ⌊x⌋₊).sup' h (fun n => log n / n * log (S n))
  else 0

lemma sStar_mono : Monotone sStar := by
  intro x y hxy
  dsimp [sStar]
  split_ifs with hx hy hy
  · refine Finset.sup'_le hx _ fun n hn => ?_
    exact Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m))
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy) hn)
  · exfalso; exact hy (hx.mono (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))
  · obtain ⟨n, hn⟩ := hy
    have hnn : 0 ≤ log n / n * log (S n) :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)))
        (Nat.cast_nonneg n)) (log_S_nonneg n)
    exact hnn.trans (Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hn)
  · exact le_rfl

lemma norm_log_S_le_sStar {n : ℕ} {x : ℝ} (hn3 : 3 ≤ n) (hnx : (n : ℝ) ≤ x) :
    log n / n * log (S n) ≤ sStar x := by
  have hmem : n ∈ Finset.Icc 3 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨hn3, Nat.le_floor hnx⟩
  have hne : (Finset.Icc 3 ⌊x⌋₊).Nonempty := ⟨n, hmem⟩
  simp only [sStar, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hmem

lemma sStar_ge_const {x : ℝ} (hx : 3 ≤ x) : log 3 / 3 * log 2 ≤ sStar x := by
  have h := norm_log_S_le_sStar (n := 3) (x := x) le_rfl hx
  have hS3 : 2 ≤ S 3 := by
    have := two_pow_UCard_le_S 3
    have hU : 1 ≤ UCard 3 := by
      have := U100_count_le_UCard 3
      have hlen : 1 ≤ (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ 3))).length := by
        have hmem : 1 ∈ U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ 3)) := by
          rw [List.mem_filter]; exact ⟨by decide, decide_eq_true (by norm_num)⟩
        exact List.length_pos_of_mem hmem
      omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UCard 3 := Nat.pow_le_pow_right (by omega) hU
      _ ≤ S 3 := this
  have hlog : log 2 ≤ log (S 3) := Real.log_le_log (by norm_num) (by exact_mod_cast hS3)
  have hpos : 0 ≤ log (3 : ℝ) / 3 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  calc log 3 / 3 * log 2 ≤ log 3 / 3 * log (S 3) := by gcongr
    _ ≤ sStar x := h

lemma sStar_nonneg (x : ℝ) : 0 ≤ sStar x := by
  dsimp [sStar]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hnn : 0 ≤ log n / n * log (S n) :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)))
        (Nat.cast_nonneg n)) (log_S_nonneg n)
    exact hnn.trans (Finset.le_sup' (fun (m : ℕ) => log m / m * log (S m)) hn)
  · exact le_rfl

/-- `u ↦ u / log u` is monotone on `[e, ∞)`. -/
lemma div_log_mono {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b) :
    a / log a ≤ b / log b := by
  have hmono : MonotoneOn (fun u : ℝ => u / log u) (Set.Ici (exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (exp 1)) ?_ ?_ ?_
    · intro u hu
      have hu' := Set.mem_Ici.mp hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu'
      have hlu : 1 ≤ log u := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu'
      exact (continuousAt_id.div (Real.continuousAt_log hu_pos.ne') (by linarith)).continuousWithinAt
    · intro u hu
      have hu' : exp 1 < u := by simpa [interior_Ici] using hu
      have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu'
      have hlu : 1 < log u := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu'
      exact ((hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : exp 1 < u := by simpa [interior_Ici] using hu
      have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu'
      have hlu : 1 < log u := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hu'
      have hd : HasDerivAt (fun v : ℝ => v / log v) ((1 * log u - u * u⁻¹) / log u ^ 2) u :=
        (hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)
      rw [hd.deriv]
      have heq : (1 * log u - u * u⁻¹) / log u ^ 2 = (log u - 1) / log u ^ 2 := by
        field_simp
      rw [heq]; exact div_nonneg (by linarith) (sq_nonneg _)
  exact hmono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

set_option maxHeartbeats 800000 in
/-- **Upper bound theorem (Bleicher–Erdős 1976 + Bloom induction + Mertens' First Theorem)**:
`∃ C > 0, ∀ᶠ N in atTop, log (S N) ≤ C * answer N`. -/
theorem erdos_320_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Real.log (S N) ≤ C * answer N := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := sum_log_div_p_log_N_div_p_le
  -- Choose X₀ large enough that:
  --   (1) X₀ ≥ expTower 3 (so log^[3] x ≥ 1 and log x ≥ e^e > 15)
  --   (2) for all x ≥ X₀, log x / (log x - log (log x)) * (log^[3] x + C₂) ≤ log^[3] x + (C₂ + 1)
  let B : ℝ := C₂ + 1
  have hB_pos : 0 < B := by linarith
  have hlog_ratio : ∀ᶠ x : ℝ in Filter.atTop,
      log x / (log x - log (log x)) * (log^[3] x + C₂) ≤ log^[3] x + B := by
    -- Suffices: log (log x) * (log^[3] x + C₂) ≤ log x - log (log x),
    -- i.e. (log (log x)) * (log (log (log x)) + C₂ + 1) ≤ log x!
    -- Since log u ≤ u^(1/4) * 4, LHS ≤ 4 * (log x)^(1/4) * (4 * (log x)^(1/4) + C₂ + 1) = o(log x)!
    filter_upwards [Filter.eventually_ge_atTop (expTower 3),
                    Real.tendsto_log_atTop.eventually_ge_atTop (max (1000 : ℝ) ((4 * (C₂ + 10)) ^ 4))]
      with x hx hlogx
    have hlog_pos : 0 < log x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlogx)
    set t := log x
    have ht14 : 4 * (C₂ + 10) ≤ t ^ ((1 : ℝ) / 4) := by
      have hge := (le_max_right (1000 : ℝ) _).trans hlogx
      calc 4 * (C₂ + 10) = ((4 * (C₂ + 10)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ t ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) (by norm_num)
    have hlt_le : log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div (x := t) (ε := 1 / 4) hlog_pos.le (by norm_num); linarith
    have hllt_le : log (log t) ≤ log t :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith [le_trans (le_max_left _ _) hlogx]))).trans (by linarith)
    have ht_pow : (t ^ ((1 : ℝ) / 4)) ^ 4 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    have hlt_lt_t : log t < t := by
      have hpos : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
      nlinarith [sq_nonneg (t ^ ((1 : ℝ) / 4) - 2)]
    have hden_pos : 0 < t - log t := by linarith
    have hkey : log t * (log (log t) + C₂ + 1) ≤ t := by
      have hpos : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
      have h1 : log (log t) + C₂ + 1 ≤ 4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1) := by linarith
      have h2 : log t * (log (log t) + C₂ + 1) ≤
          (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) :=
        mul_le_mul hlt_le h1 (by
          have : 0 ≤ log (log t) := Real.log_nonneg (by
            have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have h2 : Real.exp (Real.exp 1) ≤ 1000 := by
              calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
                _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                _ ≤ (2.72 : ℝ) ^ 3 := by gcongr
                _ ≤ 1000 := by norm_num
            have hle_t : Real.exp (Real.exp 1) ≤ t := h2.trans (le_trans (le_max_left _ _) hlogx)
            have he_le : Real.exp 1 ≤ log t := by
              rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hle_t
            linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)])
          linarith) (by positivity)
      have h3 : (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) ≤ t := by
        have ht14_ge : 40 ≤ t ^ ((1 : ℝ) / 4) := by linarith
        have hC_le : C₂ + 1 ≤ t ^ ((1 : ℝ) / 4) := by linarith
        have ht_ge : (4 * t ^ ((1 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4) + (C₂ + 1)) ≤
            20 * (t ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
        have hpow_le : 20 * (t ^ ((1 : ℝ) / 4)) ^ 2 ≤ (t ^ ((1 : ℝ) / 4)) ^ 4 := by
          have : 20 ≤ (t ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (t ^ ((1 : ℝ) / 4))]
        linarith
      linarith
    have hlog3 : log^[3] x = log (log t) := by simp [log_iter_succ', t]
    rw [hlog3]
    change t / (t - log t) * (log (log t) + C₂) ≤ log (log t) + B
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    dsimp [B]; linarith
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hlog_ratio
  let X₀ : ℝ := max (max X₁ (expTower 3)) (10 ^ 5)
  have hX₀_ge1 : (10 ^ 5 : ℝ) ≤ X₀ := le_max_right _ _
  have hX₀_geX1 : X₁ ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hX₀_geE3 : expTower 3 ≤ X₀ := (le_max_right _ _).trans (le_max_left _ _)
  -- Single-step recursion for all x ≥ X₀:
  -- sStar x ≤ A + (log^[3] x + B) * sStar (log x)
  let A : ℝ := max (sStar X₀) (14 + 8 * log 2)
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) (le_max_right _ _)
  have hstep : ∀ x : ℝ, X₀ ≤ x → sStar x ≤ A + (log^[3] x + B) * sStar (log x) := by
    intro x hx
    have hne : (Finset.Icc 3 ⌊x⌋₊).Nonempty := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩⟩
    simp only [sStar, hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun n hn => ?_
    have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    by_cases hsmall : (n : ℝ) ≤ X₀
    · calc log n / n * log (S n) ≤ sStar X₀ := norm_log_S_le_sStar hn3 hsmall
        _ ≤ A := le_max_left _ _
        _ ≤ A + (log^[3] x + B) * sStar (log x) := by
            have h3 : 1 ≤ log^[3] x := by
              have h := log_iter_mono_of_ge (k := 3) (hX₀_geE3.trans hx) (fun i hi => by
                rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
              rw [log_iter_expTower_eq le_rfl] at h
              simpa [expTower_zero] using h
            have hs := sStar_nonneg (log x)
            nlinarith
    · push Not at hsmall
      have hn100 : 10 ^ 5 ≤ n := by
        have : (10 ^ 5 : ℝ) < n := hX₀_ge1.trans_lt hsmall
        exact_mod_cast this.le
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsplit := log_S_le_smooth_plus_large_10 hn100
      dsimp only at hsplit
      set P_large := n.primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE
      -- Split P_large into p > n / 3 (where n / p ≤ 2, S(n/p) ≤ 4) and p ≤ n / 3 (where 3 ≤ n / p ≤ log n)
      let P_hi := P_large.filter (fun p => n / 3 < p)
      let P_lo := P_large.filter (fun p => p ≤ n / 3)
      have hP_split : ∑ p ∈ P_large, log (S (n / p)) =
          ∑ p ∈ P_hi, log (S (n / p)) + ∑ p ∈ P_lo, log (S (n / p)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (by
          congr 2; ext p; simp only [Finset.mem_filter, not_lt, P_lo])
      have hhi_le : ∑ p ∈ P_hi, log (S (n / p)) ≤ 8 * log 2 * (n : ℝ) / log n := by
        have hS2 : S 2 ≤ 4 := by
          have : #(E 2) ≤ #((Finset.Icc 1 2).powerset) := Finset.card_image_le
          rw [Finset.card_powerset, show #(Finset.Icc 1 2) = 2 by decide] at this
          exact this
        have hterm : ∀ p ∈ P_hi, log (S (n / p)) ≤ 2 * log 2 := fun p hp => by
          have hgt : n / 3 < p := (Finset.mem_filter.mp hp).2
          have hdiv_le : n / p ≤ 2 := by
            by_contra h3; push Not at h3
            have : 3 * p ≤ n := (Nat.le_div_iff_mul_le (by
              exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.pos)).mp h3
            have : p ≤ n / 3 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            omega
          calc log (S (n / p)) ≤ log (S 2) := log_S_mono hdiv_le
            _ ≤ log 4 := Real.log_le_log (Nat.cast_pos.mpr (S_pos 2)) (by exact_mod_cast hS2)
            _ = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have hcard_hi : (#P_hi : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        have hpi := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n))
        rw [Nat.floor_natCast, Real.log_sqrt hn_pos.le] at hpi
        have hlog4 : log (4 : ℝ) < 1.4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [log2_bounds.2]
        have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / log n := by
          rw [le_div_iff₀ hlogn_pos]
          have h1 := Real.log_le_rpow_div (x := (n : ℝ)) (ε := 1 / 4) hn_pos.le (by norm_num)
          have hn1000 : (1000 : ℝ) ≤ n := by linarith [hX₀_ge1, hsmall]
          have h14 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
            calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
                    rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have hsq : Real.sqrt n = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          have hsq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          have hlog_le_sqrt : log (n : ℝ) ≤ Real.sqrt n := by nlinarith
          nlinarith [Real.sqrt_nonneg n]
        have hpi_le : (Nat.primeCounting n : ℝ) ≤ 4 * (n : ℝ) / log n := by
          have h1 : log 4 * (n : ℝ) / (log n / 2) = 2 * log 4 * (n : ℝ) / log n := by field_simp
          have h2 : 2 * log 4 * (n : ℝ) / log n ≤ 2.8 * (n : ℝ) / log n := by
            refine div_le_div_of_nonneg_right ?_ hlogn_pos.le; nlinarith
          have h3 : 2.8 * (n : ℝ) / log n + (n : ℝ) / log n = 3.8 * (n : ℝ) / log n := by ring
          have h4 : 0 ≤ (n : ℝ) / log n := div_nonneg hn_pos.le hlogn_pos.le
          have h5 : 3.8 * (n : ℝ) / log n ≤ 4 * (n : ℝ) / log n := by
            refine div_le_div_of_nonneg_right ?_ hlogn_pos.le; linarith
          linarith
        calc ∑ p ∈ P_hi, log (S (n / p))
            ≤ ∑ _p ∈ P_hi, (2 * log 2) := Finset.sum_le_sum hterm
          _ = (#P_hi : ℝ) * (2 * log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * n / log n) * (2 * log 2) := by
              gcongr; exact hcard_hi.trans hpi_le
          _ = 8 * log 2 * n / log n := by ring
      have hlo_le : ∑ p ∈ P_lo, log (S (n / p)) ≤
          (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) := by
        have hlogn_ge3 : 3 ≤ log (n : ℝ) := by
          have h := log_iter_mono_of_ge (k := 1) (hX₀_geE3.trans hsmall.le) (fun i hi => by
            rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
          rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
          have h1 : expTower 2 ≤ log (n : ℝ) := by simpa [show 3 - 1 = 2 by omega] using h
          have h2 : (3 : ℝ) < expTower 2 := by
            simp only [expTower_succ, expTower_zero]
            have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (3 : ℝ) < exp 2 := by
                    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
                    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
          linarith
        have hterm : ∀ p ∈ P_lo, log (S (n / p)) ≤
            (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := fun p hp => by
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          have hple : p ≤ n / 3 := hpm.2
          have hm3 : 3 ≤ n / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mp hple; linarith)
          have hmn_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
          have hpgt : (n : ℝ) / log n < p := by
            by_contra hc; push Not at hc
            exact (Finset.mem_sdiff.mp hpm.1).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
          have hn_div_p_le : (n : ℝ) / p ≤ log n := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hpp.pos)]
            linarith [(div_lt_iff₀ hlogn_pos).mp hpgt]
          have hdiv_log : ((n / p : ℕ) : ℝ) / log ((n / p : ℕ) : ℝ) ≤
              ((n : ℝ) / p) / log ((n : ℝ) / p) :=
            div_log_mono (by linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ (n / p : ℕ) by exact_mod_cast hm3)]) hmn_le
          have hlm_pos : 0 < log ((n / p : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 3) hm3))
          have hm_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 3) hm3)
          have hs_le := norm_log_S_le_sStar hm3 (hmn_le.trans hn_div_p_le)
          have hSn : log (S (n / p)) ≤ sStar (log n) * (((n / p : ℕ) : ℝ) / log ((n / p : ℕ) : ℝ)) := by
            set m : ℕ := n / p
            have hmul := mul_le_mul_of_nonneg_right hs_le (div_nonneg hm_pos.le hlm_pos.le)
            calc log (S m) = (log (m : ℝ) / (m : ℝ) * log (S m)) * ((m : ℝ) / log (m : ℝ)) := by
                    field_simp
              _ ≤ sStar (log n) * ((m : ℝ) / log (m : ℝ)) := hmul
          calc log (S (n / p)) ≤ sStar (log n) * (((n : ℝ) / p) / log ((n : ℝ) / p)) :=
                hSn.trans (mul_le_mul_of_nonneg_left hdiv_log (sStar_nonneg _))
            _ = (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := by ring
        have hP_lo_sub : P_lo ⊆ (⌊(n : ℝ) / 3⌋₊).primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE := by
          intro p hp
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpp⟩,
            (Finset.mem_sdiff.mp hpm.1).2⟩
          have : (p : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hpm.2
          exact this.trans Nat.cast_div_le
        have hlogp_ge : ∀ p ∈ P_lo, log n - log (log n) ≤ log p := fun p hp => by
          have hpm := Finset.mem_filter.mp hp
          have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
          have hpgt : (n : ℝ) / log n < p := by
            by_contra hc; push Not at hc
            exact (Finset.mem_sdiff.mp hpm.1).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hc, hpp⟩)
          calc log n - log (log n) = log ((n : ℝ) / log n) := (Real.log_div hn_pos.ne' hlogn_pos.ne').symm
            _ ≤ log p := Real.log_le_log (div_pos hn_pos hlogn_pos) hpgt.le
        have hden_pos : 0 < log n - log (log n) := by
          have := Real.log_le_sub_one_of_pos hlogn_pos; linarith
        have hsum_bd : ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p)) ≤
            1 / (log n - log (log n)) * (log^[3] n + C₂) := by
          calc ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p))
              ≤ ∑ p ∈ P_lo, 1 / (log n - log (log n)) * (log p / ((p : ℝ) * log ((n : ℝ) / p))) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpm := Finset.mem_filter.mp hp
                have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpm.1).1).2
                have hnp_ge3 : 3 ≤ (n : ℝ) / p := by
                  have h1 : (p : ℝ) ≤ (n : ℝ) / 3 :=
                    (by exact_mod_cast hpm.2 : (p : ℝ) ≤ (n / 3 : ℕ)).trans Nat.cast_div_le
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hpp.pos)]; linarith
                have hlnp_pos : 0 < log ((n : ℝ) / p) := Real.log_pos (by linarith)
                have h1 : 1 ≤ log p / (log n - log (log n)) := (one_le_div hden_pos).mpr (hlogp_ge p hp)
                calc 1 / ((p : ℝ) * log ((n : ℝ) / p))
                    ≤ (log p / (log n - log (log n))) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) := by
                        nlinarith [div_nonneg zero_le_one (mul_pos (Nat.cast_pos.mpr hpp.pos) hlnp_pos).le]
                  _ = 1 / (log n - log (log n)) * (log p / ((p : ℝ) * log ((n : ℝ) / p))) := by ring
            _ = 1 / (log n - log (log n)) * ∑ p ∈ P_lo, log p / ((p : ℝ) * log ((n : ℝ) / p)) := by
                rw [← Finset.mul_sum]
            _ ≤ 1 / (log n - log (log n)) *
                  ∑ p ∈ (⌊(n : ℝ) / 3⌋₊).primesLE \ (⌊(n : ℝ) / log n⌋₊).primesLE,
                    log p / ((p : ℝ) * log ((n : ℝ) / p)) := by
                refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hden_pos.le)
                refine Finset.sum_le_sum_of_subset_of_nonneg hP_lo_sub fun p hp _ => ?_
                have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
                have hle : (p : ℝ) ≤ (n : ℝ) / 3 :=
                  (Nat.le_floor_iff (by positivity)).mp (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1
                have hlnp : 0 ≤ log ((n : ℝ) / p) := Real.log_nonneg (by
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hpp.pos)]; linarith)
                exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (mul_nonneg (Nat.cast_nonneg _) hlnp)
            _ ≤ 1 / (log n - log (log n)) * (log^[3] n + C₂) := by
                gcongr; exact hC₂ n (hX₀_geE3.trans hsmall.le)
        have hratio := hX₁ n (hX₀_geX1.trans hsmall.le)
        calc ∑ p ∈ P_lo, log (S (n / p))
            ≤ ∑ p ∈ P_lo, (n : ℝ) * sStar (log n) * (1 / ((p : ℝ) * log ((n : ℝ) / p))) :=
              Finset.sum_le_sum hterm
          _ = (n : ℝ) * sStar (log n) * ∑ p ∈ P_lo, 1 / ((p : ℝ) * log ((n : ℝ) / p)) := by
              rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) * sStar (log n) * (1 / (log n - log (log n)) * (log^[3] n + C₂)) := by
              gcongr; exact mul_nonneg hn_pos.le (sStar_nonneg _)
          _ = (n : ℝ) / log n * (log n / (log n - log (log n)) * (log^[3] n + C₂)) * sStar (log n) := by
              field_simp
          _ ≤ (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) := by
              gcongr; exact sStar_nonneg _
      have hprod_le : (log^[3] n + B) * sStar (log n) ≤ (log^[3] x + B) * sStar (log x) := by
        have h3_le : log^[3] n ≤ log^[3] x := log_iter_mono_of_ge hnx (fun i hi =>
          lt_of_lt_of_le zero_lt_one (log_iter_nonneg_of_ge_one (hX₀_geE3.trans hsmall.le) (by omega)))
        have hs_le : sStar (log n) ≤ sStar (log x) :=
          sStar_mono (Real.log_le_log hn_pos hnx)
        have hnn : 0 ≤ log^[3] n + B := by
          linarith [log_iter_nonneg_of_ge_one (hX₀_geE3.trans hsmall.le) (le_refl 3)]
        exact mul_le_mul (by linarith) hs_le (sStar_nonneg _) (by linarith)
      have hA_ge : 14 + 8 * log 2 ≤ A := le_max_right _ _
      have hcancel : log n / n * (14 * n / log n + 8 * log 2 * n / log n) = 14 + 8 * log 2 := by
        field_simp
      have hcancel2 : log n / n * (n / log n * ((log^[3] x + B) * sStar (log x))) =
          (log^[3] x + B) * sStar (log x) := by field_simp
      have hnn_f : 0 ≤ log n / n := div_nonneg hlogn_pos.le hn_pos.le
      calc log n / n * log (S n)
          ≤ log n / n * (14 * n / log n + 8 * log 2 * n / log n +
              n / log n * (log^[3] n + B) * sStar (log n)) := by gcongr; linarith
        _ ≤ log n / n * (14 * n / log n + 8 * log 2 * n / log n +
              n / log n * ((log^[3] x + B) * sStar (log x))) := by
            refine mul_le_mul_of_nonneg_left ?_ hnn_f
            have hmul : (n : ℝ) / log n * (log^[3] n + B) * sStar (log n) ≤
                (n : ℝ) / log n * ((log^[3] x + B) * sStar (log x)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hprod_le (div_nonneg hn_pos.le hlogn_pos.le)
            linarith
        _ = (14 + 8 * log 2) + (log^[3] x + B) * sStar (log x) := by
            rw [mul_add, hcancel, hcancel2]
        _ ≤ A + (log^[3] x + B) * sStar (log x) := by linarith
  -- Iterate hstep by strong induction on rdepth x!
  let c₀ : ℝ := log 3 / 3 * log 2
  have hc₀_pos : 0 < c₀ :=
    mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (Real.log_pos (by norm_num))
  let D : ℝ := B + A / c₀
  have hD_pos : 0 < D := by positivity
  let K : ℝ := max (sStar X₀) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hind : ∀ d : ℕ, ∀ x : ℝ, 3 ≤ x → rdepth x = d →
      sStar x ≤ K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) *
        exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx hd
      by_cases hsmall : x ≤ X₀
      · have hs : sStar x ≤ K := (sStar_mono hsmall).trans (le_max_left _ _)
        have hprod : 1 ≤ ∏ j ∈ Finset.Icc 3 d, log^[j] x := by
          rw [← hd]; exact expTower_prod_ge_one (by linarith)
        have hexp : 1 ≤ exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
          refine Real.one_le_exp (mul_nonneg hD_pos.le (Finset.sum_nonneg fun j hj => ?_))
          rw [← hd] at hj
          have hinv_nn : 0 ≤ (log^[j] x)⁻¹ :=
            inv_nonneg.mpr (by linarith [one_le_log_iter_of_le_rdepth (by linarith : 1 ≤ x) (Finset.mem_Icc.mp hj).2])
          exact hinv_nn
        have h1 : K ≤ K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) := le_mul_of_one_le_right hK_pos.le hprod
        have h2 : K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) ≤
            K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) * exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) :=
          le_mul_of_one_le_right (by positivity) hexp
        exact hs.trans (h1.trans h2)
      · push Not at hsmall
        have hx_e3 : expTower 3 ≤ x := hX₀_geE3.trans hsmall.le
        have hlogx_ge3 : 3 ≤ log x := by
          have h := log_iter_mono_of_ge (k := 1) hx_e3 (fun i hi => by
            rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
          rw [log_iter_expTower_eq (by omega : 1 ≤ 3)] at h
          have h1 : expTower 2 ≤ log x := by simpa [show 3 - 1 = 2 by omega] using h
          have h2 : (3 : ℝ) < expTower 2 := by
            simp only [expTower_succ, expTower_zero]
            have h1 : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
            calc (3 : ℝ) < exp 2 := by
                    have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
                    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              _ < exp (exp 1) := Real.exp_lt_exp.mpr h1
          linarith
        have hx_e : exp 1 ≤ x := (Real.exp_one_lt_d9.le).trans (by linarith)
        have hd_log : rdepth (log x) + 1 = d := by rw [← hd]; exact rdepth_log_add_one hx_e
        have hd_ge3 : 3 ≤ d := by
          rw [← hd]; exact rdepth_ge_of_expTower_le (by exact hx_e3)
        have hih := ih (rdepth (log x)) (by omega) (log x) hlogx_ge3 rfl
        have hA_le : A ≤ (A / c₀) * sStar (log x) := by
          have := sStar_ge_const hlogx_ge3
          calc A = (A / c₀) * c₀ := by field_simp
            _ ≤ (A / c₀) * sStar (log x) := by gcongr
        have hlog3_pos : 0 < log^[3] x :=
          lt_of_lt_of_le zero_lt_one (log_iter_nonneg_of_ge_one hx_e3 le_rfl)
        have hrec := hstep x hsmall.le
        have hfactor : log^[3] x + D ≤ log^[3] x * exp (D * (log^[3] x)⁻¹) := by
          have h1 : 1 + D * (log^[3] x)⁻¹ ≤ exp (D * (log^[3] x)⁻¹) := by
            linarith [Real.add_one_le_exp (D * (log^[3] x)⁻¹)]
          calc log^[3] x + D = log^[3] x * (1 + D * (log^[3] x)⁻¹) := by field_simp
            _ ≤ log^[3] x * exp (D * (log^[3] x)⁻¹) := by gcongr
        -- Shift index j ↦ j + 1 in the product and sum!
        have hprod_shift : log^[3] x * ∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x) =
            ∏ j ∈ Finset.Icc 3 d, log^[j] x := by
          have hIcc : Finset.Icc 3 d = insert 3 (Finset.Icc 4 d) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          congr 1
          refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [← log_iter_succ]
        have hsum_shift : (log^[3] x)⁻¹ + ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹ =
            ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹ := by
          have hIcc : Finset.Icc 3 d = insert 3 (Finset.Icc 4 d) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rw [← log_iter_succ]
        calc sStar x ≤ (log^[3] x + D) * sStar (log x) := by
                have hstep1 : A + (log^[3] x + B) * sStar (log x) ≤
                    (A / c₀) * sStar (log x) + (log^[3] x + B) * sStar (log x) := by linarith
                calc sStar x ≤ A + (log^[3] x + B) * sStar (log x) := hrec
                  _ ≤ (A / c₀) * sStar (log x) + (log^[3] x + B) * sStar (log x) := hstep1
                  _ = (log^[3] x + D) * sStar (log x) := by dsimp [D]; ring
          _ ≤ (log^[3] x * exp (D * (log^[3] x)⁻¹)) *
                (K * (∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x)) *
                  exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹)) :=
              mul_le_mul hfactor hih (sStar_nonneg _) (by positivity)
          _ = K * (log^[3] x * ∏ j ∈ Finset.Icc 3 (rdepth (log x)), log^[j] (log x)) *
                (exp (D * (log^[3] x)⁻¹) *
                  exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (log x)), (log^[j] (log x))⁻¹)) := by ring
          _ = K * (∏ j ∈ Finset.Icc 3 d, log^[j] x) *
                exp (D * ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹) := by
              rw [hprod_shift, ← Real.exp_add, ← mul_add, hsum_shift]
  refine ⟨K * exp (2 * D), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hN_r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have h1 := norm_log_S_le_sStar hN3 le_rfl
  have h2 := hind (rdepth N) N hN_r rfl
  have hsum2 := sum_inv_log_iter_le_two (x := (N : ℝ)) (by linarith)
  have h3 : sStar N ≤ K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N := by
    have hdeq : depth N = rdepth (N : ℝ) := depth_eq_rdepth N
    rw [hdeq]
    have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) :=
      expTower_prod_ge_one (x := (N : ℝ)) (by linarith)
    have hKprod_nn : 0 ≤ K * ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) :=
      mul_nonneg hK_pos.le (le_trans zero_le_one hprod_ge)
    have hexp_le : exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), (log^[j] (N : ℝ))⁻¹) ≤ exp (D * 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum2 hD_pos.le)
    have hmul : K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) *
        exp (D * ∑ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), (log^[j] (N : ℝ))⁻¹) ≤
        K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) * exp (D * 2) :=
      mul_le_mul_of_nonneg_left hexp_le hKprod_nn
    have hring : K * (∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ)) * exp (D * 2) =
        K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (rdepth (N : ℝ)), log^[j] (N : ℝ) := by
      rw [mul_comm D 2]; ring
    exact h2.trans (hmul.trans_eq hring)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_pos : 0 < log (N : ℝ) := Real.log_pos (by linarith)
  have heq_lhs : log (S N) = N / log N * (log N / N * log (S N)) := by field_simp
  have hstep_mul := mul_le_mul_of_nonneg_left (h1.trans h3) (div_nonneg hN_pos.le hlogN_pos.le)
  have heq_rhs : (N : ℝ) / log N * (K * exp (2 * D) * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N) =
      K * exp (2 * D) * answer N := by
    rw [show answer N = N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N from rfl]; ring
  exact (heq_lhs.trans_le hstep_mul).trans_eq heq_rhs

end Erdos320Proofs
