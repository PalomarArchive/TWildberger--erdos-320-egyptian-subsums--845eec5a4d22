/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Basic Properties of `S`, `depth`, Iterated Logarithms, and the Doubling Set `U`

Provides:
- `Erdos320Proofs.S_def`, `depth_def`, `answer_def` (matching `Erdos320` in `Challenge.lean` /
  `Solution.lean` identically).
- Iterated logarithm & exponential tower (`expTower`) lemmas, including exact `depth` identities
  and `∑ j ∈ Icc 3 (depth N), (log^[j] N)⁻¹ ≤ 2`.
- BGMS25 [arXiv:2509.10030] Lemmas 0C, 1C, 2C, and the lower-inclusion half of Lemma 4C (`U(100)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Filter Real
open _root_.Nat hiding log
open scoped Finset BigOperators

namespace Erdos320Proofs

/-! ## Core definitions (mirrored verbatim with `Erdos320`) -/

def S (N : ℕ) : ℕ :=
  #((Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n)

noncomputable def depth (N : ℕ) : ℕ :=
  sInf {k : ℕ | log^[k] N < exp 1}

noncomputable def answer (N : ℕ) : ℝ :=
  N / log N * ∏ j ∈ Finset.Icc 3 (depth N), log^[j] N

/-! ## Exponential tower `e_k` and iterated logarithms -/

/-- `expTower 0 = 1` and `expTower (k + 1) = exp (expTower k)`. -/
noncomputable def expTower : ℕ → ℝ
  | 0 => 1
  | k + 1 => exp (expTower k)

@[simp] lemma expTower_zero : expTower 0 = 1 := rfl
@[simp] lemma expTower_succ (k : ℕ) : expTower (k + 1) = exp (expTower k) := rfl

lemma expTower_pos (k : ℕ) : 0 < expTower k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k _ => exact Real.exp_pos _

lemma expTower_ge_one (k : ℕ) : 1 ≤ expTower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Real.one_le_exp (by linarith)

lemma two_mul_le_exp {t : ℝ} (ht : 1 ≤ t) : 2 * t ≤ exp t := by
  have h := Real.sum_le_exp_of_nonneg (x := t) (by linarith) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

lemma two_pow_le_expTower (k : ℕ) : (2 : ℝ) ^ k ≤ expTower k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring, expTower_succ]
    calc (2 : ℝ) * 2 ^ k ≤ 2 * expTower k := by linarith
      _ ≤ exp (expTower k) := two_mul_le_exp (expTower_ge_one k)

lemma expTower_strictMono : StrictMono expTower := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [expTower_succ]
  have := two_mul_le_exp (expTower_ge_one k)
  linarith [expTower_pos k]

lemma log_expTower_succ (k : ℕ) : log (expTower (k + 1)) = expTower k := by
  rw [expTower_succ, Real.log_exp]

lemma log_iter_succ (k : ℕ) (x : ℝ) : log^[k + 1] x = log^[k] (log x) :=
  Function.iterate_succ_apply log k x

lemma log_iter_succ' (k : ℕ) (x : ℝ) : log^[k + 1] x = log (log^[k] x) :=
  Function.iterate_succ_apply' log k x

lemma log_iter_expTower_eq {k j : ℕ} (hjk : j ≤ k) :
    log^[j] (expTower k) = expTower (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [log_iter_succ, log_expTower_succ, ih (by omega)]
      simp

lemma log_iter_expTower_self (k : ℕ) : log^[k] (expTower k) = 1 := by
  simpa using log_iter_expTower_eq (le_refl k)

lemma log_iter_expTower_pred (k : ℕ) : log^[k] (expTower (k + 1)) = exp 1 := by
  simpa using log_iter_expTower_eq (Nat.le_succ k)

lemma log_iter_mono_of_ge {k : ℕ} {x y : ℝ} (hxy : x ≤ y)
    (hx : ∀ i < k, 0 < log^[i] x) : log^[k] x ≤ log^[k] y := by
  induction k generalizing x y with
  | zero => simpa using hxy
  | succ k ih =>
    have h0 : 0 < x := by simpa using hx 0 (Nat.zero_lt_succ k)
    have hlog : log x ≤ log y := Real.log_le_log h0 hxy
    rw [log_iter_succ, log_iter_succ]
    exact ih hlog (fun i hi => by simpa [log_iter_succ] using hx (i + 1) (by omega))

lemma expTower_le_iff_le_log_iter {k : ℕ} {x : ℝ} :
    expTower k ≤ x ↔ ∀ i ≤ k, 1 ≤ log^[i] x := by
  constructor
  · intro hx i hi
    have hpos : ∀ j < i, 0 < log^[j] (expTower k) := fun j hj => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _
    have hle := log_iter_mono_of_ge hx hpos
    rw [log_iter_expTower_eq (by omega)] at hle
    exact (expTower_ge_one _).trans hle
  · intro h
    induction k generalizing x with
    | zero => simpa using h 0 (le_refl 0)
    | succ k ih =>
      have hlog : expTower k ≤ log x := ih (fun i hi => by
        simpa [log_iter_succ] using h (i + 1) (by omega))
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (by simpa using h 0 (Nat.zero_le _))
      calc expTower (k + 1) = exp (expTower k) := rfl
        _ ≤ exp (log x) := Real.exp_le_exp.mpr hlog
        _ = x := Real.exp_log hx0

lemma depth_set_nonempty (x : ℝ) : {k : ℕ | log^[k] x < exp 1}.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hall : ∀ k : ℕ, exp 1 ≤ log^[k] x := fun k => by
    have hk : k ∉ {j : ℕ | log^[j] x < exp 1} := by simp [h]
    exact not_lt.mp hk
  have htower : ∀ k : ℕ, expTower k ≤ x := fun k =>
    expTower_le_iff_le_log_iter.mpr fun i _ =>
      (Real.one_le_exp (by norm_num)).trans (hall i)
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have : (k : ℝ) < expTower k := by
    calc (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ expTower k := two_pow_le_expTower k
  linarith [htower k]

/-- Real-valued depth matching `Erdos320.depth` on natural numbers. -/
noncomputable def rdepth (x : ℝ) : ℕ :=
  sInf {k : ℕ | log^[k] x < exp 1}

lemma depth_eq_rdepth (N : ℕ) : depth N = rdepth (N : ℝ) := rfl

lemma rdepth_spec (x : ℝ) : log^[rdepth x] x < exp 1 :=
  Nat.sInf_mem (depth_set_nonempty x)

lemma le_log_iter_of_lt_rdepth {x : ℝ} {j : ℕ} (hj : j < rdepth x) :
    exp 1 ≤ log^[j] x := by
  by_contra h
  push Not at h
  have : rdepth x ≤ j := Nat.sInf_le h
  omega

lemma rdepth_eq_iff {x : ℝ} {k : ℕ} :
    rdepth x = k ↔ log^[k] x < exp 1 ∧ ∀ j < k, exp 1 ≤ log^[j] x := by
  constructor
  · intro h
    subst h
    exact ⟨rdepth_spec x, fun j hj => le_log_iter_of_lt_rdepth hj⟩
  · rintro ⟨hlt, hge⟩
    refine le_antisymm (Nat.sInf_le hlt) ?_
    by_contra h
    push Not at h
    have := hge (rdepth x) h
    linarith [rdepth_spec x]

lemma one_le_log_iter_of_le_rdepth {x : ℝ} (hx : 1 ≤ x) {j : ℕ} (hj : j ≤ rdepth x) :
    1 ≤ log^[j] x := by
  cases j with
  | zero => simpa using hx
  | succ j =>
    rw [log_iter_succ']
    have hge := le_log_iter_of_lt_rdepth (Nat.lt_of_succ_le hj)
    calc (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (log^[j] x) := Real.log_le_log (Real.exp_pos 1) hge

lemma rdepth_log_add_one {x : ℝ} (hx : exp 1 ≤ x) :
    rdepth (log x) + 1 = rdepth x := by
  symm
  rw [rdepth_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [log_iter_succ]; exact rdepth_spec (log x)
  · intro j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      rw [log_iter_succ]
      exact le_log_iter_of_lt_rdepth (by omega)

lemma rdepth_ge_of_expTower_le {x : ℝ} {k : ℕ} (hx : expTower (k + 1) ≤ x) :
    k + 1 ≤ rdepth x := by
  by_contra h
  push Not at h
  have h1 := rdepth_spec x
  have h2 := expTower_le_iff_le_log_iter.mp hx
  have h3 : log^[rdepth x] (expTower (k + 1)) ≤ log^[rdepth x] x :=
    log_iter_mono_of_ge hx (fun i hi => by
      rw [log_iter_expTower_eq (by omega)]; exact expTower_pos _)
  rw [log_iter_expTower_eq (by omega)] at h3
  have h4 : expTower 1 ≤ expTower (k + 1 - rdepth x) :=
    expTower_strictMono.monotone (by omega)
  simp only [expTower_succ, expTower_zero] at h4
  linarith

lemma sum_inv_log_iter_le_two {x : ℝ} (hx : 1 ≤ x) :
    ∑ j ∈ Finset.Icc 3 (rdepth x), (log^[j] x)⁻¹ ≤ 2 := by
  set d := rdepth x
  by_cases hd : d < 3
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  have hpow : ∀ r : ℕ, r ≤ d - 3 → (2 : ℝ) ^ r ≤ log^[d - r] x := by
    intro r hr
    induction r with
    | zero =>
      simpa using one_le_log_iter_of_le_rdepth hx (by omega : d ≤ d)
    | succ r ih =>
      have hstep : log^[d - r] x = log (log^[d - (r + 1)] x) := by
        rw [show d - r = (d - (r + 1)) + 1 by omega, log_iter_succ']
      have hpos : 0 < log^[d - (r + 1)] x :=
        lt_of_lt_of_le zero_lt_one (one_le_log_iter_of_le_rdepth hx (by omega))
      have heq : log^[d - (r + 1)] x = exp (log^[d - r] x) := by
        rw [hstep, Real.exp_log hpos]
      rw [heq, _root_.pow_succ']
      have hih := ih (by omega)
      calc (2 : ℝ) * 2 ^ r ≤ 2 * log^[d - r] x := by linarith
        _ ≤ exp (log^[d - r] x) := two_mul_le_exp (one_le_log_iter_of_le_rdepth hx (by omega))
  calc ∑ j ∈ Finset.Icc 3 d, (log^[j] x)⁻¹
      ≤ ∑ j ∈ Finset.Icc 3 d, ((2 : ℝ)⁻¹) ^ (d - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        have h := hpow (d - j) (by omega)
        rw [show d - (d - j) = j by omega] at h
        rw [inv_pow]
        exact inv_anti₀ (by positivity) h
    _ = ∑ r ∈ Finset.range (d - 3 + 1), ((2 : ℝ)⁻¹) ^ r := by
        refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨d - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
    _ ≤ 2 := by
        have hgeom := geom_sum_eq (x := (2 : ℝ)⁻¹) (by norm_num) (d - 3 + 1)
        rw [hgeom]
        have : 0 ≤ ((2 : ℝ)⁻¹) ^ (d - 3 + 1) := by positivity
        have hval : ((2 : ℝ)⁻¹ ^ (d - 3 + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
            2 - 2 * (2 : ℝ)⁻¹ ^ (d - 3 + 1) := by ring
        linarith

lemma rdepth_le_of_log_iter_lt {x : ℝ} {k : ℕ} (h : log^[k] x < exp 1) : rdepth x ≤ k :=
  Nat.sInf_le h

lemma expTower_prod_ge_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] x := by
  have h : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ log^[j] x) → 1 ≤ ∏ j ∈ s, log^[j] x := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have ha1 := hs a (Finset.mem_cons_self _ _)
      have hs1 := ih fun j hj => hs j (Finset.mem_cons_of_mem hj)
      nlinarith
  exact h _ fun j hj => one_le_log_iter_of_le_rdepth hx (Finset.mem_Icc.mp hj).2

lemma prod_log_iter_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] x :=
  lt_of_lt_of_le zero_lt_one (expTower_prod_ge_one hx)

lemma prod_log_iter_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] x ≤ ∏ j ∈ Finset.Icc 3 (rdepth y), log^[j] y := by
  have hy : 1 ≤ y := hx.trans hxy
  have hdle : rdepth x ≤ rdepth y := by
    by_contra h
    push Not at h
    have hpos : ∀ i < rdepth y, 0 < log^[i] x := fun i hi =>
      lt_of_lt_of_le zero_lt_one (one_le_log_iter_of_le_rdepth hx (by omega))
    have hle := log_iter_mono_of_ge hxy hpos
    have hge := le_log_iter_of_lt_rdepth h
    linarith [rdepth_spec y]
  have h1 : ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] x ≤
      ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] y := by
    have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ log^[j] x ∧ log^[j] x ≤ log^[j] y) →
        ∏ j ∈ s, log^[j] x ≤ ∏ j ∈ s, log^[j] y := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have ha' := hs a (Finset.mem_cons_self _ _)
        have hs' := ih fun j hj => hs j (Finset.mem_cons_of_mem hj)
        have hp_nn : 0 ≤ ∏ j ∈ s, log^[j] x :=
          Finset.prod_nonneg fun j hj => (hs j (Finset.mem_cons_of_mem hj)).1
        exact mul_le_mul ha'.2 hs' hp_nn (ha'.1.trans ha'.2)
    refine hgen _ fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    exact ⟨by linarith [one_le_log_iter_of_le_rdepth hx hj'.2],
      log_iter_mono_of_ge hxy (fun i hi =>
        lt_of_lt_of_le zero_lt_one (one_le_log_iter_of_le_rdepth hx (by omega)))⟩
  have h2 : ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] y ≤
      ∏ j ∈ Finset.Icc 3 (rdepth y), log^[j] y := by
    rw [← Finset.prod_sdiff (Finset.Icc_subset_Icc_right hdle)]
    have hsub_ge : 1 ≤ ∏ j ∈ Finset.Icc 3 (rdepth y) \ Finset.Icc 3 (rdepth x), log^[j] y := by
      have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ log^[j] y) → 1 ≤ ∏ j ∈ s, log^[j] y := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have ha1 := hs a (Finset.mem_cons_self _ _)
          have hs1 := ih fun j hj => hs j (Finset.mem_cons_of_mem hj)
          nlinarith
      exact hgen _ fun j hj =>
        one_le_log_iter_of_le_rdepth hy (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).2
    have hx_nn : 0 ≤ ∏ j ∈ Finset.Icc 3 (rdepth x), log^[j] y :=
      Finset.prod_nonneg fun j hj => by
        have hle : j ≤ rdepth y := (Finset.mem_Icc.mp hj).2.trans hdle
        linarith [one_le_log_iter_of_le_rdepth hy hle]
    nlinarith
  exact h1.trans h2

lemma log_iter_nonneg_of_ge_one {k : ℕ} {x : ℝ} (hx : expTower k ≤ x) {i : ℕ} (hi : i ≤ k) :
    1 ≤ log^[i] x :=
  (expTower_le_iff_le_log_iter.mp hx) i hi

/-! ## Basic properties of `S(N)` -/

/-- The finite set of Egyptian fraction subsums of `{1, ..., N}`. -/
def E (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).powerset.image fun A : Finset ℕ ↦ ∑ n ∈ A, (1 : ℚ) / n

lemma S_eq_card_E (N : ℕ) : S N = #(E N) := rfl

lemma E_zero : E 0 = {0} := by
  simp [E]

lemma S_zero : S 0 = 1 := by
  simp [S]

lemma zero_mem_E (N : ℕ) : (0 : ℚ) ∈ E N := by
  refine Finset.mem_image.mpr ⟨∅, by simp, by simp⟩

lemma S_pos (N : ℕ) : 0 < S N :=
  Finset.card_pos.mpr ⟨0, zero_mem_E N⟩

lemma E_mono : Monotone E := by
  intro m n hmn
  refine Finset.image_subset_image (Finset.powerset_mono.mpr ?_)
  exact Finset.Icc_subset_Icc_right hmn

lemma S_mono : Monotone S :=
  fun _ _ hmn => Finset.card_le_card (E_mono hmn)

lemma log_S_nonneg (N : ℕ) : 0 ≤ Real.log (S N) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (S_pos N))

lemma log_S_mono : Monotone (fun N => Real.log (S N)) :=
  fun _ _ hmn => Real.log_le_log (Nat.cast_pos.mpr (S_pos _)) (Nat.cast_le.mpr (S_mono hmn))

lemma E_succ (N : ℕ) :
    E (N + 1) = E N ∪ (E N).image (· + (1 : ℚ) / (N + 1)) := by
  ext q
  simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨A, hA, rfl⟩
    by_cases hmem : N + 1 ∈ A
    · right
      refine ⟨∑ n ∈ A.erase (N + 1), (1 : ℚ) / n, ⟨A.erase (N + 1), ?_, rfl⟩, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hxA := Finset.mem_Icc.mp (hA hx'.2)
        exact Finset.mem_Icc.mpr ⟨hxA.1, by omega⟩
      · have := Finset.add_sum_erase A (fun n : ℕ => (1 : ℚ) / n) hmem
        push_cast at this ⊢
        linarith
    · left
      refine ⟨A, ?_, rfl⟩
      intro x hx
      have hxA := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hxA.1, by have : x ≠ N + 1 := fun h => hmem (h ▸ hx); omega⟩
  · rintro (⟨A, hA, rfl⟩ | ⟨_, ⟨A, hA, rfl⟩, rfl⟩)
    · exact ⟨A, hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ N)), rfl⟩
    · have hnot : N + 1 ∉ A := fun h => by have := (Finset.mem_Icc.mp (hA h)).2; omega
      refine ⟨insert (N + 1) A, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ N) (hA hxA)
      · rw [Finset.sum_insert hnot]; push_cast; ring

/-! ## BGMS25 doubling set `U` and Lemmas 0C, 1C, 2C, and `U(100)` -/

/-- The doubling set `U` of BGMS25 (arXiv:2509.10030, Section 2): positive integers `N` such that
`1 / N` is not representable as `∑_{n=1}^{N-1} w n / n` with `w n ∈ {-1, 0, 1}`. -/
def inU (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ w : ℕ → ℤ, (∀ n ∈ Finset.Icc 1 (N - 1), w n = -1 ∨ w n = 0 ∨ w n = 1) →
    ∑ n ∈ Finset.Icc 1 (N - 1), (w n : ℚ) / n ≠ (1 : ℚ) / N

/-- `UFin x` is `U ∩ [1, ⌊x⌋₊]`. -/
noncomputable def UFin (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter inU

/-- Real cardinality `|U(x)|`. -/
noncomputable def UCard (x : ℝ) : ℕ := #(UFin x)

lemma UCard_mono : Monotone UCard := by
  intro x y hxy
  classical
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

lemma UCard_eq_UCard_floor (x : ℝ) : UCard x = UCard ⌊x⌋₊ := by
  classical
  simp [UCard, UFin]

/-- BGMS25 Lemma 0C (forward direction): `N ∈ U → S N = 2 * S (N - 1)`. -/
lemma S_eq_two_mul_of_inU {N : ℕ} (hN : inU N) : S N = 2 * S (N - 1) := by
  obtain ⟨hpos, hw⟩ := hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
  simp only [Nat.add_sub_cancel] at hw ⊢
  rw [S_eq_card_E, S_eq_card_E, E_succ, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · ring
  · intro a b hab; linarith
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [E, Finset.mem_image, Finset.mem_powerset] at hq1 hq2
    obtain ⟨A, hA, rfl⟩ := hq1
    obtain ⟨_, ⟨B, hB, rfl⟩, heq⟩ := hq2
    let w : ℕ → ℤ := fun n => (if n ∈ A then (1 : ℤ) else 0) - (if n ∈ B then 1 else 0)
    have hmem_w : ∀ n ∈ Finset.Icc 1 m, w n = -1 ∨ w n = 0 ∨ w n = 1 := fun n _ => by
      dsimp [w]; split_ifs <;> omega
    apply hw w hmem_w
    have hsum : ∑ n ∈ Finset.Icc 1 m, (w n : ℚ) / n =
        (∑ n ∈ A, (1 : ℚ) / n) - (∑ n ∈ B, (1 : ℚ) / n) := by
      have hA' : ∑ n ∈ Finset.Icc 1 m, (if n ∈ A then (1 : ℚ) else 0) / n =
          ∑ n ∈ A, (1 : ℚ) / n := by
        rw [← Finset.sum_subset hA (by intro x _ hx; simp [hx])]
        refine Finset.sum_congr rfl fun x hx => by simp [hx]
      have hB' : ∑ n ∈ Finset.Icc 1 m, (if n ∈ B then (1 : ℚ) else 0) / n =
          ∑ n ∈ B, (1 : ℚ) / n := by
        rw [← Finset.sum_subset hB (by intro x _ hx; simp [hx])]
        refine Finset.sum_congr rfl fun x hx => by simp [hx]
      rw [← hA', ← hB', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [w]; push_cast; ring
    rw [hsum]; push_cast at heq ⊢; linarith

/-- BGMS25 Lemma 1C: `2 ^ |U(N)| ≤ S N`. -/
lemma two_pow_UCard_le_S (N : ℕ) : 2 ^ UCard N ≤ S N := by
  classical
  induction N with
  | zero =>
    simp [UCard, UFin, S_zero]
  | succ n ih =>
    have hsub : UFin (n + 1 : ℕ) =
        if inU (n + 1) then insert (n + 1) (UFin n) else UFin n := by
      ext k
      by_cases h : inU (n + 1) <;> simp only [h, ↓reduceIte, UFin, Nat.floor_natCast,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      · constructor
        · rintro ⟨⟨h1, h2⟩, hk⟩
          by_cases heq : k = n + 1
          · exact Or.inl heq
          · exact Or.inr ⟨⟨h1, by omega⟩, hk⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hk⟩)
          · exact ⟨⟨by omega, le_rfl⟩, h⟩
          · exact ⟨⟨h1, by omega⟩, hk⟩
      · constructor
        · rintro ⟨⟨h1, h2⟩, hk⟩
          exact ⟨⟨h1, by have : k ≠ n + 1 := fun heq => h (heq ▸ hk); omega⟩, hk⟩
        · rintro ⟨⟨h1, h2⟩, hk⟩
          exact ⟨⟨h1, by omega⟩, hk⟩
    have hnot : n + 1 ∉ UFin n := by
      simp [UFin]
    by_cases h : inU (n + 1)
    · have hcard : UCard (n + 1 : ℕ) = UCard n + 1 := by
        have hsub' : UFin ((n + 1 : ℕ) : ℝ) = insert (n + 1) (UFin n) := by simpa [h] using hsub
        unfold UCard
        rw [hsub', Finset.card_insert_of_notMem hnot]
      rw [hcard, _root_.pow_succ', S_eq_two_mul_of_inU h]
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left 2 ih
    · have hcard : UCard (n + 1 : ℕ) = UCard n := by
        have hsub' : UFin ((n + 1 : ℕ) : ℝ) = UFin n := by simpa [h] using hsub
        unfold UCard
        rw [hsub']
      rw [hcard]
      exact ih.trans (S_mono (Nat.le_succ n))

lemma UCard_mul_log_two_le_log_S (N : ℕ) : (UCard N : ℝ) * Real.log 2 ≤ Real.log (S N) := by
  have h : ((2 ^ UCard N : ℕ) : ℝ) ≤ (S N : ℝ) := by exact_mod_cast two_pow_UCard_le_S N
  have hlog := Real.log_le_log (by positivity) h
  simpa [Real.log_pow] using hlog

lemma one_mem_U : inU 1 := by
  refine ⟨le_rfl, fun w _ => ?_⟩
  simp

/-- BGMS25 `g_m = lcm{1, ..., m} * ∑_{j=1}^m 1 / j` as a natural number. -/
def gVal (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, Nat.lcmUpto m / j

lemma gVal_cast_eq (m : ℕ) :
    (gVal m : ℚ) = (Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
  unfold gVal
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hdvd : j ∣ Nat.lcmUpto m := Finset.dvd_lcm hj
  have hjpos : (j : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hj).1; positivity
  have hdiv : ((Nat.lcmUpto m / j : ℕ) : ℚ) = (Nat.lcmUpto m : ℚ) / j :=
    Nat.cast_div hdvd hjpos
  rw [hdiv]; ring

lemma gVal_one : gVal 1 = 1 := by decide
lemma gVal_two : gVal 2 = 3 := by decide
lemma gVal_three : gVal 3 = 11 := by decide
lemma gVal_four : gVal 4 = 25 := by decide
lemma gVal_five : gVal 5 = 137 := by decide

/-- A prime `p` is compatible with `m` if `p` does not divide the numerator of
`1/m - ∑_{j=1}^{m-1} w j / j` for any `w j ∈ {-1, 0, 1}`. -/
def compatible (p m : ℕ) : Prop :=
  p.Prime ∧ ∀ w : ℕ → ℤ, (∀ j ∈ Finset.Icc 1 (m - 1), w j = -1 ∨ w j = 0 ∨ w j = 1) →
    ¬ (p : ℤ) ∣ ((1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j).num

lemma compatible_of_gt_gVal {p m : ℕ} (hp : p.Prime) (hm : inU m) (hgt : gVal m < p) :
    compatible p m := by
  refine ⟨hp, fun w hw hdvd => ?_⟩
  set q : ℚ := (1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j
  have hqne : q ≠ 0 := by
    intro h0
    have := sub_eq_zero.mp h0
    exact hm.2 w hw this.symm
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hqne
  have hle_p : (p : ℤ) ≤ |q.num| := Int.le_of_dvd (abs_pos.mpr hnum_ne) (by
    rcases le_or_gt 0 q.num with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd)
  have hden_dvd : (q.den : ℕ) ∣ Nat.lcmUpto m := by
    have hmul : ∃ k : ℤ, q * (Nat.lcmUpto m : ℚ) = k := by
      refine ⟨(Nat.lcmUpto m / m : ℕ) - ∑ j ∈ Finset.Icc 1 (m - 1), w j * (Nat.lcmUpto m / j : ℕ), ?_⟩
      simp only [q, sub_mul, Finset.sum_mul, Int.cast_sub, Int.cast_natCast, Int.cast_sum,
        Int.cast_mul]
      have hdm : m ∣ Nat.lcmUpto m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm.1, le_rfl⟩)
      congr 1
      · have hm0 : (m : ℚ) ≠ 0 := by have := hm.1; positivity
        rw [Nat.cast_div hdm hm0]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        have hdj : j ∣ Nat.lcmUpto m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_div hdj hj0]; ring
    obtain ⟨k, hk⟩ := hmul
    have hq_eq : (q.num : ℚ) * (Nat.lcmUpto m : ℚ) = (k : ℚ) * (q.den : ℚ) := by
      calc (q.num : ℚ) * (Nat.lcmUpto m : ℚ)
          = (q * q.den) * Nat.lcmUpto m := by rw [← Rat.mul_den_eq_num]
        _ = (q * Nat.lcmUpto m) * q.den := by ring
        _ = k * q.den := by rw [hk]
    have hq_int : q.num * (Nat.lcmUpto m : ℤ) = k * (q.den : ℤ) := by exact_mod_cast hq_eq
    have hdvd_int : (q.den : ℤ) ∣ q.num * (Nat.lcmUpto m : ℤ) := ⟨k, by linarith⟩
    have hcop : IsCoprime (q.den : ℤ) q.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using q.reduced.symm)
    have := hcop.dvd_of_dvd_mul_left hdvd_int
    exact_mod_cast this
  have hnum_le : ((|q.num| : ℤ) : ℚ) ≤ (gVal m : ℚ) := by
    have hq_abs : |q| ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
      calc |q|
          ≤ |(1 : ℚ) / m| + |∑ j ∈ Finset.Icc 1 (m - 1), (w j : ℚ) / j| := abs_sub _ _
        _ ≤ (1 : ℚ) / m + ∑ j ∈ Finset.Icc 1 (m - 1), |(w j : ℚ) / j| := by
            gcongr
            · rw [abs_of_nonneg (by positivity)]
            · exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (1 : ℚ) / m + ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℚ) / j := by
            gcongr with j hj
            rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ j)]
            gcongr
            have := hw j hj
            rcases this with h | h | h <;> simp [h]
        _ = ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := by
            have hsub : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hm.1; omega
            have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; have := hm.1; omega
            rw [hsub, Finset.sum_insert hnot]
    have hden_le : (q.den : ℚ) ≤ (Nat.lcmUpto m : ℚ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos m) hden_dvd
    have hq_num : ((|q.num| : ℤ) : ℚ) = |q| * q.den := by
      have : |q| * (q.den : ℚ) = |q * q.den| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)]
      rw [this, Rat.mul_den_eq_num, Int.cast_abs]
    rw [hq_num, gVal_cast_eq]
    calc |q| * (q.den : ℚ) ≤ (∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j) * Nat.lcmUpto m :=
          mul_le_mul hq_abs hden_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (Nat.lcmUpto m : ℚ) * ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j := mul_comm _ _
  have : (p : ℚ) ≤ (gVal m : ℚ) := (by exact_mod_cast hle_p : (p : ℚ) ≤ ((|q.num| : ℤ) : ℚ)).trans hnum_le
  have : p ≤ gVal m := by exact_mod_cast this
  omega

/-- BGMS25 Lemma 2C: If `m ∈ U`, `p` is compatible with `m`, and `r ≥ 1`, then `m * p ^ r ∈ U`. -/
lemma mul_prime_pow_mem_U {m p r : ℕ} (hm : inU m) (hc : compatible p m) (hr : 1 ≤ r) :
    inU (m * p ^ r) := by
  have hp : p.Prime := hc.1
  have hm_pos : 1 ≤ m := hm.1
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  refine ⟨Nat.mul_pos hm_pos hpr_pos |> Nat.succ_le_of_lt, fun w hw heq => ?_⟩
  set N := m * p ^ r
  -- Split Icc 1 (N - 1) into multiples of p^r and non-multiples of p^r
  let S_mul := (Finset.Icc 1 (N - 1)).filter (fun n => p ^ r ∣ n)
  let S_non := (Finset.Icc 1 (N - 1)).filter (fun n => ¬ p ^ r ∣ n)
  have hsplit : ∑ n ∈ Finset.Icc 1 (N - 1), (w n : ℚ) / n =
      (∑ n ∈ S_mul, (w n : ℚ) / n) + (∑ n ∈ S_non, (w n : ℚ) / n) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  let w' : ℕ → ℤ := fun j => w (p ^ r * j)
  have hw'_mem : ∀ j ∈ Finset.Icc 1 (m - 1), w' j = -1 ∨ w' j = 0 ∨ w' j = 1 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply hw
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hpr_pos hj'.1 |> Nat.succ_le_of_lt, ?_⟩
    have : p ^ r * j ≤ p ^ r * (m - 1) := Nat.mul_le_mul_left _ hj'.2
    have hlt : p ^ r * (m - 1) < p ^ r * m := Nat.mul_lt_mul_of_pos_left (by omega) hpr_pos
    have : p ^ r * m = N := mul_comm _ _
    omega
  have hSmul : ∑ n ∈ S_mul, (w n : ℚ) / n =
      (1 : ℚ) / (p ^ r : ℕ) * ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun j _ => p ^ r * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hpr_pos hj'.1 |> Nat.succ_le_of_lt
      · have hlt : p ^ r * j < p ^ r * m := Nat.mul_lt_mul_of_pos_left (by omega) hpr_pos
        rw [mul_comm (p ^ r) m] at hlt; omega
    · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hpr_pos h
    · intro n hn
      obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
      have hnI' := Finset.mem_Icc.mp hnI
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk; push Not at hk; interval_cases k; simp at hnI'
      · have : p ^ r * k < p ^ r * m := by rw [mul_comm (p ^ r) m]; omega
        have : k < m := Nat.lt_of_mul_lt_mul_left this
        omega
    · intro j _; simp only [w', Nat.cast_mul]; ring
  set q : ℚ := (1 : ℚ) / m - ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j
  have hSnon_eq : (p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = (q.num : ℚ) := by
    have hq_rel : (p ^ r : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = q := by
      have : ∑ n ∈ S_non, (w n : ℚ) / n =
          (1 : ℚ) / (N : ℚ) - (1 : ℚ) / (p ^ r : ℚ) * ∑ j ∈ Finset.Icc 1 (m - 1), (w' j : ℚ) / j := by
        rw [hsplit, hSmul] at heq; push_cast at heq ⊢; linarith
      rw [this, mul_sub]
      have hpr0 : (p ^ r : ℚ) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
      congr 1
      · simp only [N, Nat.cast_mul, Nat.cast_pow]; field_simp
      · field_simp
    calc (p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n
        = (q.den : ℚ) * ((p ^ r : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n) := by ring
      _ = (q.den : ℚ) * q := by rw [hq_rel]
      _ = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
  -- Show p ∣ q.num by clearing denominators of S_non using L = lcm of S_non
  let L : ℕ := S_non.lcm id
  have hL_ne : L ≠ 0 := by
    intro h0
    have := (Finset.lcm_eq_zero_iff).mp h0
    obtain ⟨n, hn, hn0⟩ := this
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    simp only [id] at hn0; omega
  have hpadic_lt : ∀ n ∈ S_non, n.factorization p < r := by
    intro n hn
    obtain ⟨hnI, hndvd⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    by_contra hge
    push Not at hge
    apply hndvd
    exact (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd n p)
  have hL_fac : L.factorization p < r := by
    have hdvd_M : L ∣ (S_non.prod fun n => n / p ^ n.factorization p) * p ^ (r - 1) := by
      refine Finset.lcm_dvd fun n hn => ?_
      have hn_lt := hpadic_lt n hn
      have hn_eq : n = n / p ^ n.factorization p * p ^ n.factorization p :=
        (Nat.div_mul_cancel (Nat.ordProj_dvd n p)).symm
      conv_lhs => rw [hn_eq]
      exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem _ hn) (Nat.pow_dvd_pow p (by omega))
    have hcop_prod : ¬ p ∣ S_non.prod (fun n => n / p ^ n.factorization p) := by
      have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, ¬ p ∣ n / p ^ n.factorization p) →
          ¬ p ∣ s.prod (fun n => n / p ^ n.factorization p) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simpa using hp.not_dvd_one
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          intro hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact hs a (Finset.mem_cons_self _ _) h1
          · exact ih (fun n hn => hs n (Finset.mem_cons_of_mem hn)) h2
      refine hgen S_non fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      exact Nat.not_dvd_ordCompl hp hn0
    have hndvd_M : ¬ p ^ r ∣ (S_non.prod fun n => n / p ^ n.factorization p) * p ^ (r - 1) := by
      intro hd
      have heq_pr : p ^ r = p * p ^ (r - 1) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hr]
      rw [heq_pr] at hd
      have hpr1 : 0 < p ^ (r - 1) := pow_pos hp.pos _
      exact hcop_prod ((Nat.mul_dvd_mul_iff_right hpr1).mp hd)
    have hndvd_L : ¬ p ^ r ∣ L := fun h => hndvd_M (h.trans hdvd_M)
    by_contra hge
    push Not at hge
    exact hndvd_L ((hp.pow_dvd_iff_le_factorization hL_ne).mpr hge)
  let A : ℤ := ∑ n ∈ S_non, w n * (L / n : ℕ)
  have hL_sum : (L : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n = (A : ℚ) := by
    simp only [A, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hndvd : n ∣ L := Finset.dvd_lcm hn
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
    rw [Nat.cast_div hndvd hn0]; ring
  have hint_eq : (p ^ r : ℤ) * (q.den : ℤ) * A = q.num * (L : ℤ) := by
    have : ((p ^ r : ℚ) * (q.den : ℚ) * (A : ℚ)) = (q.num : ℚ) * (L : ℚ) := by
      calc (p ^ r : ℚ) * (q.den : ℚ) * (A : ℚ)
          = (L : ℚ) * ((p ^ r : ℚ) * (q.den : ℚ) * ∑ n ∈ S_non, (w n : ℚ) / n) := by
              rw [← hL_sum]; ring
        _ = (L : ℚ) * q.num := by rw [hSnon_eq]
        _ = q.num * L := mul_comm _ _
    exact_mod_cast this
  -- Factor out p^(L.factorization p) from both sides; since v_p(L) < r, p ∣ q.num!
  set e := L.factorization p
  have he_dvd : p ^ e ∣ L := Nat.ordProj_dvd L p
  obtain ⟨L', hL'⟩ := he_dvd
  have hp_ndvd_L' : ¬ p ∣ L' := by
    intro ⟨t, ht⟩
    have : p ^ (e + 1) ∣ L := ⟨t, by rw [hL', ht]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization hL_ne).mp this
    omega
  have hr_eq : p ^ r = p ^ e * p ^ (r - e) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hpe_ne : (p ^ e : ℤ) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hcancel : (p ^ (r - e) : ℤ) * (q.den : ℤ) * A = q.num * (L' : ℤ) := by
    apply mul_left_cancel₀ hpe_ne
    calc (p ^ e : ℤ) * ((p ^ (r - e) : ℤ) * (q.den : ℤ) * A)
        = (p ^ r : ℤ) * (q.den : ℤ) * A := by
            have : (p ^ r : ℤ) = (p ^ e : ℤ) * (p ^ (r - e) : ℤ) := by exact_mod_cast hr_eq
            rw [this]; ring
      _ = q.num * (L : ℤ) := hint_eq
      _ = (p ^ e : ℤ) * (q.num * (L' : ℤ)) := by
            have : (L : ℤ) = (p ^ e : ℤ) * (L' : ℤ) := by exact_mod_cast hL'
            rw [this]; ring
  have hp_dvd_mul : (p : ℤ) ∣ q.num * (L' : ℤ) := by
    rw [← hcancel]
    have h1 : (p : ℤ) ∣ (p ^ (r - e) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : r - e ≠ 0)
    exact (h1.mul_right _).mul_right _
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_num : (p : ℤ) ∣ q.num :=
    (hp_prime_int.dvd_or_dvd hp_dvd_mul).resolve_right (by exact_mod_cast hp_ndvd_L')
  exact hc.2 w' hw'_mem hp_dvd_num

lemma mul_prime_pow_mem_U_of_gt {m p r : ℕ} (hm : inU m) (hp : p.Prime)
    (hgt : gVal m < p) (hr : 1 ≤ r) : inU (m * p ^ r) :=
  mul_prime_pow_mem_U hm (compatible_of_gt_gVal hp hm hgt) hr

lemma prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) : inU (p ^ r) := by
  simpa using mul_prime_pow_mem_U_of_gt one_mem_U hp (by rw [gVal_one]; exact hp.one_lt) hr

lemma two_mem_U : inU 2 := by simpa using prime_pow_mem_U Nat.prime_two (r := 1) le_rfl
lemma three_mem_U : inU 3 := by simpa using prime_pow_mem_U Nat.prime_three (r := 1) le_rfl
lemma four_mem_U : inU 4 := by
  have := prime_pow_mem_U Nat.prime_two (r := 2) (by omega); norm_num at this; exact this
lemma five_mem_U : inU 5 := by simpa using prime_pow_mem_U (by norm_num : Nat.Prime 5) (r := 1) le_rfl

lemma two_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 3 < p) (hr : 1 ≤ r) :
    inU (2 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt two_mem_U hp (by rw [gVal_two]; exact hgt) hr

lemma three_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 11 < p) (hr : 1 ≤ r) :
    inU (3 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt three_mem_U hp (by rw [gVal_three]; exact hgt) hr

lemma four_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 25 < p) (hr : 1 ≤ r) :
    inU (4 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt four_mem_U hp (by rw [gVal_four]; exact hgt) hr

lemma five_mul_prime_pow_mem_U {p r : ℕ} (hp : p.Prime) (hgt : 137 < p) (hr : 1 ≤ r) :
    inU (5 * p ^ r) :=
  mul_prime_pow_mem_U_of_gt five_mem_U hp (by rw [gVal_five]; exact hgt) hr

lemma compatible_23_4 : compatible 23 4 := by
  refine ⟨by norm_num, fun w hw hdvd => ?_⟩
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  have hsum : ∑ j ∈ Finset.Icc 1 3, (w j : ℚ) / j =
      (w 1 : ℚ) / 1 + (w 2 : ℚ) / 2 + (w 3 : ℚ) / 3 := by
    have : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [this]; norm_num [Finset.sum_insert, add_assoc]
  rw [show (4 - 1 : ℕ) = 3 by rfl, hsum] at hdvd
  set q : ℚ := (1 : ℚ) / 4 - ((w 1 : ℚ) / 1 + (w 2 : ℚ) / 2 + (w 3 : ℚ) / 3)
  have h12 : (12 : ℚ) * q = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) := by
    dsimp [q]; push_cast; ring
  have hmul_num : (12 : ℤ) * q.num = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3) * (q.den : ℤ) := by
    have : (12 : ℚ) * q.num = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) * (q.den : ℚ) := by
      calc (12 : ℚ) * q.num = 12 * (q * q.den) := by rw [Rat.mul_den_eq_num]
        _ = (12 * q) * q.den := by ring
        _ = (3 - 12 * w 1 - 6 * w 2 - 4 * w 3 : ℤ) * q.den := by rw [h12]
    exact_mod_cast this
  have h23_int : (23 : ℤ) ∣ (3 - 12 * w 1 - 6 * w 2 - 4 * w 3) * (q.den : ℤ) := by
    rw [← hmul_num]; exact hdvd.mul_left 12
  have hden_dvd12 : (q.den : ℕ) ∣ 12 := by
    have hcop : IsCoprime (q.den : ℤ) q.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using q.reduced.symm)
    have : (q.den : ℤ) ∣ (12 : ℤ) * q.num := ⟨3 - 12 * w 1 - 6 * w 2 - 4 * w 3, by linarith⟩
    exact_mod_cast hcop.dvd_of_dvd_mul_right this
  have h23_ndvd_den : ¬ (23 : ℤ) ∣ (q.den : ℤ) := by
    intro h
    have : 23 ∣ 12 := (by exact_mod_cast h : 23 ∣ q.den).trans hden_dvd12
    omega
  have hp23 : Prime (23 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h23_dvd_expr : (23 : ℤ) ∣ 3 - 12 * w 1 - 6 * w 2 - 4 * w 3 :=
    (hp23.dvd_or_dvd h23_int).resolve_right h23_ndvd_den
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    simp [h1, h2, h3] at h23_dvd_expr

lemma n92_mem_U : inU 92 := by
  have := mul_prime_pow_mem_U four_mem_U compatible_23_4 (r := 1) le_rfl
  norm_num at this; exact this

/-- The exact 58-element set `U(100)` from BGMS25 Lemma 4C. -/
def U100List : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 22, 23, 25, 26, 27, 29,
   31, 32, 34, 37, 38, 39, 41, 43, 46, 47, 49, 50, 51, 53, 57, 58, 59, 61, 62,
   64, 67, 69, 71, 73, 74, 79, 81, 82, 83, 86, 87, 89, 92, 93, 94, 97, 98]

lemma U100List_nodup : U100List.Nodup := by decide
lemma U100List_length : U100List.length = 58 := by decide

lemma U100List_subset_U : ∀ n ∈ U100List, inU n := by
  intro n hn
  have hmem : ∀ x ∈ U100List, x = 1 ∨ x = 92 ∨
      (∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ x = p ^ r ∧ p ≤ 97 ∧ r ≤ 6) ∨
      (∃ p r : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ r ∧ x = 2 * p ^ r ∧ p ≤ 47 ∧ r ≤ 2) ∨
      (∃ p : ℕ, p.Prime ∧ 11 < p ∧ x = 3 * p ∧ p ≤ 31) := by
    intro x hx
    simp only [U100List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨2, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨5, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨7, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 3, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨11, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨13, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 4, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨17, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨19, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨11, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨23, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨5, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨13, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 3, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨29, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨31, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 5, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨17, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨37, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨19, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨13, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨41, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨43, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨23, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨47, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨7, 2, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, 2, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨17, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨53, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨29, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨59, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨61, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨31, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨2, 6, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨67, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨23, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨71, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨73, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨37, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨79, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨3, 4, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨41, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨83, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨43, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨29, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨89, 1, by norm_num⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨31, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨47, 1, by norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨97, 1, by norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, 2, by norm_num⟩)))
  rcases hmem n hn with rfl | rfl | ⟨p, r, hp, hr, rfl, _, _⟩ |
      ⟨p, r, hp, hgt, hr, rfl, _, _⟩ | ⟨p, hp, hgt, rfl, _⟩
  · exact one_mem_U
  · exact n92_mem_U
  · exact prime_pow_mem_U hp hr
  · exact two_mul_prime_pow_mem_U hp hgt hr
  · simpa using three_mul_prime_pow_mem_U hp hgt (r := 1) le_rfl

lemma U100_count_le_UCard (x : ℝ) :
    (U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))).length ≤ UCard x := by
  classical
  set L := U100List.filter (fun (m : ℕ) => decide ((m : ℝ) ≤ x))
  have h1 : L.toFinset ⊆ UFin x := by
    intro m hm
    rw [List.mem_toFinset, List.mem_filter] at hm
    have hle : (m : ℝ) ≤ x := of_decide_eq_true hm.2
    have hU := U100List_subset_U m hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU.1, Nat.le_floor hle⟩, hU⟩
  have hnd : L.Nodup := U100List_nodup.filter _
  calc L.length
      = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ #(UFin x) := Finset.card_le_card h1

end Erdos320Proofs
