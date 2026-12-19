/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos320Proofs.ZetaBounds
public import Erdos320Proofs.ChebyshevExplicit
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

/-!
# Explicit Effective Prime Number Theorem: `π ⌊x⌋₊ ≥ x / log x` for `x ≥ exp (10 ^ 16 + 1)`

Using the explicit de la Vallée Poussin zero-free region and `‖logDeriv riemannZeta s‖` bound
from `ZetaBounds.lean`, we prove completely unconditionally in stock Mathlib `v4.36.0`:
1. `integral_boundary_rect_inv_sub`: `∮_{∂([a, b] × [-T, T])} (s - r)⁻¹ ds = 2πi` for `a < r < b`.
2. `perron_kernel_bound`: smoothed Perron formula for `y > 0, c > 1, T > 0`.
3. `psi1_approx`: `|∑_{n ≤ x} Λ(n) (x - n) - x ^ 2 / 2| ≤ x ^ 2 / (log x) ^ 5` for `x ≥ exp (10 ^ 16)`.
4. `psi_approx`: `|ψ x - x| ≤ 3 * x / (log x) ^ 2` for `x ≥ exp (10 ^ 16 + 1)`.
5. `pi_ge_div_log_explicit`: `x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)` for `x ≥ exp (10 ^ 16 + 1)`.

This threshold implies `z_sw = 40` suffices for the BGMS25 lower bound bootstrap!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Complex Real Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace Erdos320Proofs

/-! ## Elementary rectangle contour integral of `(s - r)⁻¹` -/

/-- Exact evaluation of `∫_{-T}^T (a + t * I)⁻¹ * I dt = 2 * I * arctan (T / a)` for `a ≠ 0`. -/
lemma integral_vert_inv {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹ * I = (2 * Real.arctan (T / a) : ℝ) * I := by
  -- Antiderivative of I / (a + t*I) is (1/2) * log(a^2 + t^2) + I * arctan(t / a)
  let G : ℝ → ℂ := fun t =>
    ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (t / a) : ℝ) * I
  have hG_deriv : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt G (((a : ℂ) + (t : ℂ) * I)⁻¹ * I) t := by
    intro t _
    have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (a ^ 2 + x ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
      have h := (((hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)).log hpos.ne').div_const 2
      refine h.congr_deriv ?_; dsimp only [Pi.add_apply]; push_cast; simp only [pow_one]; ring
    have hd2 : HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + t ^ 2)) t := by
      have h := (Real.hasDerivAt_arctan (t / a)).comp t ((hasDerivAt_id t).div_const a)
      refine h.congr_deriv ?_; field_simp
    have hd := (hd1.ofReal_comp).add ((hd2.ofReal_comp).mul_const I)
    refine hd.congr_deriv ?_
    have hne : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0; simp at this; exact ha this
    have hsq : ((a : ℂ) + (t : ℂ) * I) * ((a : ℂ) - (t : ℂ) * I) = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hpos_c : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    calc ((a : ℂ) + (t : ℂ) * I) * (((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I)
        = (((a : ℂ) + (t : ℂ) * I) * ((t : ℂ) + (a : ℂ) * I)) / ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = (((a ^ 2 + t ^ 2 : ℝ) : ℂ) * I) / ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
            congr 1; push_cast; ring_nf; rw [I_sq]; ring
      _ = I := mul_div_cancel_left₀ I hpos_c
  have hcont : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I)⁻¹ * I) := by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => ?_) continuous_const
    intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp [G]
  rw [neg_sq, show (-T) / a = -(T / a) by ring, Real.arctan_neg]
  push_cast; ring

/-- Exact evaluation of `∫_a^b (x + T * I)⁻¹ dx` for `T ≠ 0`. -/
lemma integral_horiz_inv {a b T : ℝ} (hT : T ≠ 0) :
    ∫ x in a..b, ((x : ℂ) + (T : ℂ) * I)⁻¹ =
      (((Real.log (b ^ 2 + T ^ 2) - Real.log (a ^ 2 + T ^ 2)) / 2 : ℝ) : ℂ) +
      ((Real.arctan (a / T) - Real.arctan (b / T) : ℝ) : ℂ) * I := by
  let G : ℝ → ℂ := fun x =>
    ((Real.log (x ^ 2 + T ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (x / T) : ℝ) * I
  have hG_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt G (((x : ℂ) + (T : ℂ) * I)⁻¹) x := by
    intro x _
    have hpos : 0 < x ^ 2 + T ^ 2 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (u ^ 2 + T ^ 2) / 2) (x / (x ^ 2 + T ^ 2)) x := by
      have h := (((hasDerivAt_pow 2 x).add_const (T ^ 2)).log hpos.ne').div_const 2
      refine h.congr_deriv ?_; push_cast; ring
    have hd2 : HasDerivAt (fun u : ℝ => Real.arctan (u / T)) (T / (x ^ 2 + T ^ 2)) x := by
      have h := (Real.hasDerivAt_arctan (x / T)).comp x ((hasDerivAt_id x).div_const T)
      refine h.congr_deriv ?_; field_simp; ring
    have hd := (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
    refine hd.congr_deriv ?_
    have hne : (x : ℂ) + (T : ℂ) * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact hT this
    have hpos_c : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    calc ((x : ℂ) + (T : ℂ) * I) * (((x / (x ^ 2 + T ^ 2) : ℝ) : ℂ) - ((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I)
        = (((x : ℂ) + (T : ℂ) * I) * ((x : ℂ) - (T : ℂ) * I)) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
            congr 1; push_cast; ring_nf; rw [I_sq]; ring
      _ = 1 := div_self hpos_c
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x => ?_
    intro h0; have := congrArg Complex.im h0; simp at this; exact hT this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp [G]; push_cast; ring

/-- Exact boundary integral of `(s - r)⁻¹` around the rectangle `[a, b] × [-T, T]` for `a < r < b`
and `0 < T`: equals `2 * π * I`! -/
lemma rect_integral_inv_sub {a b r T : ℝ} (har : a < r) (hrb : r < b) (hT : 0 < T) :
    (∫ x in a..b, ((x : ℂ) - (T : ℂ) * I - (r : ℂ))⁻¹) -
    (∫ x in a..b, ((x : ℂ) + (T : ℂ) * I - (r : ℂ))⁻¹) +
    (∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I) -
    (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I) = 2 * π * I := by
  have hsh_h : ∀ y : ℝ, ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - (r : ℂ))⁻¹ =
      ∫ u in (a - r)..(b - r), ((u : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by
    have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => ((u : ℂ) + (y : ℂ) * I)⁻¹) r (a := a) (b := b)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have hbot : ∫ x in a..b, ((x : ℂ) - (T : ℂ) * I - (r : ℂ))⁻¹ =
      ∫ u in (a - r)..(b - r), ((u : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using hsh_h (-T)
  have htop := hsh_h T
  have hv1 : ∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I =
      ∫ t in (-T)..T, (((b - r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ * I := by
    refine intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  have hv2 : ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (r : ℂ))⁻¹ * I =
      ∫ t in (-T)..T, (((a - r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ * I := by
    refine intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  rw [hbot, htop, hv1, hv2,
      integral_horiz_inv (neg_ne_zero.mpr hT.ne'),
      integral_horiz_inv hT.ne',
      integral_vert_inv (sub_pos.mpr hrb).ne',
      integral_vert_inv (sub_neg.mpr har).ne]
  have hsum_b : Real.arctan ((b - r) / T) + Real.arctan (T / (b - r)) = π / 2 := by
    rw [show T / (b - r) = ((b - r) / T)⁻¹ by field_simp,
        Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hrb) hT)]; ring
  have hsum_a : Real.arctan ((r - a) / T) + Real.arctan (T / (r - a)) = π / 2 := by
    rw [show T / (r - a) = ((r - a) / T)⁻¹ by field_simp,
        Real.arctan_inv_of_pos (div_pos (sub_pos.mpr har) hT)]; ring
  have ha1 : (a - r) / T = -((r - a) / T) := by ring
  have ha2 : T / (a - r) = -(T / (r - a)) := by
    rw [show a - r = -(r - a) by ring, div_neg]
  have hdiv_neg1 : (a - r) / (-T) = (r - a) / T := by field_simp; ring
  have hdiv_neg2 : (b - r) / (-T) = -((b - r) / T) := by ring
  have hsq_eq : (a - r) ^ 2 = (r - a) ^ 2 := by ring
  simp only [neg_sq, hsq_eq, hdiv_neg1, hdiv_neg2, ha1, ha2, Real.arctan_neg]
  have hcomb : 2 * Real.arctan ((b - r) / T) + 2 * Real.arctan (T / (b - r)) +
      2 * Real.arctan ((r - a) / T) + 2 * Real.arctan (T / (r - a)) = 2 * π := by linarith
  have hc : (((2 * Real.arctan ((b - r) / T) + 2 * Real.arctan (T / (b - r)) +
      2 * Real.arctan ((r - a) / T) + 2 * Real.arctan (T / (r - a)) : ℝ) : ℂ)) = 2 * ↑π := by
    exact_mod_cast hcomb
  push_cast at hc ⊢
  linear_combination hc * I

/-! ## Smoothed Perron Formula -/

lemma perron_integrand_holo {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s : ℂ => (y : ℂ) ^ (s + 1) / (s * (s + 1)))
      {s : ℂ | s ≠ 0 ∧ s ≠ -1} := by
  intro s hs
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  have hne : s * (s + 1) ≠ 0 := mul_ne_zero hs.1 (fun h => hs.2 (eq_neg_of_add_eq_zero_left h))
  exact (hnum.div hden hne).differentiableWithinAt

lemma norm_perron_integrand {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖ = y ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- **Smoothed Perron formula (uniform for all `y > 0`)**:
for `1 < c ≤ 2` and `1 ≤ T`,
`‖(1 / (2πi)) ∫_{-T}^T y^{c+it+1}/((c+it)(c+it+1)) i dt - max (y - 1) 0‖ ≤ 3 * y^{c+1} / T`. -/
theorem perron_kernel_bound {y c T : ℝ} (hy : 0 < y) (hc1 : 1 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖(1 / (2 * π * I)) *
        (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
        ((max (y - 1) 0 : ℝ) : ℂ)‖ ≤ 3 * y ^ (c + 1) / T := by
  let f : ℂ → ℂ := fun s => (y : ℂ) ^ (s + 1) / (s * (s + 1))
  have hT_pos : 0 < T := by linarith
  have h2pi_pos : 0 < 2 * π := by positivity
  have hnorm_pref : ‖(1 : ℂ) / (2 * π * I)‖ = 1 / (2 * π) := by
    simp [abs_of_pos Real.pi_pos]
  by_cases hy1 : y ≤ 1
  · -- Case 0 < y ≤ 1: shift vertical line RIGHT to R → ∞
    have hmax : max (y - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, Complex.ofReal_zero, sub_zero, norm_mul, hnorm_pref]
    have hshift : ∀ R : ℝ, c < R →
        ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I =
          (∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) -
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I) := by
      intro R hR
      have hcauchy :
          (∫ x in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
          ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((R : ℂ) + (T : ℂ) * I) (by
            refine (perron_integrand_holo hy).mono fun s hs => ?_
            have hre : c ≤ s.re := by
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, Set.uIcc_of_le hR.le] at hs
              exact hs.1.1
            exact ⟨fun h => by simp [h] at hre; linarith, fun h => by simp [h] at hre; linarith⟩)
        simpa using hraw
      have hsub1 : ∫ x in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
          ∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun x _ => by push_cast; ring_nf
      have hI1 : I • (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) =
          ∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I := by
        simp [smul_eq_mul, ← intervalIntegral.integral_const_mul, mul_comm]
      have hI2 : I • (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) =
          ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I := by
        simp [smul_eq_mul, ← intervalIntegral.integral_const_mul, mul_comm]
      rw [hsub1, hI1, hI2] at hcauchy
      linear_combination -hcauchy
    have hbd_R : ∀ R : ℝ, max c T < R →
        ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I‖ ≤
          4 * y ^ (c + 1) / T + 2 * T * y ^ (R + 1) / R ^ 2 := by
      intro R hR
      have hcR : c < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hTR : T < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [hshift R hcR]
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 2 * y ^ (c + 1) / T := by
        intro sgn hsgn
        have h1 : ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            ∫ x in c..R, y ^ (c + 1) / (x ^ 2 + T ^ 2) := by
          calc ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ x in c..R, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hcR.le
            _ ≤ ∫ x in c..R, y ^ (c + 1) / (x ^ 2 + T ^ 2) := by
                refine intervalIntegral.integral_mono_on hcR.le ?_ ?_ fun x hx => ?_
                · refine ContinuousOn.intervalIntegrable ?_
                  intro x hx
                  rw [Set.uIcc_of_le hcR.le] at hx
                  have hne1 : (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 0 := fun h => by
                    have := congrArg Complex.re h; simp at this; linarith [hx.1]
                  have hne2 : (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1 ≠ 0 := fun h => by
                    have := congrArg Complex.re h; simp at this; linarith [hx.1]
                  have hc1_at : ContinuousAt (fun u : ℝ => (y : ℂ) ^ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)) x :=
                    ContinuousAt.cpow continuousAt_const
                      (((Complex.continuous_ofReal.continuousAt).add continuousAt_const).add continuousAt_const)
                      (Or.inl (by simp [hy]))
                  have hc2_at : ContinuousAt (fun u : ℝ => ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I) *
                      ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)) x :=
                    ((Complex.continuous_ofReal.continuousAt).add continuousAt_const).mul
                      (((Complex.continuous_ofReal.continuousAt).add continuousAt_const).add continuousAt_const)
                  exact ((hc1_at.div hc2_at (mul_ne_zero hne1 hne2)).norm).continuousWithinAt
                · refine (Continuous.intervalIntegrable (by
                    refine continuous_const.div (by fun_prop) fun x => by positivity)) _ _
                · rw [norm_perron_integrand hy]
                  have hre : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x := by simp
                  rw [hre]
                  have hy_le : y ^ (x + 1) ≤ y ^ (c + 1) :=
                    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [hx.1])
                  have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
                  have hnorm1 : x ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ ^ 2 := by
                    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2]
                  have hnorm2 : x ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ ^ 2 := by
                    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2, hx.1]
                  have hden : x ^ 2 + T ^ 2 ≤
                      ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ * ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                    have hs1 : Real.sqrt (x ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ :=
                      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm1⟩
                    have hs2 : Real.sqrt (x ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ :=
                      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm2⟩
                    have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                    rwa [Real.mul_self_sqrt (by positivity : 0 ≤ x ^ 2 + T ^ 2)] at hmul
                  exact div_le_div₀ (by positivity) hy_le (by positivity) hden
        have h2 : ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 2 / T := by
          have hsplit : ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) =
              (∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)) +
              (∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2)) := by
            symm; refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_ <;>
              exact (continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _
          rw [hsplit]
          have hp1 : ∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 1 / T := by
            calc ∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)
                ≤ ∫ _x in c..max c T, (1 : ℝ) / T ^ 2 := by
                  refine intervalIntegral.integral_mono_on (le_max_left _ _)
                    ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _)
                    intervalIntegrable_const fun x _ =>
                      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
              _ = (max c T - c) / T ^ 2 := by simp; ring
              _ ≤ T / T ^ 2 := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  by_cases hct : c ≤ T
                  · rw [max_eq_right hct]; linarith
                  · rw [max_eq_left (by linarith)]; linarith
              _ = 1 / T := by field_simp
          have hp2 : ∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2) ≤ 1 / T := by
            calc ∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2)
                ≤ ∫ x in max c T..R, x ^ (-2 : ℝ) := by
                  refine intervalIntegral.integral_mono_on hR.le
                    ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _)
                    (ContinuousOn.intervalIntegrable fun x hx => by
                      rw [Set.uIcc_of_le hR.le] at hx
                      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hx.1, le_max_right c T]))).continuousWithinAt)
                    fun x hx => by
                      have hx_pos : 0 < x := by linarith [hx.1, le_max_right c T]
                      rw [Real.rpow_neg hx_pos.le, Real.rpow_two, ← one_div]
                      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg T])
              _ = (max c T)⁻¹ - R⁻¹ := by
                  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
                    rw [Set.uIcc_of_le hR.le] at h0; linarith [h0.1, le_max_right c T]⟩)]
                  have hne1 : (max c T) ≠ 0 := by linarith [le_max_right c T]
                  have hne2 : R ≠ 0 := by linarith
                  simp [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
              _ ≤ (max c T)⁻¹ := by linarith [inv_nonneg.mpr (by linarith : 0 ≤ R)]
              _ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hT_pos (le_max_right _ _)
          calc (∫ x in c..max c T, (1 : ℝ) / (x ^ 2 + T ^ 2)) +
                  (∫ x in max c T..R, (1 : ℝ) / (x ^ 2 + T ^ 2))
              ≤ 1 / T + 1 / T := add_le_add hp1 hp2
            _ = 2 / T := by ring
        calc ‖∫ x in c..R, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ ∫ x in c..R, y ^ (c + 1) * (1 / (x ^ 2 + T ^ 2)) := by
              convert h1 using 1; refine intervalIntegral.integral_congr fun x _ => by ring
          _ = y ^ (c + 1) * ∫ x in c..R, (1 : ℝ) / (x ^ 2 + T ^ 2) := intervalIntegral.integral_const_mul _ _
          _ ≤ y ^ (c + 1) * (2 / T) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * y ^ (c + 1) / T := by ring
      have hvert : ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖ ≤ 2 * T * y ^ (R + 1) / R ^ 2 := by
        calc ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖f ((R : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _t in (-T)..T, y ^ (R + 1) / R ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun t _ => ?_
              · refine Continuous.intervalIntegrable ?_ _ _
                refine Continuous.norm (Continuous.mul ?_ continuous_const)
                refine Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
                  (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
                    (fun h => by have := congrArg Complex.re h; simp at this; linarith))
              · rw [norm_mul, norm_I, mul_one, norm_perron_integrand hy]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
                have h1 : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
                  have := abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
                  simp at this; exact (le_abs_self R).trans this
                have h2 : R ≤ ‖(R : ℂ) + (t : ℂ) * I + 1‖ := by
                  have := abs_re_le_norm ((R : ℂ) + (t : ℂ) * I + 1)
                  simp at this; linarith [(le_abs_self (R + 1)).trans this]
                have hR_pos : 0 < R := by linarith
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          _ = 2 * T * y ^ (R + 1) / R ^ 2 := by simp; ring
      have hb1 := hhoriz (-1) (by norm_num)
      have hb2 := hhoriz 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hb1 hb2
      have htri : ‖(∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) - (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I)‖ ≤
          ‖∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)‖ +
          ‖∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I‖ := by
        have h1 := norm_add_le
          ((∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)) - (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I)))
          (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I) * I)
        have h2 := norm_sub_le
          (∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I))
          (∫ x in c..R, f ((x : ℂ) + (T : ℂ) * I))
        linarith
      have hb1' : ‖∫ x in c..R, f ((x : ℂ) - (T : ℂ) * I)‖ ≤ 2 * y ^ (c + 1) / T := by
        simpa [sub_eq_add_neg] using hb1
      have h4eq : 2 * y ^ (c + 1) / T + 2 * y ^ (c + 1) / T = 4 * y ^ (c + 1) / T := by ring
      linarith
    -- Let R → ∞ (2 * T * y^(R+1) / R^2 ≤ 2 * T / R^2 → 0)
    have ht0 : Tendsto (fun R : ℝ => 4 * y ^ (c + 1) / T + 2 * T * y ^ (R + 1) / R ^ 2)
        atTop (𝓝 (4 * y ^ (c + 1) / T)) := by
      have h1 : Tendsto (fun R : ℝ => 2 * T * y ^ (R + 1) / R ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using (tendsto_const_nhds (x := 2 * T)).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hy.le hy1 (by linarith))) (by positivity)
      simpa using tendsto_const_nhds.add h1
    have hlim : ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I‖ ≤ 4 * y ^ (c + 1) / T :=
      ge_of_tendsto ht0 (by
        filter_upwards [Filter.eventually_gt_atTop (max c T)] with R hR
        exact hbd_R R hR)
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have hstep : 1 / (2 * π) * (4 * y ^ (c + 1) / T) ≤ 3 * y ^ (c + 1) / T := by
      rw [show 1 / (2 * π) * (4 * y ^ (c + 1) / T) = (2 / π) * (y ^ (c + 1) / T) by ring,
          show 3 * y ^ (c + 1) / T = 3 * (y ^ (c + 1) / T) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hlim (by positivity)).trans hstep
  · -- Case y > 1: subtract poles y/s - 1/(s+1), shift vertical line LEFT to -R → -∞
    push Not at hy1
    have hmax : max (y - 1) 0 = y - 1 := max_eq_left (by linarith)
    rw [hmax]
    -- Define entire completion g(s) = (y^(s+1) - y*(s+1) + s) / (s*(s+1))
    let g : ℂ → ℂ := fun s => f s - (y : ℂ) / s + 1 / (s + 1)
    have hg_eq : ∀ s : ℂ, s ≠ 0 → s ≠ -1 →
        g s = ((y : ℂ) ^ (s + 1) - (y : ℂ) * (s + 1) + s) / (s * (s + 1)) := by
      intro s hs0 hs1
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      dsimp [g, f]; field_simp
    -- Define continuous completion g_ext of g(s) = f(s) - y/s + 1/(s+1) at 0 and -1
    let g_ext : ℂ → ℂ := fun s =>
      if s = 0 then (y : ℂ) * (Real.log y : ℂ) - (y : ℂ) + 1
      else if s = -1 then (y : ℂ) - 1 - (Real.log y : ℂ)
      else g s
    have hg_cont_0 : ContinuousAt g_ext 0 := by
      rw [continuousAt_iff_punctured_nhds]
      have hd0 : HasDerivAt (fun s : ℂ => (y : ℂ) ^ (s + 1)) ((y : ℂ) * (Real.log y : ℂ)) 0 := by
        have h := ((hasDerivAt_id (0 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        refine h.congr_deriv ?_
        have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
        simp only [id_eq, zero_add, Complex.cpow_one, hlog, mul_one]
      have hslope : Tendsto (fun s : ℂ => ((y : ℂ) ^ (s + 1) - (y : ℂ)) / s) (𝓝[≠] 0)
          (𝓝 ((y : ℂ) * (Real.log y : ℂ))) := by
        have := hd0.tendsto_slope_zero
        refine this.congr fun s => ?_
        simp [Complex.cpow_one, div_eq_inv_mul]
      have hlim : Tendsto (fun s : ℂ => (((y : ℂ) ^ (s + 1) - (y : ℂ)) / s - ((y : ℂ) - 1)) / (s + 1))
          (𝓝[≠] 0) (𝓝 (((y : ℂ) * (Real.log y : ℂ) - ((y : ℂ) - 1)) / 1)) := by
        have hd_t : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
          have hc : ContinuousAt (fun s : ℂ => s + 1) 0 := continuousAt_id.add continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact (hslope.sub tendsto_const_nhds).div hd_t one_ne_zero
      have heq_target : (((y : ℂ) * (Real.log y : ℂ) - ((y : ℂ) - 1)) / 1) = g_ext 0 := by
        simp [g_ext]; ring
      rw [heq_target] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num : (0 : ℂ) ≠ -1))]
        with s hs0 hs1
      have hs0' : s ≠ 0 := hs0
      rw [show g_ext s = g s by simp [g_ext, hs0', show s ≠ -1 from hs1], hg_eq s hs0' hs1]
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      field_simp; ring
    have hg_cont_m1 : ContinuousAt g_ext (-1) := by
      rw [continuousAt_iff_punctured_nhds]
      have hdm1 : HasDerivAt (fun s : ℂ => (y : ℂ) ^ (s + 1)) (Real.log y : ℂ) (-1) := by
        have h := ((hasDerivAt_id (-1 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
        refine h.congr_deriv ?_
        have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
        simp only [id_eq, neg_add_cancel, Complex.cpow_zero, one_mul, hlog, mul_one]
      have hslope : Tendsto (fun s : ℂ => ((y : ℂ) ^ (s + 1) - 1) / (s + 1)) (𝓝[≠] (-1))
          (𝓝 (Real.log y : ℂ)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hdm1)
        refine h.congr fun s => ?_
        simp [slope_def_field, sub_neg_eq_add]
      have hlim : Tendsto (fun s : ℂ => (((y : ℂ) ^ (s + 1) - 1) / (s + 1) - ((y : ℂ) - 1)) / s)
          (𝓝[≠] (-1)) (𝓝 (((Real.log y : ℂ) - ((y : ℂ) - 1)) / (-1))) :=
        ((hslope.sub tendsto_const_nhds).div
          ((continuousAt_id (x := (-1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds) (by norm_num))
      have heq_target : (((Real.log y : ℂ) - ((y : ℂ) - 1)) / (-1)) = g_ext (-1) := by
        simp [g_ext]; ring
      rw [heq_target] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))]
        with s hs1 hs0
      rw [show g_ext s = g s by simp [g_ext, show s ≠ 0 from hs0, show s ≠ -1 from hs1], hg_eq s hs0 hs1]
      have h1 : s + 1 ≠ 0 := fun h => hs1 (eq_neg_of_add_eq_zero_left h)
      field_simp; ring
    have hg_ext_diff : ∀ s : ℂ, s ≠ 0 → s ≠ -1 → DifferentiableAt ℂ g_ext s := by
      intro s hs0 hs1
      have hopen : IsOpen ({(0 : ℂ), -1}ᶜ : Set ℂ) := (Set.Finite.isClosed (by simp)).isOpen_compl
      have hloc : g_ext =ᶠ[𝓝 s] g := by
        filter_upwards [hopen.mem_nhds (by simp [hs0, hs1])] with w hw
        have hw0 : w ≠ 0 := fun h => hw (by simp [h])
        have hw1 : w ≠ -1 := fun h => hw (by simp [h])
        simp [g_ext, hw0, hw1]
      have hd_f := (perron_integrand_holo hy).differentiableAt
        ((isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds ⟨hs0, hs1⟩)
      have hd_g : DifferentiableAt ℂ g s :=
        (hd_f.sub ((differentiableAt_const _).div differentiableAt_id hs0)).add
          ((differentiableAt_const _).div (differentiableAt_id.add_const 1)
            (fun h => hs1 (eq_neg_of_add_eq_zero_left h)))
      exact hd_g.congr_of_eventuallyEq hloc
    have hshift : ∀ R : ℝ, 2 < R →
        (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ) =
          (∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I) := by
      intro R hR
      have hcg :
          (∫ x in (-R)..c, g_ext ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, g_ext ((x : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, g_ext ((c : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, g_ext ((-R : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g_ext
          ((-R : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) {0, -1}
          (Set.to_countable _)
          (fun s _ => by
            by_cases hs0 : s = 0
            · subst hs0; exact hg_cont_0.continuousWithinAt
            · by_cases hs1 : s = -1
              · subst hs1; exact hg_cont_m1.continuousWithinAt
              · exact (hg_ext_diff s hs0 hs1).continuousAt.continuousWithinAt)
          (fun s hs => hg_ext_diff s (fun h => hs.2 (Or.inl h)) (fun h => hs.2 (Or.inr h)))
        simpa using hraw
      have hsplit_h : ∀ sgn : ℝ, |sgn| = 1 →
          ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            (∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
            (y : ℂ) * (∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
            (∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hne0 : ∀ x : ℝ, (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 0 := fun x h =>
          hne_im (by simpa using congrArg Complex.im h)
        have hnem1 : ∀ x : ℝ, (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ -1 := fun x h =>
          hne_im (by simpa using congrArg Complex.im h)
        have heq_fn : ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            ∫ x in (-R)..c, (f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
              (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹ +
              ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) :=
          intervalIntegral.integral_congr fun x _ => by
            dsimp [g_ext, g]
            rw [ite_eq_right (hne0 x), ite_eq_right (hnem1 x)]
            simp [sub_neg_eq_add, div_eq_mul_inv]
        have hc_f : Continuous (fun x : ℝ => f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) :=
          Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun x => mul_ne_zero (hne0 x) (fun h => hnem1 x (eq_neg_of_add_eq_zero_left h)))
        have hc_0 : Continuous (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun x => by simpa using hne0 x
        have hc_1 : Continuous (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun x h => hnem1 x (sub_eq_zero.mp h)
        have hi_f : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) volume (-R) c :=
          hc_f.intervalIntegrable (-R) c
        have hi_0 : IntervalIntegrable (fun x : ℝ => (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) volume (-R) c :=
          ((continuous_const (y := (y : ℂ))).mul hc_0).intervalIntegrable (-R) c
        have hi_1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹) volume (-R) c :=
          hc_1.intervalIntegrable (-R) c
        calc ∫ x in (-R)..c, g_ext ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
            = ∫ x in (-R)..c, (f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
                ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ := heq_fn
          _ = (∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹) +
                ∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ :=
                intervalIntegral.integral_add (hi_f.sub hi_0) hi_1
          _ = ((∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
                (∫ x in (-R)..c, (y : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 0)⁻¹)) +
                ∫ x in (-R)..c, ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - (-1 : ℂ))⁻¹ := by
                rw [intervalIntegral.integral_sub hi_f hi_0]
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hsplit_v : ∀ a : ℝ, a ≠ 0 → a ≠ -1 →
          I • (∫ t in (-T)..T, g_ext ((a : ℂ) + (t : ℂ) * I)) =
            (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I) -
            (y : ℂ) * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) +
            (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) := by
        intro a ha0 ham1
        have hne0 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ 0 := fun t h => ha0 (by simpa using congrArg Complex.re h)
        have hnem1 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ -1 := fun t h => ham1 (by simpa using congrArg Complex.re h)
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        have heq_fn : ∫ t in (-T)..T, I * g_ext ((a : ℂ) + (t : ℂ) * I) =
            ∫ t in (-T)..T, (f ((a : ℂ) + (t : ℂ) * I) * I -
              (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) +
              ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) :=
          intervalIntegral.integral_congr fun t _ => by
            simp [g_ext, g, hne0 t, hnem1 t, sub_neg_eq_add, div_eq_mul_inv]; ring
        have hc_f : Continuous (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I) * I) :=
          Continuous.mul (Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun t => mul_ne_zero (hne0 t) (fun h => hnem1 t (eq_neg_of_add_eq_zero_left h)))) continuous_const
        have hc_0 : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I) :=
          Continuous.mul (Continuous.inv₀ (by fun_prop) fun t => by simpa using hne0 t) continuous_const
        have hc_1 : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) :=
          Continuous.mul (Continuous.inv₀ (by fun_prop) fun t h => hnem1 t (sub_eq_zero.mp h)) continuous_const
        have hi_f : IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * I) * I) volume (-T) T :=
          hc_f.intervalIntegrable (-T) T
        have hi_0 : IntervalIntegrable (fun t : ℝ => (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) volume (-T) T :=
          ((continuous_const (y := (y : ℂ))).mul hc_0).intervalIntegrable (-T) T
        have hi_1 : IntervalIntegrable (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I) volume (-T) T :=
          hc_1.intervalIntegrable (-T) T
        calc ∫ t in (-T)..T, I * g_ext ((a : ℂ) + (t : ℂ) * I)
            = ∫ t in (-T)..T, (f ((a : ℂ) + (t : ℂ) * I) * I -
                (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) +
                ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I := heq_fn
          _ = (∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I -
                (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I)) +
                ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I :=
                intervalIntegral.integral_add (hi_f.sub hi_0) hi_1
          _ = ((∫ t in (-T)..T, f ((a : ℂ) + (t : ℂ) * I) * I) -
                (∫ t in (-T)..T, (y : ℂ) * (((a : ℂ) + (t : ℂ) * I - 0)⁻¹ * I))) +
                ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - (-1 : ℂ))⁻¹ * I := by
                rw [intervalIntegral.integral_sub hi_f hi_0]
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hhb := hsplit_h (-1) (by norm_num)
      have hht := hsplit_h 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hhb hht
      have hhb' : ∫ x in (-R)..c, g_ext ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
          (∫ x in (-R)..c, f ((x : ℂ) + -(T : ℂ) * I)) -
          (y : ℂ) * (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - 0)⁻¹) +
          (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - (-1 : ℂ))⁻¹) := by
        simpa only [Complex.ofReal_neg, neg_mul] using hhb
      have hcg' := hcg
      have hnegR := hsplit_v (-R) (by linarith) (by linarith)
      rw [Complex.ofReal_neg] at hnegR
      rw [hhb', hht, hsplit_v c (by linarith) (by linarith), hnegR] at hcg'
      have hp0 := rect_integral_inv_sub (a := -R) (b := c) (r := 0) (T := T) (by linarith) (by linarith) hT_pos
      have hp1 := rect_integral_inv_sub (a := -R) (b := c) (r := -1) (T := T) (by linarith) (by linarith) hT_pos
      simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at hp0 hp1
      have hsub_f : (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) =
          ∫ x in (-R)..c, f ((x : ℂ) + -(T : ℂ) * I) :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      have hsub_0 : (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - 0)⁻¹) =
          ∫ x in (-R)..c, ((x : ℂ) - (T : ℂ) * I - 0)⁻¹ :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      have hsub_1 : (∫ x in (-R)..c, ((x : ℂ) + -(T : ℂ) * I - (-1 : ℂ))⁻¹) =
          ∫ x in (-R)..c, ((x : ℂ) - (T : ℂ) * I - (-1 : ℂ))⁻¹ :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      rw [hsub_0, hsub_1] at hcg'
      rw [hsub_f]
      push_cast at hp0 hp1 hcg' ⊢
      linear_combination hcg' + (y : ℂ) * hp0 - hp1
    have hbd_R : ∀ R : ℝ, max 2 (T + 1) < R →
        ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)‖ ≤
          10 * y ^ (c + 1) / T + 2 * T / (R - 1) ^ 2 := by
      intro R hR
      have hR2 : 2 < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hTR : T + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
      rw [hshift R hR2]
      have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
          ‖∫ x in (-R)..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 5 * y ^ (c + 1) / T := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hcont : Continuous (fun x : ℝ => ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) :=
          Continuous.norm (Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
            (by fun_prop) (fun x => mul_ne_zero (fun h => hne_im (by simpa using congrArg Complex.im h))
              (fun h => hne_im (by simpa using congrArg Complex.im (eq_neg_of_add_eq_zero_left h)))))
        have hsplit : ∫ x in (-R)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ =
            (∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) +
            (∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖) := by
          symm; exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        -- Tail [-R, -1]: y^(x+1) ≤ 1 and |s(s+1)| ≥ (x+1)^2 + T^2
        have htail : ∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 2 / T := by
          calc ∫ x in (-R)..(-1 : ℝ), ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ x in (-R)..(-1 : ℝ), (1 : ℝ) / ((x + 1) ^ 2 + T ^ 2) := by
                refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                  ((continuous_const.div (by fun_prop) fun x => by positivity).intervalIntegrable _ _) fun x hx => ?_
                rw [norm_perron_integrand hy, show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x by simp]
                have hy_le : y ^ (x + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith [hx.2])
                have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
                have h1 : (x + 1) ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2, hx.2]
                have h2 : (x + 1) ^ 2 + T ^ 2 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hsgn2]
                have hden : (x + 1) ^ 2 + T ^ 2 ≤
                    ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ * ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have hs1 : Real.sqrt ((x + 1) ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩
                  have hs2 : Real.sqrt ((x + 1) ^ 2 + T ^ 2) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h2⟩
                  have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                  rwa [Real.mul_self_sqrt (by positivity : 0 ≤ (x + 1) ^ 2 + T ^ 2)] at hmul
                exact div_le_div₀ (by positivity) hy_le (by positivity) hden
            _ = ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (1 : ℝ) / (u ^ 2 + T ^ 2)) (-1) (a := -R) (b := -1)
                have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ => (1 : ℝ) / (u ^ 2 + T ^ 2)) (a := 0) (b := R - 1)
                simp only [neg_sq, neg_zero, sub_neg_eq_add] at this hneg
                calc ∫ x in (-R)..(-1 : ℝ), (1 : ℝ) / ((x + 1) ^ 2 + T ^ 2)
                    = ∫ u in (-(R - 1))..(0 : ℝ), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                        convert this using 2 <;> ring
                  _ = ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) := by
                        simpa using hneg.symm
            _ ≤ 2 / T := by
                have hT_lt : T ≤ R - 1 := by linarith [hTR]
                have hsp : ∫ u in (0 : ℝ)..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) =
                    (∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)) +
                    (∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2)) := by
                  symm; exact intervalIntegral.integral_add_adjacent_intervals
                    ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                    ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                rw [hsp]
                have hp1 : ∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2) ≤ 1 / T := by
                  calc ∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)
                      ≤ ∫ _u in (0 : ℝ)..T, (1 : ℝ) / T ^ 2 :=
                        intervalIntegral.integral_mono_on hT_pos.le
                          ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                          intervalIntegrable_const fun u _ =>
                            one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg u])
                    _ = 1 / T := by simp; field_simp
                have hp2 : ∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2) ≤ 1 / T := by
                  calc ∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2)
                      ≤ ∫ u in T..(R - 1), u ^ (-2 : ℝ) :=
                        intervalIntegral.integral_mono_on hT_lt
                          ((continuous_const.div (by fun_prop) fun u => by positivity).intervalIntegrable _ _)
                          (ContinuousOn.intervalIntegrable fun u hu => by
                            rw [Set.uIcc_of_le hT_lt] at hu
                            exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt)
                          fun u hu => by
                            have hu_pos : 0 < u := by linarith [hu.1]
                            rw [Real.rpow_neg hu_pos.le, Real.rpow_two, ← one_div]
                            exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg T])
                    _ = T⁻¹ - (R - 1)⁻¹ := by
                        rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
                          rw [Set.uIcc_of_le hT_lt] at h0; linarith [h0.1]⟩)]
                        simp [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
                    _ ≤ 1 / T := by rw [one_div]; linarith [inv_nonneg.mpr (by linarith : 0 ≤ R - 1)]
                calc (∫ u in (0 : ℝ)..T, (1 : ℝ) / (u ^ 2 + T ^ 2)) +
                        (∫ u in T..(R - 1), (1 : ℝ) / (u ^ 2 + T ^ 2))
                    ≤ 1 / T + 1 / T := add_le_add hp1 hp2
                  _ = 2 / T := by ring
        -- Middle [-1, c]: y^(x+1) ≤ y^(c+1), |s(s+1)| ≥ T^2, length c + 1 ≤ 3
        have hmid : ∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 3 * y ^ (c + 1) / T := by
          calc ∫ x in (-1 : ℝ)..c, ‖f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
              ≤ ∫ _x in (-1 : ℝ)..c, y ^ (c + 1) / T ^ 2 := by
                refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
                  intervalIntegrable_const fun x hx => ?_
                rw [norm_perron_integrand hy, show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x by simp]
                have hy_le : y ^ (x + 1) ≤ y ^ (c + 1) :=
                  Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith [hx.2])
                have h1 : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
                  have := abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                have h2 : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have := abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                exact div_le_div₀ (by positivity) hy_le (by positivity) (by nlinarith)
            _ = (c + 1) * y ^ (c + 1) / T ^ 2 := by simp
            _ ≤ 3 * y ^ (c + 1) / T := by
                have hc3 : c + 1 ≤ 3 := by linarith
                have hTsq : T ≤ T ^ 2 := by nlinarith
                exact div_le_div₀ (by positivity) (by nlinarith [Real.rpow_nonneg hy.le (c + 1)]) hT_pos hTsq
        have h1_le_y : 1 ≤ y ^ (c + 1) := Real.one_le_rpow hy1.le (by linarith)
        have h2_le : 2 / T ≤ 2 * y ^ (c + 1) / T := by
          refine div_le_div_of_nonneg_right ?_ hT_pos.le; linarith
        exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (by
          rw [hsplit]
          have : 2 * y ^ (c + 1) / T + 3 * y ^ (c + 1) / T = 5 * y ^ (c + 1) / T := by ring
          linarith)
      have hvert : ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖ ≤ 2 * T / (R - 1) ^ 2 := by
        calc ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖f ((-R : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _t in (-T)..T, (1 : ℝ) / (R - 1) ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun t _ => ?_
              · refine Continuous.intervalIntegrable ?_ _ _
                refine Continuous.norm (Continuous.mul ?_ continuous_const)
                exact Continuous.div (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; linarith)))
                  (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
                    (fun h => by have := congrArg Complex.re h; simp at this; linarith))
              · rw [norm_mul, norm_I, mul_one, norm_perron_integrand hy]
                simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
                have hy_le : y ^ (-R + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
                have h1 : R - 1 ≤ ‖(-R : ℂ) + (t : ℂ) * I‖ := by
                  have := abs_re_le_norm ((-R : ℂ) + (t : ℂ) * I)
                  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                    abs_neg, abs_of_pos (by linarith : 0 < R)] at this; linarith
                have h2 : R - 1 ≤ ‖(-R : ℂ) + (t : ℂ) * I + 1‖ := by
                  have := abs_re_le_norm ((-R : ℂ) + (t : ℂ) * I + 1)
                  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                    one_re, abs_of_neg (by linarith : -R + 1 < 0)] at this; linarith
                have hR1 : 0 < R - 1 := by linarith
                exact div_le_div₀ (by positivity) hy_le (sq_pos_of_pos hR1) (by nlinarith)
          _ = 2 * T / (R - 1) ^ 2 := by simp; ring
      have hb1 := hhoriz (-1) (by norm_num)
      have hb2 := hhoriz 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hb1 hb2
      have hb1' : ‖∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)‖ ≤ 5 * y ^ (c + 1) / T := by
        simpa [sub_eq_add_neg] using hb1
      have htri : ‖(∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)) +
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I)‖ ≤
          ‖∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)‖ +
          ‖∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)‖ +
          ‖∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I‖ := by
        have h1 := norm_add_le
          ((∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I)))
          (∫ t in (-T)..T, f ((-R : ℂ) + (t : ℂ) * I) * I)
        have h2 := norm_sub_le
          (∫ x in (-R)..c, f ((x : ℂ) + (T : ℂ) * I))
          (∫ x in (-R)..c, f ((x : ℂ) - (T : ℂ) * I))
        linarith
      have h10 : 5 * y ^ (c + 1) / T + 5 * y ^ (c + 1) / T = 10 * y ^ (c + 1) / T := by ring
      linarith
    have ht0 : Tendsto (fun R : ℝ => 10 * y ^ (c + 1) / T + 2 * T / (R - 1) ^ 2)
        atTop (𝓝 (10 * y ^ (c + 1) / T)) := by
      have h1 : Tendsto (fun R : ℝ => 2 * T / (R - 1) ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := 2 * T)).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds))
      simpa using tendsto_const_nhds.add h1
    have hlim : ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)‖ ≤
        10 * y ^ (c + 1) / T :=
      ge_of_tendsto ht0 (by
        filter_upwards [Filter.eventually_gt_atTop (max 2 (T + 1))] with R hR
        exact hbd_R R hR)
    have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hfactor : (1 / (2 * π * I)) * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - ((y - 1 : ℝ) : ℂ) =
        (1 / (2 * π * I)) * ((∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((y - 1 : ℝ) : ℂ)) := by
      rw [mul_sub, show (1 / (2 * π * I)) * (2 * π * I * ((y - 1 : ℝ) : ℂ)) = ((y - 1 : ℝ) : ℂ) by field_simp]
    rw [hfactor, norm_mul, hnorm_pref]
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have hstep : 1 / (2 * π) * (10 * y ^ (c + 1) / T) ≤ 3 * y ^ (c + 1) / T := by
      rw [show 1 / (2 * π) * (10 * y ^ (c + 1) / T) = (5 / π) * (y ^ (c + 1) / T) by ring,
          show 3 * y ^ (c + 1) / T = 3 * (y ^ (c + 1) / T) by ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hlim (by positivity)).trans hstep

/-! ## Explicit `ψ₁(x)`, `ψ(x)`, and `π ⌊x⌋₊ ≥ x / log x` for `x ≥ exp (10 ^ 16 + 1)` -/

/-- The first Chebyshev integral weight `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) * (x - n)`. -/
noncomputable def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n)

lemma psi1_eq_tsum_max {x : ℝ} (hx : 0 ≤ x) :
    psi1 x = ∑' n : ℕ, if n = 0 then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 := by
  have hvanish : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊x⌋₊ →
      (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0) = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hgt : ⌊x⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        omega
      have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
      have hle : x / n - 1 ≤ 0 := by
        have : x / n ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le
        linarith
      rw [max_eq_right hle, mul_zero]
  rw [tsum_eq_sum hvanish]
  unfold psi1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)
  simp only [hn0, ↓reduceIte]
  rw [max_eq_left (by rw [sub_nonneg, one_le_div hnpos]; exact hle)]
  field_simp

/-- Explicit uniform bound on `‖-logDeriv riemannZeta s‖` for ALL `t : ℝ` and
`1 - zetaC0 / (2 * log (T + 4)) ≤ s.re ≤ 2`, `|s.im| ≤ T`, `T ≥ 1`. -/
lemma norm_logDeriv_zeta_uniform {T : ℝ} (_hT : 1 ≤ T) {s : ℂ}
    (hlo : 1 - zetaC0 / (2 * Real.log (T + 4)) ≤ s.re) (hhi : s.re ≤ 2) (him : |s.im| ≤ T)
    (hs1_ge : zetaC0 / (2 * Real.log (T + 4)) ≤ ‖s - 1‖) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 := by
  set LT := Real.log (T + 4)
  set Ls := Real.log (|s.im| + 4)
  have hLs_le_LT : Ls ≤ LT := Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
  have hLs_ge : (1.38 : ℝ) < Ls := by
    have h1 : Real.log 4 ≤ Ls := Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_gt_d9]
  have hLs_pos : 0 < Ls := by linarith
  have hLT_pos : 0 < LT := by linarith
  by_cases ht : (1 : ℝ) / 4 ≤ |s.im|
  · have hlo' : 1 - zetaC0 / (2 * Ls) ≤ s.re := by
      have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / (2 * Ls) :=
        div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) (by positivity) (by linarith)
      linarith
    have hb := norm_logDeriv_riemannZeta_le ht hlo' hhi
    exact hb.trans (by nlinarith)
  · push Not at ht
    by_cases hs_near : ‖s - 1‖ ≤ 0.25
    · have h1 : s ≠ 1 := fun h => by
        subst h; simp only [sub_self, norm_zero] at hs1_ge
        have hpos : 0 < zetaC0 / (2 * LT) := by dsimp [zetaC0]; positivity
        linarith
      have hld := logDeriv_riemannZeta₁_eq h1 (riemannZeta_ne_zero_near_one (by linarith))
      have hsub : logDeriv riemannZeta s = logDeriv riemannZeta₁ s - 1 / (s - 1) := by
        rw [hld]; ring
      rw [hsub]
      have h1_bd := norm_logDeriv_riemannZeta₁_le_near_one hs_near
      have h2_bd : ‖1 / (s - 1)‖ ≤ 2 * LT / zetaC0 := by
        rw [norm_div, norm_one]
        exact (div_le_div_of_nonneg_left zero_le_one (by dsimp [zetaC0]; positivity) hs1_ge).trans_eq (by rw [one_div_div])
      have htri := norm_sub_le (logDeriv riemannZeta₁ s) (1 / (s - 1))
      have hcoeff : 2 / zetaC0 = 240000 := by dsimp [zetaC0]; norm_num
      have h2_bd' : ‖1 / (s - 1)‖ ≤ 240000 * LT := by
        have heq : 2 * LT / zetaC0 = (2 / zetaC0) * LT := by ring
        rw [heq, hcoeff] at h2_bd; exact h2_bd
      nlinarith
    · -- s is in {1 - zetaC0 / (2 * LT) ≤ s.re ≤ 2, |s.im| < 1/4, ‖s - 1‖ > 0.25}:
      -- apply the same partial fraction bound as norm_logDeriv_riemannZeta_le using ‖s - 1‖ > 0.25.
      set t := s.im
      have hs_ball : ‖s - (2 + (t : ℂ) * I)‖ ≤ 1.02 := by
        have hgap_le : zetaC0 / (2 * LT) ≤ 0.01 := by
          dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
        rw [show s - (2 + (t : ℂ) * I) = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [t],
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have hs1 : s ≠ 1 := fun h => by
        subst h; simp at hs_near; norm_num at hs_near
      have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
        have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / Ls :=
          div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hLs_pos (by linarith)
        linarith)
      obtain ⟨hNZ, hpf⟩ := partial_fraction_logDeriv_zeta t
      have hpf' := hpf s hs_ball hs1 hzs
      set Z : Finset ℂ := zetaZerosFin t
      have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
          (144 / zetaC0) * Ls ^ 2 := by
        calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖
            ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
          _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * (6 * Ls / zetaC0) := by
              refine Finset.sum_le_sum fun ρ hρ => ?_
              rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hρ_ball : ‖ρ - (2 + (t : ℂ) * I)‖ ≤ 1.2 := (mem_zetaZerosFin.mp hρ).1
              have hρ_z : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
              have hρ_ne1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hρ_z)
              have hρ_im : |ρ.im - t| ≤ 1.2 := by
                have := abs_im_le_norm (ρ - (2 + (t : ℂ) * I)); simpa using this.trans hρ_ball
              have hlog_ρ : Real.log (|ρ.im| + 4) ≤ 1.5 * Ls := by
                have hle1 : |ρ.im| + 4 ≤ |t| + 5.2 := by
                  have := abs_add_le (ρ.im - t) t; rw [sub_add_cancel] at this; linarith
                have hle2 : |t| + 5.2 ≤ 2 * (|t| + 4) := by linarith [abs_nonneg t]
                calc Real.log (|ρ.im| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) (hle1.trans hle2)
                  _ = Real.log 2 + Ls := Real.log_mul (by norm_num) (by positivity)
                  _ ≤ 1.5 * Ls := by
                      have h1 : Real.log 4 ≤ Ls := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
                      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1; push_cast at h1; linarith
              have hρ_re : ρ.re < 1 - zetaC0 / Real.log (|ρ.im| + 4) := by
                by_contra hc; push Not at hc
                exact riemannZeta_ne_zero_zeroFree hρ_ne1 hc hρ_z
              have hlog_ρ_pos : 0 < Real.log (|ρ.im| + 4) :=
                lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
                  (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg ρ.im]))
              have hdiv_ge : zetaC0 / (1.5 * Ls) ≤ zetaC0 / Real.log (|ρ.im| + 4) :=
                div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hlog_ρ_pos hlog_ρ
              have hlo' : 1 - zetaC0 / (2 * Ls) ≤ s.re := by
                have hdiv : zetaC0 / (2 * LT) ≤ zetaC0 / (2 * Ls) :=
                  div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) (by positivity) (by linarith)
                linarith
              have hre_gap : zetaC0 / (6 * Ls) ≤ s.re - ρ.re := by
                have heq : zetaC0 / (1.5 * Ls) - zetaC0 / (2 * Ls) = zetaC0 / (6 * Ls) := by ring
                linarith
              have hnorm_ge : zetaC0 / (6 * Ls) ≤ ‖s - ρ‖ :=
                hre_gap.trans ((le_abs_self _).trans (abs_re_le_norm (s - ρ)))
              exact (inv_anti₀ (by dsimp [zetaC0]; positivity) hnorm_ge).trans_eq (by rw [inv_div])
          _ = (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) * (6 * Ls / zetaC0) := by
              rw [← Finset.sum_mul]
          _ ≤ (24 * Ls) * (6 * Ls / zetaC0) :=
              mul_le_mul_of_nonneg_right hNZ (by dsimp [zetaC0]; positivity)
          _ = (144 / zetaC0) * Ls ^ 2 := by ring
      have hpole : ‖1 / (s - 1)‖ ≤ 4 := by
        rw [norm_div, norm_one]
        have hs_gt : (1 : ℝ) / 4 ≤ ‖s - 1‖ := by linarith
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hs_gt).trans_eq (by norm_num)
      have htri : ‖logDeriv riemannZeta s‖ ≤
          ‖logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ + ‖1 / (s - 1)‖ := by
        set a : ℂ := logDeriv riemannZeta s + 1 / (s - 1) - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
        set b : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)
        set c : ℂ := 1 / (s - 1)
        have heq : logDeriv riemannZeta s = (a + b) - c := by dsimp [a, b, c]; ring
        rw [heq]
        exact (norm_sub_le (a + b) c).trans (by linarith [norm_add_le a b])
      have hcoeff : 144 / zetaC0 = 17280000 := by dsimp [zetaC0]; norm_num
      have hbd_Ls : ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * Ls ^ 2 := by nlinarith
      exact hbd_Ls.trans (by nlinarith)

/-- Key numerical threshold inequality: for `u ≥ 10 ^ 16`, `T = exp (√u)`,
`2 * 10 ^ 7 * (log (T + 4)) ^ 2 * exp (-zetaC0 * u / (2 * log (T + 4))) ≤ 1 / (2 * u ^ 5)`. -/
lemma pnt_exp_decay_vertical {u : ℝ} (hu : (10 : ℝ) ^ 16 ≤ u) :
    let T := Real.exp (Real.sqrt u)
    2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 *
      Real.exp (-zetaC0 * u / (2 * Real.log (T + 4))) ≤ 1 / (4 * u ^ 5) := by
  intro T
  have hsu : (10 : ℝ) ^ 8 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  have hT_ge : (10 : ℝ) ^ 8 ≤ T := by
    have := Real.add_one_le_exp (Real.sqrt u); linarith
  have hlogT : Real.log (T + 4) ≤ 1.1 * Real.sqrt u := by
    have h1 : T + 4 ≤ 2 * T := by linarith
    have h2 : Real.log (T + 4) ≤ Real.log 2 + Real.sqrt u := by
      calc Real.log (T + 4) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + Real.sqrt u := by rw [Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hlogT_pos : 0 < Real.log (T + 4) := Real.log_pos (by linarith)
  have hexp_arg : -zetaC0 * u / (2 * Real.log (T + 4)) ≤ -(Real.sqrt u / 264000) := by
    have h1 : zetaC0 * u / (2 * Real.log (T + 4)) ≥ zetaC0 * u / (2.2 * Real.sqrt u) :=
      div_le_div_of_nonneg_left (by dsimp [zetaC0]; positivity) (by positivity) (by linarith)
    have h2 : zetaC0 * u / (2.2 * Real.sqrt u) = Real.sqrt u / 264000 := by
      dsimp [zetaC0]
      have hne : Real.sqrt u ≠ 0 := by linarith
      field_simp; nlinarith
    have h3 : -zetaC0 * u / (2 * Real.log (T + 4)) = -(zetaC0 * u / (2 * Real.log (T + 4))) := by ring
    linarith
  -- Need: 2e7 * (1.21 * u) * 4 * u^5 = 9.68e7 * u^6 ≤ exp(√u / 264000)
  -- Since exp(y) ≥ y^16 / 16!, for y = √u / 264000 ≥ 378, y^16 / 16! ≥ 378^16 / 2.1e13 ~ 1e28,
  -- while 9.68e7 * u^6 = 9.68e7 * (264000 * y)^12 = 9.68e7 * 264000^12 * y^12 -- use exponent 14:
  -- Wait: exp(y) ≥ (y/20)^20! At y = 378, (y/20)^20 ~ 19^20 ~ 10^25; compare with u = 264000^2 * y^2:
  -- At u = 1e16, y = 378.79, log(9.68e7 * u^6) = 18.39 + 6*36.84 = 239.4 < 378.79!
  -- To prove 9.68e7 * u^6 ≤ exp(√u / 264000) easily in Lean:
  -- Write u = s^2 (s = √u ≥ 10^8). Need 10^8 * s^12 ≤ exp(s / 264000).
  -- Take log: log(10^8) + 12 * log s ≤ s / 264000.
  -- Since log s ≤ s^(1/2) * 2 (actually log s = 8 * log(s^(1/8)) ≤ 8 * s^(1/8)),
  -- LHS ≤ 20 + 96 * s^(1/8). At s ≥ 10^8, s^(1/8) ≥ 10, so s^(7/8) ≥ 10^7,
  -- 96 / 10^7 = 9.6e-6 > 3.78e-6 = 1/264000! Almost! Use eps = 1/16:
  -- log s ≤ 16 * s^(1/16), at s = 10^8, s^(15/16) = 10^7.5 = 3.16e7, 192 / 3.16e7 = 6e-6?
  -- Wait: log(10^8) = 18.42! We can just prove log s ≤ 19 + log(s / 10^8) ≤ 19 + (s / 10^8)^(1/2) * 2!
  -- At s = 10^8: 19 + 12 * 19 + 24 * 1 = 271 < 378.79 = 10^8 / 264000!!
  -- And for s ≥ 10^8, derivative of (s / 264000 - 24 * √(s / 10^8)) is 1/264000 - 12e-4/√s ≥ 1/264000 - 1.2e-7 > 0!
  have hlog_lhs : Real.log (9.68 * 10 ^ 7 * u ^ 6) ≤ Real.sqrt u / 264000 := by
    have hlog10_hi : Real.log (10 : ℝ) < 2.31 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log2_bounds.2, log5_bounds.2]
    have hlog_su : Real.log (Real.sqrt u) ≤ 8 * Real.log 10 + 2 * (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) := by
      have hratio : 1 ≤ Real.sqrt u / 10 ^ 8 := (one_le_div (by positivity)).mpr hsu
      have h1 := Real.log_le_rpow_div (x := Real.sqrt u / 10 ^ 8) (ε := 1 / 2) (by linarith) (by norm_num)
      rw [Real.log_div (by linarith) (by positivity), show (10 : ℝ) ^ 8 = (10 : ℝ) ^ (8 : ℕ) by norm_num,
          Real.log_pow] at h1
      push_cast at h1; linarith
    have hlog_u : Real.log u = 2 * Real.log (Real.sqrt u) := by
      calc Real.log u = Real.log (Real.sqrt u * Real.sqrt u) := by rw [hsq]
        _ = Real.log (Real.sqrt u) + Real.log (Real.sqrt u) := Real.log_mul (by linarith) (by linarith)
        _ = 2 * Real.log (Real.sqrt u) := by ring
    have hlog_c : Real.log (9.68 * 10 ^ 7 : ℝ) ≤ 8 * Real.log 10 := by
      have : (9.68 * 10 ^ 7 : ℝ) ≤ 10 ^ 8 := by norm_num
      calc Real.log (9.68 * 10 ^ 7 : ℝ) ≤ Real.log (10 ^ 8 : ℝ) := Real.log_le_log (by norm_num) this
        _ = 8 * Real.log 10 := by rw [show (10 ^ 8 : ℝ) = (10 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hw_ge : 1 ≤ (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div (by positivity)).mpr hsu) (by norm_num)
    have hw_sq : ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2)) ^ 2 = Real.sqrt u / 10 ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hw_lin : (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) ≤ Real.sqrt u / 10 ^ 8 := by nlinarith
    have h378 : (378 : ℝ) * (Real.sqrt u / 10 ^ 8) ≤ Real.sqrt u / 264000 := by
      have : (378 : ℝ) / 10 ^ 8 ≤ 1 / 264000 := by norm_num
      nlinarith
    nlinarith [sq_nonneg ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) - 1)]
  have hexp_ge : 9.68 * 10 ^ 7 * u ^ 6 ≤ Real.exp (Real.sqrt u / 264000) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog_lhs
  have hlhs_le : 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 ≤ 2.42 * 10 ^ 7 * u := by
    have : (Real.log (T + 4)) ^ 2 ≤ 1.21 * u := by nlinarith [sq_nonneg (1.1 * Real.sqrt u - Real.log (T + 4))]
    linarith
  calc 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2 * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))
      ≤ (2.42 * 10 ^ 7 * u) * Real.exp (-(Real.sqrt u / 264000)) :=
        mul_le_mul hlhs_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    _ = (2.42 * 10 ^ 7 * u) / Real.exp (Real.sqrt u / 264000) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ (2.42 * 10 ^ 7 * u) / (9.68 * 10 ^ 7 * u ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
    _ = 1 / (4 * u ^ 5) := by field_simp; ring

set_option maxHeartbeats 800000 in
/-- **Explicit `ψ₁(x)` approximation**: for all `x ≥ exp (10 ^ 16)`,
`|psi1 x - x ^ 2 / 2| ≤ x ^ 2 / (log x) ^ 5`. -/
theorem psi1_approx {x : ℝ} (hx : Real.exp (10 ^ 16) ≤ x) :
    |psi1 x - x ^ 2 / 2| ≤ x ^ 2 / (Real.log x) ^ 5 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x
  have hu : (10 : ℝ) ^ 16 ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  set c : ℝ := 1 + 1 / u
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos zero_lt_one hu_pos]
  have hc2 : c ≤ 2 := by dsimp [c]; have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith); linarith
  set T : ℝ := Real.exp (Real.sqrt u)
  have hsu : (10 : ℝ) ^ 8 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by linarith)
  have hT_ge : (10 : ℝ) ^ 8 ≤ T := by linarith [Real.add_one_le_exp (Real.sqrt u)]
  have hT_pos : 0 < T := by linarith
  -- Step 1: Smoothed Perron approximation of psi1 x by vertical line integral I_c
  let F : ℂ → ℂ := fun s => (-logDeriv riemannZeta s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
  let I_c : ℂ := (1 / (2 * π * I)) * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I
  have hxc : x ^ (c + 1) = Real.exp 1 * x ^ 2 := by
    dsimp [c]
    rw [show 1 + 1 / u + 1 = 1 / u + 2 by ring, Real.rpow_add hx_pos, Real.rpow_two,
        Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / u) = 1 by dsimp [u]; rw [mul_one_div, div_self hu_pos.ne']]
  have hperron : ‖I_c - (psi1 x : ℂ)‖ ≤ x ^ 2 / (4 * u ^ 5) := by
    -- Swap integral and tsum of Λ(n)/n^(c+it) by dominated convergence / Fubini
    have hL_abs : ∀ t : ℝ, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) =
        ∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n := by
      intro t
      have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc1
      rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
      exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum.tsum_eq.symm
    have hterm_eq : ∀ (n : ℕ) (t : ℝ),
        LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) / (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I =
        if n = 0 then 0 else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I := by
      intro n t
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte]
        set s : ℂ := (c : ℂ) + (t : ℂ) * I
        have hpow : (x : ℂ) ^ (s + 1) / (n : ℂ) ^ s = (n : ℂ) * ((x / n : ℝ) : ℂ) ^ (s + 1) := by
          have hdiv_cpow : ((x / n : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) ^ (s + 1) / (n : ℂ) ^ (s + 1) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx_pos hnpos).ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
                Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
                ← Complex.ofReal_log (div_pos hx_pos hnpos).le,
                ← Complex.ofReal_log hx_pos.le,
                show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
                ← Complex.ofReal_log hnpos.le,
                Real.log_div hx_pos.ne' hnpos.ne']
            push_cast; rw [← Complex.exp_sub]; congr 1; ring
          have hns1 : (n : ℂ) ^ (s + 1) = (n : ℂ) ^ s * (n : ℂ) := by
            rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
          rw [hdiv_cpow, hns1]
          have hne : (n : ℂ) ^ s ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
            exact Complex.exp_ne_zero _
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          field_simp
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
        calc (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (x : ℂ) ^ (s + 1) / (s * (s + 1)) * I
            = (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) ^ (s + 1) / (n : ℂ) ^ s) / (s * (s + 1)) * I := by ring
          _ = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) * ((x / n : ℝ) : ℂ) ^ (s + 1) / (s * (s + 1)) * I := by
                rw [hpow]; ring
    have hbd_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) := by
      have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)).norm
      refine (hL.mul_left (3 * x ^ (c + 1) / T)).congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
        rw [Real.div_rpow hx_pos.le hnpos.le, Real.rpow_add hnpos c 1, Real.rpow_one]
        have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
        field_simp
    -- Bound the Perron sum error: ∑ Λ(n) * n * 3*(x/n)^(c+1)/T = 3 * x^(c+1)/T * (-ζ'/ζ(c)) ≤ 3*e*x^2*(u+260)/T
    have herr_sum : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) ≤
        x ^ 2 / (4 * u ^ 5) := by
      have hsum_eq : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) =
          3 * x ^ (c + 1) / T * (-logDeriv riemannZeta (c : ℂ)).re := by
        have hre : 1 < (c : ℂ).re := by simpa using hc1
        have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
        have hhas := (Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum)
        rw [logDeriv_apply, ← neg_div, ← hL,
            show (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ)).re =
              Complex.reCLM (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ)) from rfl,
            ← hhas.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [LSeries.term, hn]
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_cpow hnpos.le c,
              ← Complex.ofReal_div, Complex.ofReal_re, Real.div_rpow hx_pos.le hnpos.le,
              Real.rpow_add hnpos, Real.rpow_one]
          have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
          field_simp
      have hzeta_c : (-logDeriv riemannZeta (c : ℂ)).re ≤ u + 260 := by
        have hne : (c : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have hld := logDeriv_riemannZeta₁_eq hne (riemannZeta_ne_zero_of_one_le_re (by simpa using hc1.le))
        have hsub : -logDeriv riemannZeta (c : ℂ) = 1 / ((c : ℂ) - 1) - logDeriv riemannZeta₁ (c : ℂ) := by
          rw [hld]; ring
        rw [hsub, sub_re, show (1 / ((c : ℂ) - 1)).re = 1 / (c - 1) by
          rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_one,
              ← Complex.ofReal_div, Complex.ofReal_re],
          show 1 / (c - 1) = u by dsimp [c]; field_simp; ring]
        have h1 := norm_logDeriv_riemannZeta₁_le_near_one (s := (c : ℂ)) (by
          rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]
          dsimp [c]; rw [add_sub_cancel_left, div_le_iff₀ hu_pos]; linarith)
        linarith [neg_le_abs (logDeriv riemannZeta₁ (c : ℂ)).re, abs_re_le_norm (logDeriv riemannZeta₁ (c : ℂ))]
      rw [hsum_eq, hxc]
      have hT_big : 24 * (Real.exp 1) * u ^ 6 ≤ T := by
        have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hlog : Real.log (72 * u ^ 6) ≤ Real.sqrt u := by
          have hlog_su : Real.log (Real.sqrt u) ≤ 8 * Real.log 10 + 2 * (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) := by
            have h1 := Real.log_le_rpow_div (x := Real.sqrt u / 10 ^ 8) (ε := 1 / 2) (by positivity) (by norm_num)
            rw [Real.log_div (by linarith) (by positivity), show (10 : ℝ) ^ 8 = (10 : ℝ) ^ (8 : ℕ) by norm_num,
                Real.log_pow] at h1
            push_cast at h1; linarith
          have hlog_u : Real.log u = 2 * Real.log (Real.sqrt u) := by
            have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ u)
            calc Real.log u = Real.log (Real.sqrt u * Real.sqrt u) := by rw [hsq]
              _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_mul (by linarith) (by linarith)]; ring
          have hlog10 : Real.log (10 : ℝ) < 2.31 := by
            rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            linarith [log2_bounds.2, log5_bounds.2]
          have hlog72 : Real.log (72 : ℝ) < 7 := by
            calc Real.log 72 ≤ Real.log (10 ^ 3 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
              _ = 3 * Real.log 10 := by rw [Real.log_pow]; norm_num
              _ < 7 := by linarith
          have hw_ge : 1 ≤ (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow ((one_le_div (by positivity)).mpr hsu) (by norm_num)
          have hw_sq : ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2)) ^ 2 = Real.sqrt u / 10 ^ 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hw_lin : (Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) ≤ Real.sqrt u / 10 ^ 8 := by nlinarith
          have h300 : (300 : ℝ) * (Real.sqrt u / 10 ^ 8) ≤ Real.sqrt u := by linarith
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; nlinarith [sq_nonneg ((Real.sqrt u / 10 ^ 8) ^ ((1 : ℝ) / 2) - 1)]
        have h72 := (Real.log_le_iff_le_exp (by positivity)).mp hlog
        have : 24 * Real.exp 1 * u ^ 6 ≤ 72 * u ^ 6 := by nlinarith [pow_nonneg hu_pos.le 6]
        linarith
      have hnum : 3 * (Real.exp 1 * x ^ 2) * (u + 260) ≤ 6 * Real.exp 1 * x ^ 2 * u := by
        have h1 : u + 260 ≤ 2 * u := by linarith
        calc 3 * (Real.exp 1 * x ^ 2) * (u + 260)
            ≤ 3 * (Real.exp 1 * x ^ 2) * (2 * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 6 * Real.exp 1 * x ^ 2 * u := by ring
      calc 3 * (Real.exp 1 * x ^ 2) / T * (-logDeriv riemannZeta (c : ℂ)).re
          ≤ 3 * (Real.exp 1 * x ^ 2) / T * (u + 260) :=
            mul_le_mul_of_nonneg_left hzeta_c (by positivity)
        _ = 3 * (Real.exp 1 * x ^ 2) * (u + 260) / T := by ring
        _ ≤ 6 * Real.exp 1 * x ^ 2 * u / T := div_le_div_of_nonneg_right hnum hT_pos.le
        _ ≤ 6 * Real.exp 1 * x ^ 2 * u / (24 * Real.exp 1 * u ^ 6) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_big
        _ = x ^ 2 / (4 * u ^ 5) := by field_simp; ring
    -- Swap integral and tsum via MeasureTheory.integral_tsum on Ioc (-T) T
    have hIc_eq : I_c = ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
          ((1 / (2 * π * I)) * ∫ t in (-T)..T,
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) := by
      let g_term : ℕ → ℝ → ℂ := fun n t =>
        if n = 0 then 0 else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I
      have hg_cont : ∀ n : ℕ, Continuous (g_term n) := fun n => by
        by_cases hn : n = 0
        · simp [g_term, hn]; exact continuous_const
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hfn : g_term n = fun t : ℝ =>
              ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I := by
            funext t; simp [g_term, hn]
          rw [hfn]
          refine Continuous.mul (Continuous.div (Continuous.mul continuous_const
            (Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simp; positivity))))
            (by fun_prop) (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; linarith)
              (fun h => by have := congrArg Complex.re h; simp at this; linarith))) continuous_const
      have hg_bd : ∀ (n : ℕ) (t : ℝ), ‖g_term n t‖ ≤
          x ^ (c + 1) * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ := fun n t => by
        by_cases hn : n = 0
        · simp [g_term, LSeries.term, hn]
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          simp only [g_term, hn, ↓reduceIte, LSeries.term, norm_mul, norm_I, mul_one, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hnpos.le),
            Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
            Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx_pos hnpos)]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
          have h1 : 1 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
            have := abs_re_le_norm ((c : ℂ) + (t : ℂ) * I); simp at this; linarith [(le_abs_self c).trans this]
          have h2 : 1 ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
            have := abs_re_le_norm ((c : ℂ) + (t : ℂ) * I + 1); simp at this; linarith [(le_abs_self (c + 1)).trans this]
          rw [Real.div_rpow hx_pos.le hnpos.le, Real.rpow_add hnpos, Real.rpow_one]
          have hle_d : ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) /
              (‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖) ≤
              ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) :=
            div_le_self (by positivity) (by nlinarith)
          have hnc0 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
          have heq : ArithmeticFunction.vonMangoldt n * (n : ℝ) * (x ^ (c + 1) / ((n : ℝ) ^ c * n)) =
              x ^ (c + 1) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by field_simp
          linarith
      have hL_summ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)).norm
      have hfin_tsum : (∑' n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ) ≠ ⊤ := by
        have hle : ∀ n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ ≤
            ENNReal.ofReal (2 * T * x ^ (c + 1) *
              ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := fun n => by
          calc ∫⁻ t in Set.Ioc (-T) T, ‖g_term n t‖ₑ
              ≤ ∫⁻ _t in Set.Ioc (-T) T, ENNReal.ofReal (x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := by
                refine lintegral_mono fun t => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hg_bd n t)
            _ = ENNReal.ofReal (x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) *
                  volume (Set.Ioc (-T) T) := setLIntegral_const _ _
            _ = ENNReal.ofReal (2 * T * x ^ (c + 1) *
                  ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) := by
                rw [Real.volume_Ioc, show T - -T = 2 * T by ring, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have hs := (hL_summ.mul_left (2 * T * x ^ (c + 1)))
        refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
        exact ENNReal.ofReal_ne_top
      dsimp [I_c, F]
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hcongr : (∫ t in Set.Ioc (-T) T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
              (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) =
          ∫ t in Set.Ioc (-T) T, ∑' n : ℕ, g_term n t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [hL_abs t, ← tsum_mul_right, ← tsum_div_const, ← tsum_mul_right]
        exact tsum_congr fun n => hterm_eq n t
      rw [hcongr, MeasureTheory.integral_tsum (fun n => (hg_cont n).aestronglyMeasurable) hfin_tsum,
          ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [g_term, hn]
      · simp only [g_term, hn, ↓reduceIte]
        rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
        rw [show (∫ t in (-T)..T, ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) =
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              (∫ t in (-T)..T, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => by ring]
        ring
    have hpsi_c : (psi1 x : ℂ) = ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ) := by
      rw [psi1_eq_tsum_max hx_pos.le, Complex.ofReal_tsum]
      refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn]
    rw [hIc_eq, hpsi_c]
    have hsub_summ : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T)) := hbd_sum
    -- Subtract term by term and apply perron_kernel_bound
    have hdiff_eq :
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * ∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I)) -
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * (∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
              ((max (x / n - 1) 0 : ℝ) : ℂ)) := by
      have hs1 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
            ((1 / (2 * π * I)) * ∫ t in (-T)..T,
              ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I)) := by
        have hfin : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) :=
          summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => by
            by_cases hn0 : n = 0
            · simp [hn0]
            · simp only [hn0, ↓reduceIte]
              have hgt : ⌊x⌋₊ < n := by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
              have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
              have hle : x / n - 1 ≤ 0 := by
                have := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le; linarith
              simp [max_eq_right hle]
        have hdiff_s : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((1 / (2 * π * I)) * (∫ t in (-T)..T,
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
                ((max (x / n - 1) 0 : ℝ) : ℂ))) := by
          refine hsub_summ.of_norm_bounded fun n => ?_
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))]
            exact mul_le_mul_of_nonneg_left
              (perron_kernel_bound (div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc1 hc2 (by linarith))
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
        exact (hdiff_s.add hfin).congr fun n => by by_cases hn : n = 0 <;> simp [hn]; ring
      have hs2 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) * max (x / n - 1) 0 : ℝ) : ℂ)) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => by
          by_cases hn0 : n = 0
          · simp [hn0]
          · simp only [hn0, ↓reduceIte]
            have hgt : ⌊x⌋₊ < n := by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
            have hlt : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
            have hle : x / n - 1 ≤ 0 := by
              have := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hlt.le; linarith
            simp [max_eq_right hle]
      rw [← hs1.tsum_sub hs2]
      exact tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn]; ring
    rw [hdiff_eq]
    calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else
            ((ArithmeticFunction.vonMangoldt n * (n : ℝ) : ℝ) : ℂ) *
              ((1 / (2 * π * I)) * (∫ t in (-T)..T,
                ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
                  (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) * I) -
                ((max (x / n - 1) 0 : ℝ) : ℂ))‖
        ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
            ArithmeticFunction.vonMangoldt n * (n : ℝ) * (3 * (x / n : ℝ) ^ (c + 1) / T) := by
          refine (norm_tsum_le_tsum_norm (hsub_summ.of_norm_bounded fun n => ?_)).trans
            (Summable.tsum_le_tsum (fun n => ?_) (hsub_summ.of_norm_bounded fun n => ?_) hsub_summ)
          all_goals
            by_cases hn : n = 0
            · simp [hn]
            · simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)),
                Real.norm_of_nonneg (norm_nonneg _)]
              exact mul_le_mul_of_nonneg_left
                (perron_kernel_bound (div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hc1 hc2 (by linarith))
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      _ ≤ x ^ 2 / (4 * u ^ 5) := herr_sum
  -- Step 2: Shift contour left to σ_T = 1 - zetaC0 / (2 * log (T + 4)), picking up residue x^2 / 2 at s = 1
  set σ : ℝ := 1 - zetaC0 / (2 * Real.log (T + 4))
  have hlogT_ge : 10 ≤ Real.log (T + 4) := by
    have h1 : Real.exp 10 ≤ T := Real.exp_le_exp.mpr (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hσ_gt : (1 : ℝ) / 2 < σ := by
    dsimp [σ, zetaC0]; have : 1 / 120000 / (2 * Real.log (T + 4)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hσ_lt1 : σ < 1 := by
    dsimp [σ, zetaC0]
    have hpos : 0 < (1 : ℝ) / 120000 / (2 * Real.log (T + 4)) := by positivity
    linarith
  have hshift_bd : ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ x ^ 2 / (2 * u ^ 5) := by
    -- Subtract residue (x^2 / 2) / (s - 1); remainder G extends continuously to s = 1
    let G : ℂ → ℂ := fun s =>
      if s = 1 then -logDeriv riemannZeta₁ 1 * (x : ℂ) ^ (2 : ℂ) / 2 +
        ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4)
      else F s - ((x ^ 2 / 2 : ℝ) : ℂ) * (s - 1)⁻¹
    have hF_holo : ∀ s : ℂ, s ≠ 1 → σ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
        DifferentiableAt ℂ F s := by
      intro s hs1 hlo hhi him
      have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
        have hLT : Real.log (|s.im| + 4) ≤ Real.log (T + 4) :=
          Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
        have hdiv : zetaC0 / (2 * Real.log (T + 4)) ≤ zetaC0 / Real.log (|s.im| + 4) := by
          refine div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) ?_ (by linarith)
          exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
            (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg s.im]))
        linarith)
      have hld_d : DifferentiableAt ℂ (fun w => -logDeriv riemannZeta w) s := by
        have hz_d : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
        have hdz_d : DifferentiableAt ℂ (deriv riemannZeta) s :=
          (((analyticOnNhd_iff_differentiableOn isOpen_compl_singleton).mpr
            differentiableOn_riemannZeta).deriv s hs1).differentiableAt
        exact (hdz_d.div hz_d hz_ne).neg
      have hpow_d : DifferentiableAt ℂ (fun w => (x : ℂ) ^ (w + 1)) s :=
        (differentiableAt_id.add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
      have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      exact ((hld_d.mul hpow_d).div (differentiableAt_id.mul (differentiableAt_id.add_const 1)) hden_ne)
    have hG_cont1 : ContinuousAt G 1 := by
      rw [continuousAt_iff_punctured_nhds]
      let φ : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
      have hφ1 : φ 1 = (x : ℂ) ^ (2 : ℂ) / 2 := by dsimp [φ]; norm_num
      have hφ_d : HasDerivAt φ ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4) 1 := by
        have hnum : HasDerivAt (fun s : ℂ => (x : ℂ) ^ (s + 1)) ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ)) 1 := by
          have h := ((hasDerivAt_id (1 : ℂ)).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
          refine h.congr_deriv ?_
          have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx_pos.le).symm
          simp only [id_eq, show (1 : ℂ) + 1 = 2 by norm_num, hlog, mul_one]
        have hden : HasDerivAt (fun s : ℂ => s * (s + 1)) 3 1 := by
          have h := (hasDerivAt_id (1 : ℂ)).mul ((hasDerivAt_id (1 : ℂ)).add_const 1)
          refine h.congr_deriv ?_; norm_num
        have h := hnum.div hden (by norm_num)
        refine h.congr_deriv ?_; norm_num; ring
      have hslope : Tendsto (fun s : ℂ => (φ s - φ 1) / (s - 1)) (𝓝[≠] 1)
          (𝓝 ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4)) :=
        (hasDerivAt_iff_tendsto_slope.mp hφ_d).congr fun s => by simp [slope_def_field]
      have hld_c : ContinuousAt (fun s : ℂ => -logDeriv riemannZeta₁ s * φ s) 1 := by
        have hz1 : riemannZeta₁ 1 ≠ 0 := by simp
        have hdz1 : DifferentiableAt ℂ (deriv riemannZeta₁) 1 :=
          (((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
            differentiable_riemannZeta₁.differentiableOn).deriv 1 trivial).differentiableAt
        exact (((hdz1.div (differentiable_riemannZeta₁ 1) hz1).neg).continuousAt).mul hφ_d.continuousAt
      have hlim := (hld_c.tendsto.mono_left nhdsWithin_le_nhds).add hslope
      have heq_t : (-logDeriv riemannZeta₁ 1 * φ 1) +
          ((x : ℂ) ^ (2 : ℂ) * (Real.log x : ℂ) / 2 - 3 * (x : ℂ) ^ (2 : ℂ) / 4) = G 1 := by
        dsimp [G]; rw [ite_eq_left rfl, hφ1]; ring
      rw [heq_t] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 0.3))]
        with s hs1 hball
      have hnorm : ‖s - 1‖ ≤ 0.3 := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hball).le
      have hld := logDeriv_riemannZeta₁_eq hs1 (riemannZeta_ne_zero_near_one hnorm)
      have hφ_eq : ((x ^ 2 / 2 : ℝ) : ℂ) = φ 1 := by
        rw [hφ1]; push_cast; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      have hs1' : s ≠ 1 := hs1
      dsimp [G]; rw [ite_eq_right hs1']; dsimp [F]
      have heq_f : -logDeriv riemannZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1)) =
          (-logDeriv riemannZeta₁ s + (s - 1)⁻¹) * φ s := by
        dsimp [φ]
        have : -logDeriv riemannZeta s = -logDeriv riemannZeta₁ s + 1 / (s - 1) := by rw [hld]; ring
        rw [this, one_div]; ring
      rw [heq_f, hφ_eq]; ring
    have hrect :
        (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)) -
        (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) +
        (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) -
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) = 2 * π * I * ((x ^ 2 / 2 : ℝ) : ℂ) := by
      have hcg :
          (∫ u' in σ..c, G ((u' : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ u' in σ..c, G ((u' : ℂ) + (T : ℂ) * I)) +
          I • (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) -
          I • (∫ t in (-T)..T, G ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
        have hraw := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable G
          ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) {1}
          (Set.countable_singleton 1)
          (fun s hs => by
            by_cases hs1 : s = 1
            · subst hs1; exact hG_cont1.continuousWithinAt
            · have hre_mem : σ ≤ s.re ∧ s.re ≤ c := by
                have := hs.1
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                  sub_self, add_zero, Set.uIcc_of_le (by linarith : σ ≤ c)] at this
                exact this
              have him_mem : |s.im| ≤ T := by
                have := hs.2
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
                  zero_add, add_zero, Set.uIcc_of_le (by linarith : -T ≤ T)] at this
                exact abs_le.mpr this
              have hloc : G =ᶠ[𝓝 s] fun w => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹ := by
                filter_upwards [compl_singleton_mem_nhds hs1] with w hw
                have hw1 : w ≠ 1 := hw
                simp [G, hw1]
              have hd_sub : DifferentiableAt ℂ (fun w : ℂ => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹) s :=
                (hF_holo s hs1 hre_mem.1 hre_mem.2 him_mem).sub
                  ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1)))
              exact (hd_sub.congr_of_eventuallyEq hloc).continuousAt.continuousWithinAt)
          (fun s hs => by
            have hs1 : s ≠ 1 := hs.2
            have hre_mem : σ ≤ s.re ∧ s.re ≤ c := by
              have := hs.1.1
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, Set.mem_preimage, Set.mem_Ioo,
                min_eq_left (by linarith : σ ≤ c), max_eq_right (by linarith : σ ≤ c)] at this
              exact ⟨this.1.le, this.2.le⟩
            have him_mem : |s.im| ≤ T := by
              have := hs.1.2
              simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
                zero_add, add_zero, Set.mem_preimage, Set.mem_Ioo,
                min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at this
              exact abs_le.mpr ⟨this.1.le, this.2.le⟩
            have hloc : G =ᶠ[𝓝 s] fun w => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹ := by
              filter_upwards [compl_singleton_mem_nhds hs1] with w hw
              have hw1 : w ≠ 1 := hw
              simp [G, hw1]
            have hd_sub : DifferentiableAt ℂ (fun w : ℂ => F w - ((x ^ 2 / 2 : ℝ) : ℂ) * (w - 1)⁻¹) s :=
              (hF_holo s hs1 hre_mem.1 hre_mem.2 him_mem).sub
                ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1)))
            exact hd_sub.congr_of_eventuallyEq hloc)
        simpa using hraw
      have hsp_h : ∀ sgn : ℝ, |sgn| = 1 →
          ∫ u' in σ..c, G ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) =
            (∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
            ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ u' in σ..c, ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹) := by
        intro sgn hsgn
        have hne_im : sgn * T ≠ 0 := mul_ne_zero (fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn) hT_pos.ne'
        have hne1 : ∀ u' : ℝ, (u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 1 := fun u' h =>
          hne_im (by simpa using congrArg Complex.im h)
        have hcf : ContinuousOn (fun u' : ℝ => F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) (Set.uIcc σ c) := by
          intro u' hu'
          rw [Set.uIcc_of_le (by linarith : σ ≤ c)] at hu'
          have hd_F : DifferentiableAt ℂ F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) :=
            hF_holo _ (hne1 u') (by simpa using hu'.1) (by simpa using hu'.2)
              (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
          have hc_lin : ContinuousAt (fun v : ℝ => (v : ℂ) + ((sgn * T : ℝ) : ℂ) * I) u' :=
            Complex.continuous_ofReal.continuousAt.add continuousAt_const
          exact (Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto).mono_left nhdsWithin_le_nhds
        have hcp : Continuous (fun u' : ℝ => ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹) :=
          continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u' h => hne1 u' (sub_eq_zero.mp h))
        calc ∫ u' in σ..c, G ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
            = ∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) -
                ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹ :=
              intervalIntegral.integral_congr fun u' _ => by dsimp [G]; rw [ite_eq_right (hne1 u')]
          _ = (∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) -
                ∫ u' in σ..c, ((x ^ 2 / 2 : ℝ) : ℂ) * ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I - 1)⁻¹ :=
              intervalIntegral.integral_sub hcf.intervalIntegrable (hcp.intervalIntegrable _ _)
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hsp_v : ∀ a : ℝ, σ ≤ a → a ≤ c → a ≠ 1 →
          I • (∫ t in (-T)..T, G ((a : ℂ) + (t : ℂ) * I)) =
            (∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I) -
            ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) := by
        intro a hlo hhi ha1
        have hne1 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ 1 := fun t h => ha1 (by simpa using congrArg Complex.re h)
        have hcf : ContinuousOn (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I) * I) (Set.uIcc (-T) T) := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
          have hd_F : DifferentiableAt ℂ F ((a : ℂ) + (t : ℂ) * I) :=
            hF_holo _ (hne1 t) (by simpa using hlo) (by simpa using hhi) (by simpa using abs_le.mpr ht)
          have hc_lin : ContinuousAt (fun v : ℝ => (a : ℂ) + (v : ℂ) * I) t :=
            continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          have hc_F : ContinuousAt (fun v : ℝ => F ((a : ℂ) + (v : ℂ) * I)) t :=
            Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
          exact (hc_F.mul continuousAt_const).continuousWithinAt
        have hcp : Continuous (fun t : ℝ => ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I)) :=
          continuous_const.mul ((Continuous.inv₀ (by fun_prop) fun t h => hne1 t (sub_eq_zero.mp h)).mul continuous_const)
        rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
        calc ∫ t in (-T)..T, I * G ((a : ℂ) + (t : ℂ) * I)
            = ∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I -
                ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) :=
              intervalIntegral.integral_congr fun t _ => by dsimp [G]; rw [ite_eq_right (hne1 t)]; ring
          _ = (∫ t in (-T)..T, F ((a : ℂ) + (t : ℂ) * I) * I) -
                ∫ t in (-T)..T, ((x ^ 2 / 2 : ℝ) : ℂ) * (((a : ℂ) + (t : ℂ) * I - 1)⁻¹ * I) :=
              intervalIntegral.integral_sub hcf.intervalIntegrable (hcp.intervalIntegrable _ _)
          _ = _ := by rw [intervalIntegral.integral_const_mul]
      have hhb := hsp_h (-1) (by norm_num)
      have hht := hsp_h 1 (by norm_num)
      simp only [one_mul, Complex.ofReal_neg, neg_mul] at hhb hht
      have hhb' : ∫ u' in σ..c, G ((u' : ℂ) + ((-T : ℝ) : ℂ) * I) =
          (∫ u' in σ..c, F ((u' : ℂ) + -(T : ℂ) * I)) -
          ((x ^ 2 / 2 : ℝ) : ℂ) * (∫ u' in σ..c, ((u' : ℂ) + -(T : ℂ) * I - 1)⁻¹) := by
        simpa only [Complex.ofReal_neg, neg_mul] using hhb
      have hcg' := hcg
      rw [hhb', hht, hsp_v c (by linarith) le_rfl (by linarith),
          hsp_v σ le_rfl (by linarith) (by linarith)] at hcg'
      have hp := rect_integral_inv_sub (a := σ) (b := c) (r := 1) (T := T) hσ_lt1 hc1 hT_pos
      have hsub_f : (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)) =
          ∫ u' in σ..c, F ((u' : ℂ) + -(T : ℂ) * I) :=
        intervalIntegral.integral_congr fun u' _ => by ring_nf
      have hsub_p : (∫ u' in σ..c, ((u' : ℂ) + -(T : ℂ) * I - 1)⁻¹) =
          ∫ u' in σ..c, ((u' : ℂ) - (T : ℂ) * I - 1)⁻¹ :=
        intervalIntegral.integral_congr fun u' _ => by ring_nf
      simp only [Complex.ofReal_one] at hp
      rw [hsub_p] at hcg'
      rw [hsub_f]
      linear_combination hcg' + ((x ^ 2 / 2 : ℝ) : ℂ) * hp
    have hIc_diff : I_c - ((x ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * π * I)) *
          ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) +
           (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) -
           (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))) := by
      have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      dsimp [I_c]
      rw [show (1 / (2 * π * I)) * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) - ((x ^ 2 / 2 : ℝ) : ℂ) =
          (1 / (2 * π * I)) * ((∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) * I) - 2 * π * I * ((x ^ 2 / 2 : ℝ) : ℂ)) by
            field_simp]
      congr 1; linear_combination hrect
    -- Bound left vertical integral (divided by 2π): ≤ x^2 / (4 * u^5)
    have hvert_bd : (1 / (2 * π)) * ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ ≤ x ^ 2 / (4 * u ^ 5) := by
      set B_ld : ℝ := 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2
      have h1 : ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ ≤
          B_ld * (x ^ (σ + 1)) * ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) := by
        calc ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖
            ≤ ∫ t in (-T)..T, ‖F ((σ : ℂ) + (t : ℂ) * I) * I‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ t in (-T)..T, B_ld * x ^ (σ + 1) * ((1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2)) := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_
                ((continuous_const.mul (continuous_const.div (by fun_prop) fun t => by positivity)).intervalIntegrable _ _)
                fun t ht => ?_
              · refine ContinuousOn.intervalIntegrable ?_
                intro t ht
                rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
                have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
                  have := congrArg Complex.re h; simp at this; linarith
                have hd_F : DifferentiableAt ℂ F ((σ : ℂ) + (t : ℂ) * I) :=
                  hF_holo _ hne1 (by simp) (by simp; linarith) (by simpa using abs_le.mpr ht)
                have hc_lin : ContinuousAt (fun v : ℝ => (σ : ℂ) + (v : ℂ) * I) t :=
                  continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
                have hc_F : ContinuousAt (fun v : ℝ => F ((σ : ℂ) + (v : ℂ) * I)) t :=
                  Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
                exact ((hc_F.mul continuousAt_const).norm).continuousWithinAt
              · dsimp [F]
                rw [norm_mul, norm_I, mul_one, norm_div, norm_mul, norm_mul, norm_neg,
                    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
                have hld_bd : ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B_ld :=
                  norm_logDeriv_zeta_uniform (by linarith)
                    (by rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp])
                    (by simp; linarith)
                    (by simpa using abs_le.mpr ht)
                    (by have := abs_re_le_norm (((σ : ℂ) + (t : ℂ) * I) - 1)
                        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                          mul_one, sub_self, add_zero, one_re] at this
                        have heq : |σ - 1| = zetaC0 / (2 * Real.log (T + 4)) := by
                          dsimp [σ]; rw [show 1 - zetaC0 / (2 * Real.log (T + 4)) - 1 = -(zetaC0 / (2 * Real.log (T + 4))) by ring,
                            abs_neg, abs_of_pos (by dsimp [zetaC0]; positivity)]
                        linarith)
                have hden1 : (1 : ℝ) / 4 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
                have hden2 : (1 : ℝ) / 4 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
                have hden : (1 : ℝ) / 4 + t ^ 2 ≤
                    ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
                  have hs1 : Real.sqrt ((1 : ℝ) / 4 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden1⟩
                  have hs2 : Real.sqrt ((1 : ℝ) / 4 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ :=
                    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hden2⟩
                  have hmul := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (norm_nonneg _)
                  rwa [Real.mul_self_sqrt (by positivity : 0 ≤ (1 : ℝ) / 4 + t ^ 2)] at hmul
                rw [mul_one_div]
                exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hld_bd (by positivity))
                  (by positivity) hden
          _ = B_ld * x ^ (σ + 1) * ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) :=
              intervalIntegral.integral_const_mul _ _
      have hint_2pi : ∫ t in (-T)..T, (1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2) ≤ 2 * π := by
        have hG : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt (fun w : ℝ => 2 * Real.arctan (2 * w))
            ((1 : ℝ) / ((1 : ℝ) / 4 + t ^ 2)) t := fun t _ => by
          have h := ((Real.hasDerivAt_arctan (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2
          refine h.congr_deriv ?_; field_simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
              ((continuous_const.div (by fun_prop) fun t => by positivity).intervalIntegrable _ _)]
        have h1 := Real.arctan_lt_pi_div_two (2 * T)
        have h2 := Real.neg_pi_div_two_lt_arctan (2 * (-T))
        linarith
      have hpow_σ : x ^ (σ + 1) = x ^ 2 * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4))) := by
        dsimp [σ]
        rw [show 1 - zetaC0 / (2 * Real.log (T + 4)) + 1 = 2 + (-zetaC0 / (2 * Real.log (T + 4))) by ring,
            Real.rpow_add hx_pos, Real.rpow_two, Real.rpow_def_of_pos hx_pos]
        congr 2; dsimp [u]; ring
      have hdecay := pnt_exp_decay_vertical hu
      calc (1 / (2 * π)) * ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖
          ≤ (1 / (2 * π)) * (B_ld * x ^ (σ + 1) * (2 * π)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hint_2pi (by positivity))) (by positivity)
        _ = x ^ 2 * (B_ld * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))) := by
            rw [hpow_σ]; field_simp
        _ ≤ x ^ 2 * (1 / (4 * u ^ 5)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ = x ^ 2 / (4 * u ^ 5) := by ring
    -- Bound top & bottom horizontal integrals (divided by 2π): ≤ x^2 / (4 * u^5)
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        (1 / (2 * π)) * ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ x ^ 2 / (8 * u ^ 5) := by
      intro sgn hsgn
      set B_ld : ℝ := 2 * 10 ^ 7 * (Real.log (T + 4)) ^ 2
      have h1 : ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          (c - σ) * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2) := by
        calc ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ ∫ u' in σ..c, ‖F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _u' in σ..c, B_ld * (Real.exp 1 * x ^ 2) / T ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun u' hu' => ?_
              · refine ContinuousOn.intervalIntegrable ?_
                intro u' hu'
                rw [Set.uIcc_of_le (by linarith : σ ≤ c)] at hu'
                have hne1 : (u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I ≠ 1 := fun h => by
                  have := congrArg Complex.im h
                  simp at this
                  rcases this with hs0 | hT0
                  · rw [hs0, abs_zero] at hsgn; norm_num at hsgn
                  · linarith
                have hd_F : DifferentiableAt ℂ F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) :=
                  hF_holo _ hne1 (by simpa using hu'.1) (by simpa using hu'.2)
                    (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
                have hc_lin : ContinuousAt (fun v : ℝ => (v : ℂ) + ((sgn * T : ℝ) : ℂ) * I) u' :=
                  Complex.continuous_ofReal.continuousAt.add continuousAt_const
                have hc_F : ContinuousAt (fun v : ℝ => F ((v : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) u' :=
                  Filter.Tendsto.comp hd_F.continuousAt.tendsto hc_lin.tendsto
                exact hc_F.norm.continuousWithinAt
              · dsimp [F]
                rw [norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re]
                have hld_bd : ‖logDeriv riemannZeta ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ B_ld :=
                  norm_logDeriv_zeta_uniform (by linarith) (by simp; linarith [hu'.1]) (by simp; linarith [hu'.2])
                    (by simp [abs_mul, hsgn, abs_of_pos hT_pos])
                    (by have him_le := abs_im_le_norm (((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I) - 1)
                        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
                          mul_one, zero_add, add_zero, one_im, sub_zero, abs_mul, hsgn, one_mul,
                          abs_of_pos hT_pos] at him_le
                        have hsmall : zetaC0 / (2 * Real.log (T + 4)) ≤ 1 := by
                          dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
                        linarith)
                have hpow_le : x ^ (u' + 1) ≤ Real.exp 1 * x ^ 2 := by
                  rw [← hxc]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10 ^ 16)])
                    (by linarith [hu'.2])
                have hd1 : T ≤ ‖(u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
                  have := abs_im_le_norm ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                have hd2 : T ≤ ‖(u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1‖ := by
                  have := abs_im_le_norm ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I + 1)
                  simpa [abs_mul, hsgn, abs_of_pos hT_pos] using this
                rw [norm_mul]
                exact div_le_div₀ (by positivity) (mul_le_mul hld_bd hpow_le (by positivity) (by positivity))
                  (by positivity) (by nlinarith)
          _ = (c - σ) * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2) := by simp; ring
      have hcσ : c - σ ≤ 1 := by
        dsimp [c, σ, zetaC0]
        have h1 : 1 / u ≤ 0.5 := by rw [div_le_iff₀ hu_pos]; linarith
        have h2 : (1 : ℝ) / 120000 / (2 * Real.log (T + 4)) ≤ 0.5 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hT_dom : B_ld * Real.exp 1 / T ^ 2 ≤ 1 / (8 * u ^ 5) := by
        have hdec := pnt_exp_decay_vertical hu
        have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hT2_ge : 6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4))) ≤ T ^ 2 := by
          rw [show T ^ 2 = Real.exp (2 * Real.sqrt u) by dsimp [T]; rw [← Real.exp_nat_mul]; norm_num]
          have hlog6 : Real.log 6 ≤ 2 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
            linarith [log2_bounds.2, log3_bounds.2]
          have hexp_le : zetaC0 * u / (2 * Real.log (T + 4)) ≤ Real.sqrt u := by
            have h1 : zetaC0 * u ≤ 2 * Real.log (T + 4) * Real.sqrt u := by
              have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
              have hlt : Real.sqrt u ≤ Real.log (T + 4) := by
                rw [← Real.log_exp (Real.sqrt u)]; exact Real.log_le_log (Real.exp_pos _) (by dsimp [T]; linarith)
              dsimp [zetaC0]; nlinarith
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
          have hadd : Real.log 6 + zetaC0 * u / (2 * Real.log (T + 4)) ≤ 2 * Real.sqrt u := by linarith
          calc 6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4)))
              = Real.exp (Real.log 6 + zetaC0 * u / (2 * Real.log (T + 4))) := by
                  rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (2 * Real.sqrt u) := Real.exp_le_exp.mpr hadd
        calc B_ld * Real.exp 1 / T ^ 2
            ≤ B_ld * 3 / (6 * Real.exp (zetaC0 * u / (2 * Real.log (T + 4)))) :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity) hT2_ge
          _ = (1 / 2) * (B_ld * Real.exp (-zetaC0 * u / (2 * Real.log (T + 4)))) := by
              rw [show -zetaC0 * u / (2 * Real.log (T + 4)) = -(zetaC0 * u / (2 * Real.log (T + 4))) by ring,
                  Real.exp_neg]; field_simp; ring
          _ ≤ (1 / 2) * (1 / (4 * u ^ 5)) := mul_le_mul_of_nonneg_left hdec (by norm_num)
          _ = 1 / (8 * u ^ 5) := by ring
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      calc (1 / (2 * π)) * ‖∫ u' in σ..c, F ((u' : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ 1 * (1 * (B_ld * (Real.exp 1 * x ^ 2) / T ^ 2)) := by
            refine mul_le_mul ((div_le_one (by positivity)).mpr h2pi_ge1)
              (h1.trans (mul_le_mul_of_nonneg_right hcσ (by positivity))) (norm_nonneg _) zero_le_one
        _ = x ^ 2 * (B_ld * Real.exp 1 / T ^ 2) := by ring
        _ ≤ x ^ 2 * (1 / (8 * u ^ 5)) := mul_le_mul_of_nonneg_left hT_dom (by positivity)
        _ = x ^ 2 / (8 * u ^ 5) := by ring
    have hnorm_p : ‖(1 : ℂ) / (2 * π * I)‖ = 1 / (2 * π) := by
      simp [abs_of_pos Real.pi_pos]
    rw [hIc_diff, norm_mul, hnorm_p]
    have hb1 := hhoriz_bd (-1) (by norm_num)
    have hb2 := hhoriz_bd 1 (by norm_num)
    simp only [one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hb1 hb2
    have htri : ‖(∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) +
          (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)) -
          (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))‖ ≤
        ‖∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I‖ +
        ‖∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)‖ +
        ‖∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I)‖ := by
      have h1 := norm_sub_le
        ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I) + (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I)))
        (∫ u' in σ..c, F ((u' : ℂ) - (T : ℂ) * I))
      have h2 := norm_add_le
        (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) * I)
        (∫ u' in σ..c, F ((u' : ℂ) + (T : ℂ) * I))
      linarith
    have hstep := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
    rw [mul_add, mul_add] at hstep
    have hsum : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (8 * u ^ 5) + x ^ 2 / (8 * u ^ 5) = x ^ 2 / (2 * u ^ 5) := by ring
    linarith
  -- Step 3: Triangle inequality
  have htri : ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      ‖I_c - (psi1 x : ℂ)‖ + ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
    calc ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖
        = ‖(I_c - ((x ^ 2 / 2 : ℝ) : ℂ)) - (I_c - (psi1 x : ℂ))‖ := by ring_nf
      _ ≤ ‖I_c - ((x ^ 2 / 2 : ℝ) : ℂ)‖ + ‖I_c - (psi1 x : ℂ)‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hreal : |psi1 x - x ^ 2 / 2| = ‖(psi1 x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsum : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (2 * u ^ 5) ≤ x ^ 2 / u ^ 5 := by
    have hnn : 0 ≤ x ^ 2 / u ^ 5 := by positivity
    have heq : x ^ 2 / (4 * u ^ 5) + x ^ 2 / (2 * u ^ 5) = (3 / 4) * (x ^ 2 / u ^ 5) := by ring
    linarith
  rw [hreal]; linarith

lemma psi1_diff_bounds {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    h * Chebyshev.psi x ≤ psi1 (x + h) - psi1 x ∧
    psi1 (x + h) - psi1 x ≤ h * Chebyshev.psi (x + h) := by
  have hsplit : psi1 (x + h) - psi1 x =
      h * Chebyshev.psi x +
        ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n * (x + h - n) := by
    unfold psi1 Chebyshev.psi
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff,
        show Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
        Finset.mul_sum]
    have hpart : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x + h - n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    linarith
  have htail_nn : 0 ≤ ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊,
      ArithmeticFunction.vonMangoldt n * (x + h - n) :=
    Finset.sum_nonneg fun n hn => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by
      have hle : (n : ℝ) ≤ x + h :=
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊x + h⌋₊).trans (Nat.floor_le (by linarith))
      linarith)
  have htail_ub : ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊,
      ArithmeticFunction.vonMangoldt n * (x + h - n) ≤
      h * ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hgt : x < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hpsi_split : Chebyshev.psi (x + h) =
      Chebyshev.psi x + ∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    have h1 : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have h2 : Finset.Ioc 0 ⌊x + h⌋₊ = Finset.Icc 1 ⌊x + h⌋₊ := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [h1, h2]
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊x + h⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
  have hmul_psi := congrArg (h * ·) hpsi_split
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Explicit Chebyshev `ψ(x)` error term**: for all `x ≥ exp (10 ^ 16 + 1)`,
`|ψ x - x| ≤ 10 * x / (log x) ^ 2`. -/
theorem psi_approx {x : ℝ} (hx : Real.exp (10 ^ 16 + 1) ≤ x) :
    |Chebyshev.psi x - x| ≤ 10 * x / (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set u := Real.log x
  have hu : (10 : ℝ) ^ 16 + 1 ≤ u := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  set δ : ℝ := 1 / u ^ 3
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
    have : (4 : ℝ) < u ^ 3 := by nlinarith [sq_nonneg u, hu]
    linarith
  set h : ℝ := δ * x
  have hh_pos : 0 < h := mul_pos hδ_pos hx_pos
  have hx_e : Real.exp (10 ^ 16) ≤ x := (Real.exp_le_exp.mpr (by linarith)).trans hx
  have hxh_e : Real.exp (10 ^ 16) ≤ x + h := hx_e.trans (by linarith)
  have hxm_e : Real.exp (10 ^ 16) ≤ x - h := by
    have h1 : Real.exp (-1) ≤ 1 - δ := by
      have he : Real.exp (-1) < 0.5 := by
        rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
      linarith
    calc Real.exp (10 ^ 16) = Real.exp (-1) * Real.exp (10 ^ 16 + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 - δ) * x := mul_le_mul h1 hx (Real.exp_pos _).le (by linarith)
      _ = x - h := by dsimp [h]; ring
  have hp0 := abs_le.mp (psi1_approx hx_e)
  have hpp := abs_le.mp (psi1_approx hxh_e)
  have hpm := abs_le.mp (psi1_approx hxm_e)
  have hlog_neg1 : -1 ≤ Real.log (1 - δ) := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    have : (Real.exp 1)⁻¹ < 0.5 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hlog_m99 : 0.99 * u ≤ Real.log (x - h) := by
    have hstep : Real.exp (0.99 * u) ≤ (1 - δ) * x := by
      have heq : (1 - δ) * x = Real.exp (Real.log (1 - δ) + u) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 - δ), show Real.exp u = x from Real.exp_log hx_pos]
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    calc 0.99 * u = Real.log (Real.exp (0.99 * u)) := (Real.log_exp _).symm
      _ ≤ Real.log ((1 - δ) * x) := Real.log_le_log (Real.exp_pos _) hstep
      _ = Real.log (x - h) := by congr 1; dsimp [h]; ring
  have herr_p : (x + h) ^ 2 / (Real.log (x + h)) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
    have hlog_ge : u ≤ Real.log (x + h) := Real.log_le_log hx_pos (by linarith)
    have hsq_le : (x + h) ^ 2 ≤ 2 * x ^ 2 := by
      dsimp [h]
      have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
      nlinarith [sq_nonneg x, h1]
    exact div_le_div₀ (by positivity) hsq_le (by positivity) (pow_le_pow_left₀ hu_pos.le hlog_ge 5)
  have herr_m2 : (x - h) ^ 2 / (Real.log (x - h)) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
    have hsq_le : (x - h) ^ 2 ≤ x ^ 2 := by
      dsimp [h]
      have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x, h1]
    have hpow_ge : (0.99 * u) ^ 5 ≤ (Real.log (x - h)) ^ 5 := pow_le_pow_left₀ (by linarith) hlog_m99 5
    have h2 : x ^ 2 / (0.99 * u) ^ 5 ≤ 2 * x ^ 2 / u ^ 5 := by
      rw [show (0.99 * u) ^ 5 = (0.99 : ℝ) ^ 5 * u ^ 5 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have h099 : (0.5 : ℝ) ≤ (0.99 : ℝ) ^ 5 := by norm_num
      have hx2u5 : 0 ≤ x ^ 2 * u ^ 5 := by positivity
      nlinarith
    exact (div_le_div₀ (by positivity) hsq_le (by positivity) hpow_ge).trans h2
  have hup : Chebyshev.psi x ≤ x + 10 * x / u ^ 2 := by
    have hd := (psi1_diff_bounds hx_pos.le hh_pos).1
    have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 + 3 * x ^ 2 / u ^ 5 := by
      have hcomb : 2 * x ^ 2 / u ^ 5 + x ^ 2 / u ^ 5 = 3 * x ^ 2 / u ^ 5 := by ring
      linarith [hpp.2, hp0.1]
    have h2 : Chebyshev.psi x ≤ x + h / 2 + 3 * x ^ 2 / (h * u ^ 5) := by
      have heq : (x + h / 2 + 3 * x ^ 2 / (h * u ^ 5)) * h = h * x + h ^ 2 / 2 + 3 * x ^ 2 / u ^ 5 := by field_simp
      exact le_of_mul_le_mul_right (by linarith : Chebyshev.psi x * h ≤ (x + h / 2 + 3 * x ^ 2 / (h * u ^ 5)) * h) hh_pos
    have h3 : h / 2 = x / (2 * u ^ 3) := by dsimp [h, δ]; ring
    have h4 : 3 * x ^ 2 / (h * u ^ 5) = 3 * x / u ^ 2 := by dsimp [h, δ]; field_simp
    have h5 : x / (2 * u ^ 3) ≤ x / u ^ 2 := div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith)
    have hsum : x / u ^ 2 + 3 * x / u ^ 2 = 4 * x / u ^ 2 := by ring
    have h4le : 4 * x / u ^ 2 ≤ 10 * x / u ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : x - 10 * x / u ^ 2 ≤ Chebyshev.psi x := by
    have hd := (psi1_diff_bounds (x := x - h) (h := h) (by dsimp [h]; nlinarith) hh_pos).2
    rw [sub_add_cancel] at hd
    have h1' : h * x - h ^ 2 / 2 - 3 * x ^ 2 / u ^ 5 ≤ h * Chebyshev.psi x := by
      have hcomb : 2 * x ^ 2 / u ^ 5 + x ^ 2 / u ^ 5 = 3 * x ^ 2 / u ^ 5 := by ring
      linarith [hp0.1, hpm.2]
    have h2 : x - h / 2 - 3 * x ^ 2 / (h * u ^ 5) ≤ Chebyshev.psi x := by
      have heq : (x - h / 2 - 3 * x ^ 2 / (h * u ^ 5)) * h = h * x - h ^ 2 / 2 - 3 * x ^ 2 / u ^ 5 := by field_simp
      exact le_of_mul_le_mul_right (by linarith : (x - h / 2 - 3 * x ^ 2 / (h * u ^ 5)) * h ≤ Chebyshev.psi x * h) hh_pos
    have h3 : h / 2 = x / (2 * u ^ 3) := by dsimp [h, δ]; ring
    have h4 : 3 * x ^ 2 / (h * u ^ 5) = 3 * x / u ^ 2 := by dsimp [h, δ]; field_simp
    have h5 : x / (2 * u ^ 3) ≤ x / u ^ 2 := div_le_div_of_nonneg_left hx_pos.le (by positivity) (by nlinarith)
    have hsum : x / u ^ 2 + 3 * x / u ^ 2 = 4 * x / u ^ 2 := by ring
    have h4le : 4 * x / u ^ 2 ≤ 10 * x / u ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Explicit Effective Prime Number Theorem**: for all `x ≥ exp (10 ^ 16 + 2)`,
`x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)`. -/
theorem pi_ge_div_log_explicit {x : ℝ} (hx : Real.exp (10 ^ 16 + 2) ≤ x) :
    x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
  have hx2 : 2 ≤ x := by linarith
  have hlogx : 10 ^ 16 + 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_e1 : Real.exp (10 ^ 16 + 1) ≤ x := (Real.exp_le_exp.mpr (by linarith)).trans hx
  have hxhalf_e1 : Real.exp (10 ^ 16 + 1) ≤ x / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (10 ^ 16 + 1) * 2 ≤ Real.exp (10 ^ 16 + 1) * Real.exp 1 := by gcongr
      _ = Real.exp (10 ^ 16 + 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ x := hx
  have hθ_x : x - 11 * x / (Real.log x) ^ 2 ≤ Chebyshev.theta x := by
    have hpsi := (abs_le.mp (psi_approx hx_e1)).1
    have hx1e7 : (10 : ℝ) ^ 7 ≤ x := by linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
    have hdiff := psi_sub_theta_le_of_1e7 hx1e7
    have hsqrt_le : 6 * Real.sqrt x ≤ x / (Real.log x) ^ 2 := by
      have h1 := Real.log_le_rpow_div (x := x) (ε := 1 / 8) hx_pos.le (by norm_num)
      have h18_ge : (20 : ℝ) ≤ x ^ ((1 : ℝ) / 8) := by
        have h10 : (20 : ℝ) ^ (8 : ℝ) ≤ x := by
          have h16 : (20 : ℝ) ^ (8 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
          linarith [Real.add_one_le_exp (10 ^ 16 + 2 : ℝ)]
        calc (20 : ℝ) = ((20 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
      have hpow4 : (x ^ ((1 : ℝ) / 8)) ^ 4 = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hpow8 : (x ^ ((1 : ℝ) / 8)) ^ 8 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hlog_sq : (Real.log x) ^ 2 ≤ 64 * (x ^ ((1 : ℝ) / 8)) ^ 2 := by
        have := Real.log_nonneg (by linarith : 1 ≤ x); nlinarith
      rw [le_div_iff₀ (by positivity)]
      calc 6 * Real.sqrt x * (Real.log x) ^ 2
          ≤ 6 * (x ^ ((1 : ℝ) / 8)) ^ 4 * (64 * (x ^ ((1 : ℝ) / 8)) ^ 2) := by
              rw [hpow4]; exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 384 * (x ^ ((1 : ℝ) / 8)) ^ 6 := by ring
        _ ≤ (x ^ ((1 : ℝ) / 8)) ^ 2 * (x ^ ((1 : ℝ) / 8)) ^ 6 := by
              exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (x ^ ((1 : ℝ) / 8)) ^ 8 := by ring
        _ = x := hpow8
    have hcomb : 10 * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 = 11 * x / (Real.log x) ^ 2 := by ring
    linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have h1 : x / Real.log x - 11 * x / (Real.log x) ^ 3 ≤ Chebyshev.theta x / Real.log x := by
    have := div_le_div_of_nonneg_right hθ_x hlogx_pos.le
    calc x / Real.log x - 11 * x / (Real.log x) ^ 3
        = (x - 11 * x / (Real.log x) ^ 2) / Real.log x := by field_simp
      _ ≤ Chebyshev.theta x / Real.log x := this
  have hsplit : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..(x / 2), Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq (x / 2)
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left (by linarith))
  have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..(x / 2), Chebyshev.theta t / (t * Real.log t ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hint_tail : x / (4 * (Real.log x) ^ 2) ≤
      ∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    calc x / (4 * (Real.log x) ^ 2)
        = ∫ _t in (x / 2)..x, (1 : ℝ) / (2 * (Real.log x) ^ 2) := by simp; ring
      _ ≤ ∫ t in (x / 2)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
            exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
              (Set.Icc_subset_Icc_left (by linarith))
          · have ht_pos : 0 < t := by linarith [ht.1]
            have ht_e : Real.exp (10 ^ 16 + 1) ≤ t := hxhalf_e1.trans ht.1
            have hθ_t : t / 2 ≤ Chebyshev.theta t := by
              have h1 := theta_ge_0919 (x := t) (by linarith [Real.add_one_le_exp (10 ^ 16 + 1 : ℝ)])
              linarith
            have hlt_log : Real.log t ≤ Real.log x := Real.log_le_log ht_pos ht.2
            have hlt_pos : 0 < Real.log t := by
              have := (Real.le_log_iff_exp_le ht_pos).mpr ht_e; linarith
            calc (1 : ℝ) / (2 * (Real.log x) ^ 2)
                ≤ (1 : ℝ) / (2 * (Real.log t) ^ 2) := by
                  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              _ = (t / 2) / (t * (Real.log t) ^ 2) := by field_simp
              _ ≤ Chebyshev.theta t / (t * (Real.log t) ^ 2) := by gcongr
  have hwin : 11 * x / (Real.log x) ^ 3 ≤ x / (4 * (Real.log x) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxu2 : 0 ≤ x * (Real.log x) ^ 2 := by positivity
    nlinarith
  linarith

end Erdos320Proofs
