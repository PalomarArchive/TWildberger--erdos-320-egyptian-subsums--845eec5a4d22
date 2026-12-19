/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Analytic.Order

import Erdos320Proofs.ChebyshevExplicit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Explicit Zero-Free Region and Log-Derivative Bounds for `riemannZeta`

Proves, from stock Mathlib `v4.36.0` alone (with zero external packages and zero non-explicit
compactness constants):
1. Euler–Maclaurin continuation `riemannZeta s = s / (s - 1) - s * ∫_1^∞ {u} u^{-s-1} du`
   for `0 < s.re`, `s ≠ 1`.
2. Explicit bounds:
   - `‖riemannZeta₁ s‖ ≤ ‖s‖ + 2 * ‖s‖ * ‖s - 1‖` for `1/2 ≤ s.re`.
   - `‖riemannZeta₁ s - 1‖ ≤ 6 / 7` for `‖s - 1‖ ≤ 0.3`, hence `riemannZeta s ≠ 0` on
     `closedBall 1 0.3` and `‖logDeriv riemannZeta₁ s‖ ≤ 260` on `closedBall 1 0.25`.
   - `1 / 3 ≤ ‖riemannZeta (2 + t * I)‖` for all `t : ℝ`.
3. Blaschke-product + Borel–Carathéodory partial fraction bound for `logDeriv riemannZeta s`
   on `closedBall (2 + t * I) 1.02`, giving `|Z| ≤ 24 log(|t|+4)` and
   `‖logDeriv riemannZeta s + 1/(s-1) - ∑ m_ρ/(s-ρ)‖ ≤ 1200 log(|t|+4)`.
4. Classical `3 + 4 cos θ + cos (2 θ) = 2 (1 + cos θ)^2 ≥ 0` argument yielding explicit
   de la Vallée Poussin zero-free region (`c₀ = 1 / 120000`) and
   `‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (log (|s.im| + 4)) ^ 2` for `1/4 ≤ |s.im|` and
   `1 - c₀ / (2 * log (|s.im| + 4)) ≤ s.re ≤ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Complex Real Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace Erdos320Proofs

/-! ## Euler–Maclaurin continuation of `riemannZeta` to `{0 < s.re}` -/

/-- The Euler–Maclaurin remainder integral `∫_1^∞ {u} u^{-s-1} du`. -/
noncomputable def emInt (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)

lemma norm_ofReal_cpow_eq {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ = u ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hu w

lemma integrableOn_emIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith [Set.mem_Ioi.mp hu]))).continuousWithinAt
    exact hm1.mul hm2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
        norm_ofReal_cpow_eq hu_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le

lemma norm_emInt_le {s : ℂ} (hs : 0 < s.re) : ‖emInt s‖ ≤ 1 / s.re := by
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  calc ‖emInt s‖
      ≤ ∫ u in Ioi (1 : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) := by
        refine setIntegral_mono_on (integrableOn_emIntegrand hs).norm hdom measurableSet_Ioi ?_
        intro u hu
        have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
            norm_ofReal_cpow_eq hu_pos, show (-s - 1).re = -s.re - 1 by simp]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
        have : -s.re - 1 + 1 = -s.re := by ring
        rw [this]; ring

lemma differentiableOn_emInt : DifferentiableOn ℂ emInt {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ₀ : 0 < s₀.re := hs₀
  set ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hball_mem : ball s₀ ε ∈ 𝓝 s₀ := ball_mem_nhds s₀ hε
  let F : ℂ → ℝ → ℂ := fun s u => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u => -((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ)
  let bound : ℝ → ℝ := fun u => u ^ (-ε - 1) * Real.log u
  have hbound_int : IntegrableOn bound (Ioi 1) := by
    have hpow : IntegrableOn (fun u : ℝ => (2 / ε) * u ^ (-(ε / 2) - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hpow.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl hu_pos.ne')).mul
        (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := Set.mem_Ioi.mp hu
      have hu_pos : 0 < u := by linarith
      dsimp [bound]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.log_nonneg hu1.le))]
      have hlog : Real.log u ≤ (2 / ε) * u ^ (ε / 2) := by
        have := Real.log_le_rpow_div (x := u) (ε := ε / 2) hu_pos.le (by linarith)
        have heq : u ^ (ε / 2) / (ε / 2) = (2 / ε) * u ^ (ε / 2) := by field_simp
        linarith
      calc u ^ (-ε - 1) * Real.log u
          ≤ u ^ (-ε - 1) * ((2 / ε) * u ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hu_pos.le _)
        _ = (2 / ε) * (u ^ (-ε - 1) * u ^ (ε / 2)) := by ring
        _ = (2 / ε) * u ^ (-(ε / 2) - 1) := by
            rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := F) (F' := F') (bound := bound) hball_mem ?_ ?_ ?_ ?_ hbound_int ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hball_mem] with s _
    have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith [Set.mem_Ioi.mp hu]))).continuousWithinAt
    exact hm1.mul hm2
  · exact integrableOn_emIntegrand hσ₀
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => -((Int.fract u : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).neg.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s₀ - 1) * (Real.log u : ℂ)) (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u hu
      have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s₀ - 1)) u :=
        ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp; linarith))
      have h2 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) u :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')
      exact (h1.mul h2).continuousWithinAt
    exact (hm1.mul hm2).congr (.of_forall fun u => by dsimp [F']; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    have hu_pos : 0 < u := by linarith
    have hsre : ε ≤ s.re := by
      have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := abs_re_le_norm (s - s₀)
      have hb : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using mem_ball.mp hs
      dsimp [ε] at hb ⊢
      linarith [(abs_le.mp (hd.trans hb.le)).1]
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
        norm_ofReal_cpow_eq hu_pos, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu1.le),
        show (-s - 1).re = -s.re - 1 by simp]
    have hpow : u ^ (-s.re - 1) ≤ u ^ (-ε - 1) :=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    have hfr : Int.fract u ≤ 1 := (Int.fract_lt_one u).le
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    calc Int.fract u * u ^ (-s.re - 1) * Real.log u
        ≤ 1 * u ^ (-ε - 1) * Real.log u := by gcongr
      _ = u ^ (-ε - 1) * Real.log u := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hd_lin : HasDerivAt (fun z : ℂ => -z - 1) (-1) s :=
      (hasDerivAt_id s).neg.sub_const 1
    have hd_pow : HasDerivAt (fun z : ℂ => (u : ℂ) ^ (-z - 1))
        ((u : ℂ) ^ (-s - 1) * Complex.log (u : ℂ) * (-1)) s :=
      HasDerivAt.const_cpow hd_lin (Or.inl hne)
    have hd := hd_pow.const_mul ((Int.fract u : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    rw [← Complex.ofReal_log hu_pos.le]; ring

/-- Integral identity on each unit interval `[n, n+1]` for `s ≠ 0, 1`. -/
lemma emInt_unit_interval {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * ∫ u in (n : ℝ)..(n + 1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      -((n + 1 : ℂ) ^ (-s)) + ((n : ℂ) ^ (1 - s) - (n + 1 : ℂ) ^ (1 - s)) / (s - 1) := by
  have hcongr : ∫ u in (n : ℝ)..(n + 1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..(n + 1 : ℝ), ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (n + 1 : ℝ) := by
      rw [MeasureTheory.ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with u hu hmem
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hmem
    have hfloor : ⌊u⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hmem.1.le, by
      have hlt : u < (n : ℝ) + 1 := lt_of_le_of_ne hmem.2 hu
      exact_mod_cast hlt⟩
    simp [Int.fract, hfloor]
  rw [hcongr]
  -- Antiderivative G(u) = (u - n) * (-u^(-s)/s) - u^(1-s)/(s*(1-s))? Wait:
  -- d/du [-(u - n) * u^(-s) / s + u^(1-s) / (s * (1 - s))]
  --   = -u^(-s)/s + (u - n) * u^(-s-1) + u^(-s) / s = (u - n) * u^(-s-1)!
  let G : ℝ → ℂ := fun u =>
    -((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s) / s + (u : ℂ) ^ (1 - s) / (s * (1 - s))
  have hG_deriv : ∀ u ∈ Set.uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt G (((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hu
    have hu_pos : 0 < u := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, hu.1]
    have harg : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
      exact hasDerivAt_ofReal_cpow_const hu_pos.ne' (neg_ne_zero.mpr hs0)
    have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
      simpa [show (1 - s) - 1 = -s by ring] using
        hasDerivAt_ofReal_cpow_const hu_pos.ne' (sub_ne_zero.mpr hs1.symm)
    have hd_lin : HasDerivAt (fun x : ℝ => -((x : ℂ) - (n : ℂ))) (-1) u :=
      (hofR.sub_const (n : ℂ)).neg.congr_of_eventuallyEq (.of_forall fun _ => rfl)
    have hd_p1 : HasDerivAt (fun x : ℝ => -((x : ℂ) - (n : ℂ)) * (x : ℂ) ^ (-s) / s)
        (((-1) * (u : ℂ) ^ (-s) + -((u : ℂ) - (n : ℂ)) * ((-s) * (u : ℂ) ^ (-s - 1))) / s) u :=
      (hd_lin.mul hd1).div_const s
    have hd_p2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (s * (1 - s)))
        (((1 - s) * (u : ℂ) ^ (-s)) / (s * (1 - s))) u :=
      hd2.div_const (s * (1 - s))
    have hd := hd_p1.add hd_p2
    refine hd.congr_deriv ?_
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp; ring
  have hcont : ContinuousOn (fun u : ℝ => ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) (n + 1 : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hu
    have hu_pos : 0 < u := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, hu.1]
    exact (((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul
      (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp; linarith))))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont.intervalIntegrable]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp [G]
  push_cast
  field_simp
  ring

/-- **Euler–Maclaurin continuation formula**:
`riemannZeta s = s / (s - 1) - s * ∫_1^∞ {u} u^{-s-1} du` for all `s` with `0 < s.re` and `s ≠ 1`. -/
theorem riemannZeta_eq_em {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * emInt s := by
  have hgt1 : ∀ w : ℂ, 1 < w.re → riemannZeta w = w / (w - 1) - w * emInt w := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
    have hw1 : w ≠ 1 := fun h => by simp [h] at hw
    -- Partial sums of emInt from 1 to N+1
    have hpart : ∀ N : ℕ,
        w * ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) =
          w / (w - 1) - (∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w)) -
            ((N + 1 : ℂ) ^ (1 - w)) / (w - 1) := by
      intro N
      induction N with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, intervalIntegral.integral_same, mul_zero,
          Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow]
        have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        field_simp; simp [Complex.one_cpow]
      | succ m ih =>
        have hsplit : ∫ u in (1 : ℝ)..((m + 2 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) =
            (∫ u in (1 : ℝ)..((m + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1)) +
            (∫ u in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1)) := by
          symm
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))]
            exact (integrableOn_emIntegrand (by linarith)).mono_set fun u hu => Set.mem_Ioi.mpr hu.1
          · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))]
            exact (integrableOn_emIntegrand (by linarith)).mono_set fun u hu =>
              Set.mem_Ioi.mpr (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ m + 1)) hu.1)
        rw [hsplit, mul_add, ih]
        have hstep := emInt_unit_interval (n := m + 1) (by omega) hw0 hw1
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hstep
        rw [hstep]
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        push_cast
        have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
        field_simp; ring
    have ht_lhs : Tendsto (fun N : ℕ =>
        w * ∫ u in (1 : ℝ)..((N + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
        atTop (𝓝 (w * emInt w)) := by
      refine Tendsto.const_mul w ?_
      have h := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        (f := fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
        (integrableOn_emIntegrand (by linarith))
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h
    have ht_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w))
        atTop (𝓝 (riemannZeta w)) := by
      have hz' : HasSum (fun k : ℕ => if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w)) (riemannZeta w) := by
        rw [← LSeries_one_eq_riemannZeta hw]
        refine (LSeriesSummable_one_iff.mpr hw).LSeriesHasSum.congr_fun fun k => ?_
        by_cases hk : k = 0
        · simp [LSeries.term, hk]
        · simp [LSeries.term, hk, Complex.cpow_neg]
      have ht := hz'.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
      refine ht.congr fun N => ?_
      change ∑ k ∈ Finset.range (N + 2), (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w)) =
        ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w)
      have hset : (Finset.range (N + 2)).filter (fun k => k ≠ 0) = Finset.Icc 1 (N + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      calc ∑ k ∈ Finset.range (N + 2), (if k = 0 then (0 : ℂ) else (k : ℂ) ^ (-w))
          = ∑ k ∈ Finset.range (N + 2), (if k ≠ 0 then (k : ℂ) ^ (-w) else 0) :=
              Finset.sum_congr rfl fun k _ => by by_cases hk : k = 0 <;> simp [hk]
        _ = ∑ k ∈ (Finset.range (N + 2)).filter (fun k => k ≠ 0), (k : ℂ) ^ (-w) :=
              (Finset.sum_filter _ _).symm
        _ = ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℂ) ^ (-w) := by rw [hset]
    have ht_tail : Tendsto (fun N : ℕ => ((N + 1 : ℂ) ^ (1 - w)) / (w - 1)) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ (1 - w.re)) / ‖w - 1‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => (N + 1 : ℝ) ^ (1 - w.re)) atTop (𝓝 0) :=
          ((tendsto_rpow_neg_atTop (by linarith : 0 < w.re - 1)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).congr
            fun N => by
              change (((N + 1 : ℕ) : ℝ)) ^ (-(w.re - 1)) = (N + 1 : ℝ) ^ (1 - w.re)
              push_cast; rw [show -(w.re - 1) = 1 - w.re by ring]
        simpa using h1.div_const ‖w - 1‖
      refine squeeze_zero_norm (fun N => ?_) hnorm
      rw [norm_div, show (N + 1 : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          norm_ofReal_cpow_eq (by positivity), show (1 - w).re = 1 - w.re by simp]
      push_cast; exact le_rfl
    have ht_rhs := ((tendsto_const_nhds (x := w / (w - 1)).sub ht_sum).sub ht_tail)
    simp only [sub_zero] at ht_rhs
    have heq := tendsto_nhds_unique ht_lhs (ht_rhs.congr fun N => (hpart N).symm)
    rw [heq]; ring
  -- Analytic continuation to U = {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    let S₁ : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
    let S₂ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.im < 0}
    let S₃ : Set ℂ := {z : ℂ | 1 < z.re}
    let S₄ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
    have hS₁ : IsPreconnected S₁ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hS₂ : IsPreconnected S₂ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hS₃ : IsPreconnected S₃ := (convex_halfSpace_re_gt 1).isPreconnected
    have hS₄ : IsPreconnected S₄ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have h13 : IsPreconnected (S₁ ∪ S₃) :=
      IsPreconnected.union (2 + I) (by simp [S₁]) (by simp [S₃]) hS₁ hS₃
    have h132 : IsPreconnected (S₁ ∪ S₃ ∪ S₂) :=
      IsPreconnected.union (2 - I) (Or.inr (by simp [S₃])) (by simp [S₂]) h13 hS₂
    have h1324 : IsPreconnected (S₁ ∪ S₃ ∪ S₂ ∪ S₄) :=
      IsPreconnected.union ((1 / 2 : ℂ) + I) (Or.inl (Or.inl (by simp [S₁]))) (by simp [S₄]; norm_num) h132 hS₄
    have hUeq : U = S₁ ∪ S₃ ∪ S₂ ∪ S₄ := by
      ext z
      simp only [U, S₁, S₂, S₃, S₄, Set.mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hre, hne⟩
        rcases lt_trichotomy z.re 1 with hlt | heq | hgt
        · exact Or.inr ⟨hre, hlt⟩
        · have him : z.im ≠ 0 := fun h0 => hne (Complex.ext heq h0)
          rcases lt_or_gt_of_ne him with hneg | hpos
          · exact Or.inl (Or.inr ⟨hre, hneg⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hre, hpos⟩))
        · exact Or.inl (Or.inl (Or.inr hgt))
      · rintro (((⟨hre, hpos⟩ | hgt) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
        · exact ⟨hre, fun h => by simp [h] at hpos⟩
        · exact ⟨by linarith, fun h => by simp [h] at hgt⟩
        · exact ⟨hre, fun h => by simp [h] at hneg⟩
        · exact ⟨hre, fun h => by simp [h] at hlt⟩
    rw [hUeq]; exact h1324
  have hf_diff : DifferentiableOn ℂ riemannZeta U :=
    differentiableOn_riemannZeta.mono fun z hz => hz.2
  have hg_diff : DifferentiableOn ℂ (fun z => z / (z - 1) - z * emInt z) U := by
    refine (differentiableOn_id.div (differentiableOn_id.sub_const 1)
      (fun z (hz : z ∈ U) => sub_ne_zero.mpr hz.2)).sub
      (differentiableOn_id.mul (differentiableOn_emInt.mono fun z hz => hz.1))
  have hf_an : AnalyticOnNhd ℂ riemannZeta U := (analyticOnNhd_iff_differentiableOn hU_open).mpr hf_diff
  have hg_an : AnalyticOnNhd ℂ (fun z => z / (z - 1) - z * emInt z) U :=
    (analyticOnNhd_iff_differentiableOn hU_open).mpr hg_diff
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = z / (z - 1) - z * emInt z := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    have hre : 1 < z.re := by
      have hd : |z.re - 2| ≤ ‖z - 2‖ := by simpa using abs_re_le_norm (z - 2)
      have hb : ‖z - 2‖ < 1 / 2 := by simpa [dist_eq_norm] using mem_ball.mp hz
      linarith [(abs_le.mp (hd.trans hb.le)).1]
    exact hgt1 z hre
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn (by simp [U]) hfreq ⟨hs, h1⟩

/-! ## Explicit bounds on `riemannZeta₁` and `riemannZeta (2 + t * I)` -/

theorem riemannZeta₁_eq_em {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * emInt s := by
  by_cases h1 : s = 1
  · subst h1; simp
  · rw [show riemannZeta₁ s = (s - 1) * riemannZeta s by
          rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul],
        riemannZeta_eq_em hs h1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp

theorem norm_riemannZeta₁_le {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ ‖s‖ + 2 * ‖s‖ * ‖s - 1‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [riemannZeta₁_eq_em hs0]
  calc ‖s - s * (s - 1) * emInt s‖
      ≤ ‖s‖ + ‖s * (s - 1) * emInt s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖emInt s‖ := by simp only [norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by gcongr; exact norm_emInt_le hs0
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * 2 := by
        gcongr
        rw [div_le_iff₀ hs0]; linarith
    _ = ‖s‖ + 2 * ‖s‖ * ‖s - 1‖ := by ring

theorem norm_riemannZeta₁_sub_one_le {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    ‖riemannZeta₁ s - 1‖ ≤ 6 / 7 := by
  have hre_sub : |s.re - 1| ≤ 0.3 :=
    (show |s.re - 1| ≤ ‖s - 1‖ by simpa using abs_re_le_norm (s - 1)).trans hs
  have hsre : 0.7 ≤ s.re := by linarith [(abs_le.mp hre_sub).1]
  have hs_norm : ‖s‖ ≤ 1.3 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 0.3 + 1 := by simpa using hs
      _ = 1.3 := by norm_num
  rw [riemannZeta₁_eq_em (by linarith)]
  calc ‖s - s * (s - 1) * emInt s - 1‖
      = ‖(s - 1) * (1 - s * emInt s)‖ := by ring_nf
    _ = ‖s - 1‖ * ‖1 - s * emInt s‖ := norm_mul _ _
    _ ≤ ‖s - 1‖ * (1 + ‖s‖ * ‖emInt s‖) := by
        gcongr
        calc ‖1 - s * emInt s‖ ≤ ‖(1 : ℂ)‖ + ‖s * emInt s‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ * ‖emInt s‖ := by simp
    _ ≤ 0.3 * (1 + 1.3 * (1 / 0.7)) := by
        have hem : ‖emInt s‖ ≤ 1 / 0.7 := (norm_emInt_le (by linarith)).trans
          (one_div_le_one_div_of_le (by norm_num) hsre)
        gcongr
    _ = 6 / 7 := by norm_num

theorem riemannZeta₁_ne_zero_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    riemannZeta₁ s ≠ 0 := by
  intro h0
  have hb := norm_riemannZeta₁_sub_one_le hs
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  norm_num at hb

theorem riemannZeta_ne_zero_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.3) :
    riemannZeta s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero
  · rw [riemannZeta_eq_inv_sub_mul h1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1)) (riemannZeta₁_ne_zero_near_one hs)

theorem norm_logDeriv_riemannZeta₁_le_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 0.25) :
    ‖logDeriv riemannZeta₁ s‖ ≤ 260 := by
  have hlow : (1 : ℝ) / 7 ≤ ‖riemannZeta₁ s‖ := by
    have hb := norm_riemannZeta₁_sub_one_le (by linarith : ‖s - 1‖ ≤ 0.3)
    have hle : ‖(1 : ℂ)‖ ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖riemannZeta₁ s - (riemannZeta₁ s - 1)‖ := by ring_nf
        _ ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - 1‖ := norm_sub_le _ _
    simp only [norm_one] at hle; linarith
  have hderiv : ‖deriv riemannZeta₁ s‖ ≤ (13 / 7) / 0.05 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 0.05)
      differentiable_riemannZeta₁.diffContOnCl fun w hw => ?_
    have hws : ‖w - s‖ = 0.05 := by simpa [mem_sphere_iff_norm] using hw
    have hw1 : ‖w - 1‖ ≤ 0.3 := by
      calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
        _ ≤ 0.05 + 0.25 := by linarith
        _ = 0.3 := by norm_num
    have hb := norm_riemannZeta₁_sub_one_le hw1
    calc ‖riemannZeta₁ w‖ = ‖(riemannZeta₁ w - 1) + 1‖ := by ring_nf
      _ ≤ ‖riemannZeta₁ w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 6 / 7 + 1 := by simpa using hb
      _ = 13 / 7 := by norm_num
  rw [logDeriv_apply, norm_div]
  calc ‖deriv riemannZeta₁ s‖ / ‖riemannZeta₁ s‖
      ≤ ((13 / 7) / 0.05) / (1 / 7) := by
        exact div_le_div₀ (by norm_num) hderiv (by norm_num) hlow
    _ = 260 := by norm_num

lemma logDeriv_riemannZeta₁_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta₁ s = logDeriv riemannZeta s + 1 / (s - 1) := by
  have heq : riemannZeta₁ =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [compl_singleton_mem_nhds hs] with w hw
    rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
  have hd : deriv riemannZeta₁ s = deriv (fun w => (w - 1) * riemannZeta w) s := heq.deriv_eq
  have hmul_ld := logDeriv_mul (f := fun w : ℂ => w - 1) (g := riemannZeta) s (sub_ne_zero.mpr hs) hz
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs)
  rw [logDeriv_apply, hd, heq.self_of_nhds, ← logDeriv_apply]
  change logDeriv ((fun w : ℂ => w - 1) * riemannZeta) s = _
  rw [hmul_ld]
  have h1 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'']
  rw [h1, add_comm]

theorem norm_riemannZeta_two_ge (t : ℝ) : (1 : ℝ) / 3 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hre : 1 < (2 + t * I).re := by simp
  have hhas : HasSum (fun n : ℕ => LSeries.term 1 (2 + t * I) n) (riemannZeta (2 + t * I)) := by
    rw [← LSeries_one_eq_riemannZeta hre]
    exact (LSeriesSummable_one_iff.mpr hre).LSeriesHasSum
  have hsum_norm : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have htail_has : HasSum (fun n : ℕ => LSeries.term 1 (2 + t * I) (n + 2))
      (riemannZeta (2 + t * I) - 1) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hhas
    have hinit : ∑ i ∈ Finset.range 2, LSeries.term 1 (2 + t * I) i = 1 := by
      simp [Finset.sum_range_succ, LSeries.term]
    simpa [hinit] using h1
  have htail_real : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hsum_norm
    have hinit : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      simp [Finset.sum_range_succ]
    convert h1 using 1
    rw [hinit]
  have hnorm_tail : ‖riemannZeta (2 + t * I) - 1‖ ≤ π ^ 2 / 6 - 1 := by
    have hbd : ∀ n : ℕ, ‖LSeries.term 1 (2 + t * I) (n + 2)‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      simp only [LSeries.term, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Pi.one_apply, one_div, norm_inv]
      rw [Complex.norm_natCast_cpow_of_pos (by omega), show (2 + t * I).re = 2 by simp, Real.rpow_two]
    calc ‖riemannZeta (2 + t * I) - 1‖
        ≤ ∑' n : ℕ, ‖LSeries.term 1 (2 + t * I) (n + 2)‖ := by
            rw [← htail_has.tsum_eq]
            exact norm_tsum_le_tsum_norm (htail_real.summable.of_norm_bounded fun n => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd n)
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
            Summable.tsum_le_tsum hbd
              (htail_real.summable.of_norm_bounded fun n => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd n)
              htail_real.summable
      _ = π ^ 2 / 6 - 1 := htail_real.tsum_eq
  have hpi : π < 3.15 := Real.pi_lt_d2
  have htri : 1 - ‖riemannZeta (2 + t * I) - 1‖ ≤ ‖riemannZeta (2 + t * I)‖ := by
    have hle : ‖(1 : ℂ)‖ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖riemannZeta (2 + t * I) - (riemannZeta (2 + t * I) - 1)‖ := by ring_nf
        _ ≤ ‖riemannZeta (2 + t * I)‖ + ‖riemannZeta (2 + t * I) - 1‖ := norm_sub_le _ _
    simp only [norm_one] at hle; linarith
  nlinarith [Real.pi_pos]

/-! ## Blaschke product and Borel–Carathéodory partial fraction -/

/-- Blaschke factor vanishing to a pole at `ρ`, with modulus `1` on `sphere s₀ R`. -/
noncomputable def blaschke (s₀ : ℂ) (R : ℝ) (ρ s : ℂ) : ℂ :=
  ((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / ((R : ℂ) * (s - ρ))

lemma norm_blaschke_on_sphere {s₀ ρ s : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R)
    (hs : ‖s - s₀‖ = R) : ‖blaschke s₀ R ρ s‖ = 1 := by
  have hsρ : s - ρ ≠ 0 := by
    intro h0; have : s = ρ := sub_eq_zero.mp h0; subst this; linarith
  have hden_ne : (R : ℂ) * (s - ρ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hsρ
  dsimp [blaschke]
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
  set a : ℂ := ρ - s₀
  set w : ℂ := s - s₀
  have hsw : s - ρ = w - a := by dsimp [w, a]; ring
  rw [hsw]
  have hsq : ‖(R : ℂ) ^ 2 - star a * w‖ ^ 2 = ‖(R : ℂ) * (w - a)‖ ^ 2 := by
    have hw_sq : starRingEnd ℂ w * w = (R : ℂ) ^ 2 := by
      have : normSq w = R ^ 2 := by rw [← Complex.sq_norm, hs]
      rw [mul_comm, Complex.mul_conj, ← Complex.ofReal_pow, this]
    have hl : (((‖(R : ℂ) ^ 2 - star a * w‖ ^ 2 : ℝ) : ℂ)) =
        starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := by
      rw [star_def]
      calc (((‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w‖ ^ 2 : ℝ) : ℂ))
          = ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := by
              rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
        _ = starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := mul_comm _ _
    have hr : (((‖(R : ℂ) * (w - a)‖ ^ 2 : ℝ) : ℂ)) =
        starRingEnd ℂ ((R : ℂ) * (w - a)) * ((R : ℂ) * (w - a)) := by
      calc (((‖(R : ℂ) * (w - a)‖ ^ 2 : ℝ) : ℂ))
          = ((R : ℂ) * (w - a)) * starRingEnd ℂ ((R : ℂ) * (w - a)) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = starRingEnd ℂ ((R : ℂ) * (w - a)) * ((R : ℂ) * (w - a)) := mul_comm _ _
    apply Complex.ofReal_injective
    rw [hl, hr]
    simp only [map_sub, map_mul, map_pow, starRingEnd_self_apply, Complex.conj_ofReal]
    calc ((R : ℂ) ^ 2 - a * starRingEnd ℂ w) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w)
        = (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w - a * starRingEnd ℂ w) +
            (starRingEnd ℂ w * w) * (a * starRingEnd ℂ a) := by ring
      _ = (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ a * w - a * starRingEnd ℂ w +
            a * starRingEnd ℂ a) := by rw [hw_sq]; ring
      _ = (R : ℂ) ^ 2 * (starRingEnd ℂ w * w - starRingEnd ℂ a * w - a * starRingEnd ℂ w +
            a * starRingEnd ℂ a) := by rw [hw_sq]
      _ = (R : ℂ) * (starRingEnd ℂ w - starRingEnd ℂ a) * ((R : ℂ) * (w - a)) := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma blaschke_num_ne_zero {s₀ ρ s : ℂ} {R : ℝ} (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R)
    (hs : ‖s - s₀‖ ≤ R) : (R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = star (ρ - s₀) * (s - s₀) := sub_eq_zero.mp h0
  have hnorm : R ^ 2 = ‖ρ - s₀‖ * ‖s - s₀‖ := by
    have := congrArg (‖·‖) heq
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, star_def, Complex.norm_conj] at this
    exact this
  nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (s - s₀)]

lemma blaschke_center_norm_ge {s₀ ρ : ℂ} {R r : ℝ} (hR : 0 < R) (_hr : 0 < r)
    (hρ : ‖ρ - s₀‖ ≤ r) (hρ_ne : ρ ≠ s₀) :
    R / r ≤ ‖blaschke s₀ R ρ s₀‖ := by
  dsimp [blaschke]
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hd : 0 < ‖ρ - s₀‖ := by rw [norm_sub_rev]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne.symm)
  rw [show R ^ 2 / (R * ‖s₀ - ρ‖) = R / ‖ρ - s₀‖ by rw [norm_sub_rev]; field_simp]
  exact div_le_div_of_nonneg_left hR.le hd hρ

/-- Factor out all zeros of an entire function `f` in `closedBall s₀ r_Z` using Blaschke factors. -/
lemma factor_zeros_blaschke (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s₀ : ℂ) (R r_Z : ℝ)
    (hr : 0 < r_Z) (hrR : r_Z < R) (Z : Finset ℂ)
    (hZ_mem : ∀ ρ ∈ Z, ‖ρ - s₀‖ ≤ r_Z)
    (hZ_eq : ∀ s : ℂ, ‖s - s₀‖ ≤ r_Z → (f s = 0 ↔ s ∈ Z))
    (hZ_ord_fin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball s₀ R) ∧
      ContinuousOn F (closedBall s₀ R) ∧
      (∀ s ∈ closedBall s₀ R, s ∉ Z →
        F s = f s * ∏ ρ ∈ Z, (blaschke s₀ R ρ s) ^ analyticOrderNatAt f ρ) ∧
      (∀ s ∈ closedBall s₀ r_Z, F s ≠ 0) := by
  have hR : 0 < R := by linarith
  -- Prove by induction on any subset T ⊆ Z that we can factor out T!
  have hind : ∀ T : Finset ℂ, T ⊆ Z →
      ∃ F : ℂ → ℂ,
        Differentiable ℂ F ∧
        (∀ s : ℂ, s ∉ T → F s = f s * ∏ ρ ∈ T, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) ∧
        (∀ s ∈ T, F s ≠ 0) ∧
        (∀ s : ℂ, s ∉ T → (F s = 0 ↔ f s = 0)) := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      intro _
      exact ⟨f, hf, fun s _ => by simp, fun s hs => by simp at hs, fun s _ => Iff.rfl⟩
    | cons a T ha ih =>
      intro hsub
      have haZ : a ∈ Z := hsub (Finset.mem_cons_self _ _)
      have hTsub : T ⊆ Z := fun x hx => hsub (Finset.mem_cons_of_mem hx)
      obtain ⟨G, hG_diff, hG_eq, hG_neT, hG_zero⟩ := ih hTsub
      have hG_an : AnalyticAt ℂ G a :=
        ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG_diff.differentiableOn) a trivial
      have hf_an : AnalyticAt ℂ f a :=
        ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hf.differentiableOn) a trivial
      have ha_notT : a ∉ T := ha
      set m : ℕ := analyticOrderNatAt f a
      -- Near a, G(s) = f(s) * P(s) where P(a) ≠ 0, so analyticOrderAt G a = m
      let P : ℂ → ℂ := fun s => ∏ ρ ∈ T, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ
      have hP_ne : ∀ ρ ∈ T, a - ρ ≠ 0 := fun ρ hρ => sub_ne_zero.mpr fun h => ha (h ▸ hρ)
      have hP_an : AnalyticAt ℂ P a := by
        have hpa : ∀ S : Finset ℂ, (∀ ρ ∈ S, a - ρ ≠ 0) →
            AnalyticAt ℂ (fun s => ∏ ρ ∈ S, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) a := by
          intro S
          induction S using Finset.cons_induction with
          | empty => intro _; simpa using analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ))
          | cons b S hb ih =>
            intro hne
            have h1 : AnalyticAt ℂ (fun s : ℂ => (s - b)⁻¹ ^ analyticOrderNatAt f b) a :=
              ((analyticAt_id.sub analyticAt_const).inv (hne b (Finset.mem_cons_self _ _))).pow _
            have h2 := ih fun ρ hρ => hne ρ (Finset.mem_cons_of_mem hρ)
            exact (h1.mul h2).congr (.of_forall fun s => by
              rw [Pi.mul_apply]; dsimp only; rw [Finset.prod_cons])
        exact hpa T hP_ne
      have hP_a_ne : P a ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (inv_ne_zero (hP_ne ρ hρ))
      have hG_near : G =ᶠ[𝓝 a] f * P := by
        have hopen : IsOpen (↑T : Set ℂ)ᶜ := T.finite_toSet.isClosed.isOpen_compl
        filter_upwards [hopen.mem_nhds ha_notT] with s hs
        exact hG_eq s hs
      have hord_eq : analyticOrderAt G a = (m : ℕ∞) := by
        rw [analyticOrderAt_congr hG_near, analyticOrderAt_mul hf_an hP_an,
            hP_an.analyticOrderAt_eq_zero.mpr hP_a_ne, add_zero,
            ← Nat.cast_analyticOrderNatAt (hZ_ord_fin a haZ)]
      obtain ⟨H, hH_an, hH_ne, hG_fact⟩ := hG_an.analyticOrderAt_eq_natCast.mp hord_eq
      -- Extend H globally as F(s) = if s = a then H s else G s / (s - a)^m
      let F : ℂ → ℂ := fun s => if s = a then H s else G s * (s - a)⁻¹ ^ m
      have hF_near : F =ᶠ[𝓝 a] H := by
        filter_upwards [hG_fact] with s hs
        dsimp [F]
        split_ifs with h
        · subst h; rfl
        · dsimp only [smul_eq_mul] at hs
          have hne : (s - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
          rw [hs, inv_pow]; field_simp
      have hF_diff : Differentiable ℂ F := by
        intro s
        by_cases hsa : s = a
        · subst hsa
          exact (hH_an.congr hF_near.symm).differentiableAt
        · have hne : s - a ≠ 0 := sub_ne_zero.mpr hsa
          have hloc : F =ᶠ[𝓝 s] fun w => G w * (w - a)⁻¹ ^ m := by
            filter_upwards [compl_singleton_mem_nhds hsa] with w hw
            have hwa : w ≠ a := hw
            simp [F, hwa]
          exact (((hG_diff s).mul (((differentiableAt_id.sub_const a).inv hne).pow m)).congr_of_eventuallyEq hloc)
      refine ⟨F, hF_diff, ?_, ?_, ?_⟩
      · intro s hs
        have hsa : s ≠ a := fun h => hs (by subst h; exact Finset.mem_cons_self _ _)
        have hsT : s ∉ T := fun h => hs (Finset.mem_cons_of_mem h)
        dsimp [F]; rw [ite_eq_right hsa, hG_eq s hsT, Finset.prod_cons]; ring
      · intro s hs
        rcases Finset.mem_cons.mp hs with rfl | hsT
        · simp [F, hH_ne]
        · have hsa : s ≠ a := fun h => ha (h ▸ hsT)
          dsimp [F]; rw [ite_eq_right hsa]
          exact mul_ne_zero (hG_neT s hsT) (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hsa)))
      · intro s hs
        have hsa : s ≠ a := fun h => hs (by subst h; exact Finset.mem_cons_self _ _)
        have hsT : s ∉ T := fun h => hs (Finset.mem_cons_of_mem h)
        dsimp [F]; rw [ite_eq_right hsa, mul_eq_zero]
        have hne : (s - a)⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hsa))
        rw [hG_zero s hsT]
        exact ⟨fun h => h.resolve_right hne, Or.inl⟩
  obtain ⟨F₀, hF₀_diff, hF₀_eq, hF₀_neZ, hF₀_zero⟩ := hind Z (Finset.Subset.refl Z)
  let N : ℂ → ℂ := fun s =>
    ∏ ρ ∈ Z, (((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ
  let F : ℂ → ℂ := fun s => F₀ s * N s
  have hN_diff : Differentiable ℂ N := fun s => by
    have hprod_d : ∀ T : Finset ℂ, DifferentiableAt ℂ
        (fun w => ∏ ρ ∈ T, (((R : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ) s := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp [differentiableAt_const]
      | cons b T hb ih =>
        have hd_b : DifferentiableAt ℂ
            (fun w => (((R : ℂ) ^ 2 - star (b - s₀) * (w - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f b) s :=
          (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))).div_const _).pow _
        exact (hd_b.mul ih).congr_of_eventuallyEq (.of_forall fun w => by
          dsimp only
          rw [Finset.prod_cons, Pi.mul_apply])
    exact hprod_d Z
  have hF_diff : Differentiable ℂ F := hF₀_diff.mul hN_diff
  refine ⟨F, hF_diff.differentiableOn, hF_diff.continuous.continuousOn, ?_, ?_⟩
  · intro s _ hsZ
    dsimp [F, N]; rw [hF₀_eq s hsZ]
    have hprod_eq :
        (∏ ρ ∈ Z, (s - ρ)⁻¹ ^ analyticOrderNatAt f ρ) *
        (∏ ρ ∈ Z, (((R : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) / (R : ℂ)) ^ analyticOrderNatAt f ρ) =
        ∏ ρ ∈ Z, (blaschke s₀ R ρ s) ^ analyticOrderNatAt f ρ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_pow]; congr 1
      dsimp [blaschke]; rw [div_mul_eq_div_div]; ring
    simp only [star_def] at hprod_eq
    rw [mul_assoc, hprod_eq]
  · intro s hs
    have hsr : ‖s - s₀‖ ≤ r_Z := by simpa [mem_closedBall, dist_eq_norm] using hs
    have hN_ne : N s ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr hR.ne'))
      exact blaschke_num_ne_zero hR (lt_of_le_of_lt (hZ_mem ρ hρ) hrR) (hsr.trans hrR.le)
    refine mul_ne_zero ?_ hN_ne
    by_cases hsZ : s ∈ Z
    · exact hF₀_neZ s hsZ
    · intro h0
      have hfz := (hF₀_zero s hsZ).mp h0
      exact hsZ ((hZ_eq s hsr).mp hfz)

/-- Finite set of zeros of `riemannZeta` in `closedBall (2 + t * I) 1.2`. -/
noncomputable def zetaZerosFin (t : ℝ) : Finset ℂ :=
  ((isCompact_closedBall ((2 : ℂ) + (t : ℂ) * I) 1.2).inter_riemannZetaZeros_finite).toFinset

lemma mem_zetaZerosFin {t : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosFin t ↔ ‖ρ - (2 + (t : ℂ) * I)‖ ≤ 1.2 ∧ riemannZeta ρ = 0 := by
  unfold zetaZerosFin
  rw [Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_riemannZetaZeros]

/-- **Blaschke + Borel–Carathéodory partial fraction bound** for `logDeriv riemannZeta`
on `closedBall (2 + t * I) 1.02` for ALL `t : ℝ`! -/
theorem partial_fraction_logDeriv_zeta (t : ℝ) :
    let s₀ : ℂ := 2 + t * I
    let Z : Finset ℂ := zetaZerosFin t
    (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) ≤ 24 * Real.log (|t| + 4) ∧
    (∀ s : ℂ, ‖s - s₀‖ ≤ 1.02 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s + 1 / (s - 1) -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
        1200 * Real.log (|t| + 4)) := by
  intro s₀ Z
  have hL_ge : Real.log 4 ≤ Real.log (|t| + 4) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL_pos : 0 < Real.log (|t| + 4) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge
  have hZ_mem : ∀ ρ ∈ Z, ‖ρ - s₀‖ ≤ 1.2 := fun ρ hρ => (mem_zetaZerosFin.mp hρ).1
  have hZ_eq : ∀ s : ℂ, ‖s - s₀‖ ≤ 1.2 → (riemannZeta₁ s = 0 ↔ s ∈ Z) := fun s hs => by
    rw [mem_zetaZerosFin]
    constructor
    · intro h0
      refine ⟨hs, ?_⟩
      have hne1 : s ≠ 1 := fun h => by subst h; simp at h0
      rw [riemannZeta_eq_inv_sub_mul hne1, h0, mul_zero]
    · rintro ⟨_, hz⟩
      have hne1 : s ≠ 1 := fun h => by subst h; exact riemannZeta_one_ne_zero hz
      rw [riemannZeta_eq_inv_sub_mul hne1, mul_eq_zero] at hz
      exact hz.resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
  have hZ_ord_fin : ∀ ρ ∈ Z, analyticOrderAt riemannZeta₁ ρ ≠ ⊤ := fun ρ _ htop => by
    have heq : riemannZeta₁ =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn riemannZeta₁ 0 univ :=
      ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        differentiable_riemannZeta₁.differentiableOn).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ trivial heq
    have := hall (Set.mem_univ (1 : ℂ)); simp at this
  obtain ⟨F, hF_diff, hF_cont, hF_eq, hF_ne⟩ :=
    factor_zeros_blaschke riemannZeta₁ differentiable_riemannZeta₁ s₀ 1.4 1.2
      (by norm_num) (by norm_num) Z hZ_mem hZ_eq hZ_ord_fin
  let M : ℝ := Real.log (9 * (|t| + 4) ^ 2)
  have hM_le : M ≤ 3.6 * Real.log (|t| + 4) := by
    dsimp [M]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hlog9 : Real.log (9 : ℝ) ≤ 1.6 * Real.log 4 := by
      have h9 : (9 : ℝ) < 4 ^ (1.6 : ℝ) := by
        have : (9 : ℝ) ^ 5 < (4 ^ (8 : ℕ)) := by norm_num
        have h1 : (9 : ℝ) ^ (5 : ℝ) < (4 : ℝ) ^ (8 : ℝ) := by exact_mod_cast this
        calc (9 : ℝ) = ((9 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ < ((4 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 5) :=
                Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
          _ = 4 ^ (1.6 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      calc Real.log 9 ≤ Real.log (4 ^ (1.6 : ℝ)) := Real.log_le_log (by norm_num) h9.le
        _ = 1.6 * Real.log 4 := Real.log_rpow (by norm_num) _
    linarith
  have hM_pos : 0 < M := Real.log_pos (by nlinarith [abs_nonneg t])
  -- Upper bound on frontier sphere(s₀, 1.4), extended to closedBall(s₀, 1.4) by maximum modulus
  have hF_bd : ∀ s ∈ closedBall s₀ 1.4, ‖F s‖ ≤ 3 * (|t| + 4) ^ 2 := fun s hs => by
    have hcl : s ∈ closure (ball s₀ 1.4) := by rwa [closure_ball s₀ (by norm_num)]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (DiffContOnCl.mk hF_diff (by rwa [closure_ball s₀ (by norm_num)])) ?_ hcl
    intro s hs
    have hsn : ‖s - s₀‖ = 1.4 := by
      rw [frontier_ball s₀ (by norm_num), mem_sphere_iff_norm] at hs; exact hs
    have hs_mem : s ∈ closedBall s₀ 1.4 := by simp [mem_closedBall, dist_eq_norm, hsn]
    have hs_notZ : s ∉ Z := fun h => by linarith [hZ_mem s h]
    rw [hF_eq s hs_mem hs_notZ, norm_mul, norm_prod]
    have hB1 : ∏ ρ ∈ Z, ‖blaschke s₀ 1.4 ρ s‖ ^ analyticOrderNatAt riemannZeta₁ ρ = 1 :=
      Finset.prod_eq_one fun ρ hρ => by
        rw [norm_blaschke_on_sphere (by norm_num) (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) hsn, one_pow]
    simp_rw [norm_pow]
    rw [hB1, mul_one]
    have hsre : (1 : ℝ) / 2 ≤ s.re := by
      have hd : |s.re - 2| ≤ ‖s - s₀‖ := by simpa [s₀] using abs_re_le_norm (s - s₀)
      linarith [(abs_le.mp (hd.trans hsn.le)).1]
    have hs_norm : ‖s‖ ≤ |t| + 4 := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖2 + (t : ℂ) * I‖ := norm_add_le _ _
        _ ≤ 1.4 + (‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖) := by linarith [norm_add_le (2 : ℂ) ((t : ℂ) * I)]
        _ = 1.4 + (2 + |t|) := by simp
        _ ≤ |t| + 4 := by linarith
    have hs1_norm : ‖s - 1‖ ≤ |t| + 4 := by
      calc ‖s - 1‖ = ‖(s - s₀) + (s₀ - 1)‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖1 + (t : ℂ) * I‖ := by
            simpa [s₀, show (2 : ℂ) + t * I - 1 = 1 + t * I by ring] using norm_add_le (s - s₀) (s₀ - 1)
        _ ≤ 1.4 + (‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖) := by linarith [norm_add_le (1 : ℂ) ((t : ℂ) * I)]
        _ = 1.4 + (1 + |t|) := by simp
        _ ≤ |t| + 4 := by linarith
    have hzh := norm_riemannZeta₁_le hsre
    nlinarith [abs_nonneg t, norm_nonneg s, norm_nonneg (s - 1)]
  -- Lower bound on ‖F s₀‖
  have hs₀_notZ : s₀ ∉ Z := fun h => by
    have hz := (hZ_eq s₀ (by simp; norm_num)).mpr h
    have hne1 : s₀ ≠ 1 := fun heq => by
      have := congrArg Complex.re heq; simp [s₀] at this
    exact riemannZeta_ne_zero_of_one_le_re (by rw [show s₀.re = 2 by simp [s₀]]; norm_num)
      (by rw [riemannZeta_eq_inv_sub_mul hne1, hz, mul_zero])
  set N_Z : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)
  have hFs₀_ge : (1 : ℝ) / 3 * (7 / 6 : ℝ) ^ N_Z ≤ ‖F s₀‖ := by
    rw [hF_eq s₀ (mem_closedBall_self (by norm_num)) hs₀_notZ, norm_mul, norm_prod]
    have hs₀1 : 1 ≤ ‖s₀ - 1‖ := by
      have := abs_re_le_norm (s₀ - 1); simp [s₀] at this; norm_num at this; exact this
    have hz1_ge : (1 : ℝ) / 3 ≤ ‖riemannZeta₁ s₀‖ := by
      have hne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this
      rw [show riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ by
            rw [riemannZeta_eq_inv_sub_mul hne1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne1), one_mul],
          norm_mul]
      calc (1 : ℝ) / 3 = 1 * (1 / 3) := by ring
        _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ :=
            mul_le_mul hs₀1 (norm_riemannZeta_two_ge t) (by norm_num) (norm_nonneg _)
    have hB_ge : (7 / 6 : ℝ) ^ N_Z ≤ ∏ ρ ∈ Z, ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := by
      have hrpow_sum : (7 / 6 : ℝ) ^ (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) =
          ∏ ρ ∈ Z, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) := by
        induction Z using Finset.cons_induction with
        | empty => simp
        | cons b T hb ih => rw [Finset.sum_cons, Finset.prod_cons, Real.rpow_add (by norm_num), ih]
      have hB_elem : ∀ ρ ∈ Z, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) ≤
          ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := fun ρ hρ => by
        rw [Real.rpow_natCast, norm_pow]
        have hρ_ne : ρ ≠ s₀ := fun h => hs₀_notZ (h ▸ hρ)
        have h1 : (7 : ℝ) / 6 ≤ ‖blaschke s₀ 1.4 ρ s₀‖ := by
          have := blaschke_center_norm_ge (by norm_num : (0 : ℝ) < 1.4) (by norm_num : (0 : ℝ) < 1.2)
            (hZ_mem ρ hρ) hρ_ne
          norm_num at this
          rwa [show (1.4 : ℝ) = 7 / 5 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) h1 _
      have hprod_mono : ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ∈ Z) →
          ∏ ρ ∈ T, (7 / 6 : ℝ) ^ (analyticOrderNatAt riemannZeta₁ ρ : ℝ) ≤
            ∏ ρ ∈ T, ‖blaschke s₀ 1.4 ρ s₀ ^ analyticOrderNatAt riemannZeta₁ ρ‖ := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons b T hb ih =>
          intro hsub
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hB_elem b (hsub b (Finset.mem_cons_self _ _)))
            (ih fun ρ hρ => hsub ρ (Finset.mem_cons_of_mem hρ))
            (Finset.prod_nonneg fun _ _ => by positivity) (norm_nonneg _)
      rw [show N_Z = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) from rfl, hrpow_sum]
      exact hprod_mono Z fun _ h => h
    exact mul_le_mul hz1_ge hB_ge (by positivity) (norm_nonneg _)
  have hFs₀_ge_third : (1 : ℝ) / 3 ≤ ‖F s₀‖ := by
    have hN_nn : 0 ≤ N_Z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hpow : 1 ≤ (7 / 6 : ℝ) ^ N_Z := Real.one_le_rpow (by norm_num) hN_nn
    linarith
  have hNZ_bound : N_Z ≤ 24 * Real.log (|t| + 4) := by
    have h1 : (1 : ℝ) / 3 * (7 / 6 : ℝ) ^ N_Z ≤ 3 * (|t| + 4) ^ 2 :=
      hFs₀_ge.trans (hF_bd s₀ (mem_closedBall_self (by norm_num)))
    have h2 : (7 / 6 : ℝ) ^ N_Z ≤ 9 * (|t| + 4) ^ 2 := by linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7 / 6)] at hlog
    have hlog76 : (0.15 : ℝ) < Real.log (7 / 6 : ℝ) := by
      have hb := log_one_add_div_one_sub_bounds (t := (1 : ℝ) / 13) (by norm_num) (by norm_num)
      rw [show ((1 : ℝ) + 1 / 13) / (1 - 1 / 13) = 7 / 6 by norm_num] at hb
      have hnum : (0.15 : ℝ) < 2 * ((1 : ℝ) / 13 + ((1 : ℝ) / 13) ^ 3 / 3 + ((1 : ℝ) / 13) ^ 5 / 5 + ((1 : ℝ) / 13) ^ 7 / 7) := by
        norm_num
      linarith [hb.1]
    have hlogM : N_Z * 0.15 ≤ M := by
      have hN_nn : 0 ≤ N_Z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      nlinarith
    linarith [hM_le]
  refine ⟨hNZ_bound, fun s hs hne1 hzs => ?_⟩
  -- Construct holomorphic log g of F / F s₀ on ball s₀ 1.2 with g s₀ = 0
  have hF_ball_diff : DifferentiableOn ℂ F (ball s₀ 1.2) :=
    hF_diff.mono (ball_subset_ball (by norm_num))
  have hF_ball_ne : ∀ w ∈ ball s₀ 1.2, F w ≠ 0 :=
    fun w hw => hF_ne w (ball_subset_closedBall hw)
  have hld_diff : DifferentiableOn ℂ (logDeriv F) (ball s₀ 1.2) := by
    have hd1 : DifferentiableOn ℂ (deriv F) (ball s₀ 1.2) :=
      (hF_ball_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
    exact hd1.div hF_ball_diff hF_ball_ne
  obtain ⟨g, hg_zero, hg_deriv⟩ := hld_diff.isExactOn_ball.with_val_at s₀ 0
  have hg_exp : ∀ w ∈ ball s₀ 1.2, F w / F s₀ = Complex.exp (g w) := by
    let q : ℂ → ℂ := fun w => F w * Complex.exp (-g w)
    have hq_diff : DifferentiableOn ℂ q (ball s₀ 1.2) := by
      refine hF_ball_diff.mul ?_
      intro w hw
      exact ((hg_deriv w hw).neg.cexp).differentiableAt.differentiableWithinAt
    have hq_d0 : ∀ w ∈ ball s₀ 1.2, deriv q w = 0 := by
      intro w hw
      have hFw : HasDerivAt F (deriv F w) w := (hF_ball_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hgw : HasDerivAt g (logDeriv F w) w := hg_deriv w hw
      have hd : HasDerivAt q (deriv F w * Complex.exp (-g w) + F w * (Complex.exp (-g w) * -logDeriv F w)) w :=
        hFw.mul hgw.neg.cexp
      rw [hd.deriv, logDeriv_apply]
      have hne := hF_ball_ne w hw
      field_simp; ring
    have hq_const : ∀ w ∈ ball s₀ 1.2, q w = q s₀ := by
      intro w hw
      exact (convex_ball s₀ 1.2).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hq_diff
        (fun z hz => by
          have := hq_d0 z hz
          rw [fderivWithin_of_isOpen isOpen_ball hz]
          ext; simp [fderiv_eq_smul_deriv, this]) hw (mem_ball_self (by norm_num))
    intro w hw
    have h1 := hq_const w hw
    dsimp [q] at h1
    rw [hg_zero, neg_zero, Complex.exp_zero, mul_one] at h1
    have hFs₀_ne : F s₀ ≠ 0 := hF_ne s₀ (mem_closedBall_self (by norm_num))
    rw [div_eq_iff hFs₀_ne, ← h1]
    calc F w = F w * (Complex.exp (-g w) * Complex.exp (g w)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (g w) * (F w * Complex.exp (-g w)) := by ring
  -- Apply Borel–Carathéodory on ball 0 1.19
  have hre_g : ∀ z ∈ ball (0 : ℂ) 1.19, (g (s₀ + z)).re ≤ M := by
    intro z hz
    have hw : s₀ + z ∈ ball s₀ 1.2 := by
      have : ‖z‖ < 1.19 := mem_ball_zero_iff.mp hz
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hw_cl : s₀ + z ∈ closedBall s₀ 1.4 := ball_subset_closedBall (ball_subset_ball (by norm_num) hw)
    have hnorm : ‖F (s₀ + z) / F s₀‖ ≤ 9 * (|t| + 4) ^ 2 := by
      rw [norm_div]
      exact (div_le_div₀ (by positivity) (hF_bd _ hw_cl) (by norm_num) hFs₀_ge_third).trans_eq (by ring)
    rw [hg_exp _ hw, Complex.norm_exp] at hnorm
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hnorm
  have hg_shift_diff : DifferentiableOn ℂ (fun z => g (s₀ + z)) (ball 0 1.19) := by
    intro z hz
    have hw : s₀ + z ∈ ball s₀ 1.2 := by
      have : ‖z‖ < 1.19 := mem_ball_zero_iff.mp hz
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hgd := (hg_deriv (s₀ + z) hw).comp z ((hasDerivAt_id z).const_add s₀)
    exact hgd.differentiableAt.differentiableWithinAt
  have hg_bd : ∀ w : ℂ, ‖w - s₀‖ ≤ 1.10 → ‖g w‖ ≤ (220 / 9) * M := by
    intro w hw
    have hz : w - s₀ ∈ ball (0 : ℂ) 1.19 := by rw [mem_ball_zero_iff]; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hg_shift_diff hre_g (by norm_num : (0 : ℝ) < 1.19) hz
      (by simp [hg_zero])
    rw [show s₀ + (w - s₀) = w by ring] at hbc
    refine hbc.trans ?_
    have hden : (0 : ℝ) < 1.19 - ‖w - s₀‖ := by linarith
    calc 2 * M * ‖w - s₀‖ / (1.19 - ‖w - s₀‖)
        ≤ 2 * M * 1.10 / (1.19 - 1.10) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by linarith)
      _ = (220 / 9) * M := by ring
  -- Cauchy circle estimate for ‖logDeriv F s‖ = ‖deriv g s‖ on sphere s 0.08
  have hldF_bd : ‖logDeriv F s‖ ≤ 306 * M := by
    have hs_ball : s ∈ ball s₀ 1.2 := by rw [mem_ball, dist_eq_norm]; linarith
    have hdg : deriv g s = logDeriv F s := (hg_deriv s hs_ball).deriv
    rw [← hdg]
    have hg_cl : DiffContOnCl ℂ g (ball s 0.08) := by
      have hg_diff_all : DifferentiableOn ℂ g (ball s₀ 1.2) :=
        fun w hw => (hg_deriv w hw).differentiableAt.differentiableWithinAt
      have hsub_cl : closure (ball s 0.08) ⊆ ball s₀ 1.2 := fun w hw => by
        have hw' : ‖w - s‖ ≤ 0.08 := by
          rw [closure_ball s (by norm_num)] at hw
          simpa [mem_closedBall, dist_eq_norm] using hw
        have : ‖w - s₀‖ < 1.2 := by
          calc ‖w - s₀‖ = ‖(w - s) + (s - s₀)‖ := by ring_nf
            _ ≤ ‖w - s‖ + ‖s - s₀‖ := norm_add_le _ _
            _ ≤ 0.08 + 1.02 := by linarith
            _ < 1.2 := by norm_num
        exact mem_ball.mpr (by simpa [dist_eq_norm] using this)
      exact DiffContOnCl.mk (hg_diff_all.mono (subset_closure.trans hsub_cl))
        (hg_diff_all.mono hsub_cl).continuousOn
    have hcauchy : ‖deriv g s‖ ≤ ((220 / 9) * M) / 0.08 :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 0.08) hg_cl fun w hw => by
        have hw' : ‖w - s‖ = 0.08 := by simpa [mem_sphere_iff_norm] using hw
        refine hg_bd w ?_
        calc ‖w - s₀‖ = ‖(w - s) + (s - s₀)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - s₀‖ := norm_add_le _ _
          _ ≤ 0.08 + 1.02 := by linarith
          _ = 1.10 := by norm_num
    calc ‖deriv g s‖ ≤ ((220 / 9) * M) / 0.08 := hcauchy
      _ = (2750 / 9) * M := by ring
      _ ≤ 306 * M := by linarith
  -- Compute logDeriv F s = logDeriv riemannZeta s + 1/(s-1) - ∑ m_ρ/(s-ρ) - ∑ m_ρ * star(ρ-s₀)/(1.4^2 - star(ρ-s₀)*(s-s₀))
  have hs_notZ : s ∉ Z := fun h => by
    have h0 := (hZ_eq s (by linarith)).mpr h
    exact hzs (by rw [riemannZeta_eq_inv_sub_mul hne1, h0, mul_zero])
  have hF_loc : F =ᶠ[𝓝 s] fun w => riemannZeta₁ w * ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ := by
    have hopen : IsOpen ((ball s₀ 1.4) \ (Z : Set ℂ)) :=
      isOpen_ball.sdiff Z.finite_toSet.isClosed
    filter_upwards [hopen.mem_nhds ⟨by rw [mem_ball, dist_eq_norm]; linarith, hs_notZ⟩] with w hw
    exact hF_eq w (ball_subset_closedBall hw.1) hw.2
  have hB_ne : ∀ ρ ∈ Z, blaschke s₀ 1.4 ρ s ≠ 0 := fun ρ hρ => by
    unfold blaschke
    refine div_ne_zero (blaschke_num_ne_zero (R := (1.4 : ℝ)) (by norm_num)
      (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) (by linarith)) ?_
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ))
  have hB_diff : ∀ ρ ∈ Z, DifferentiableAt ℂ (blaschke s₀ 1.4 ρ) s := fun ρ hρ => by
    unfold blaschke
    refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ)))
    · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const _))
    · exact (differentiableAt_const _).mul (differentiableAt_id.sub_const _)
  have hld_blaschke : ∀ ρ ∈ Z,
      logDeriv (blaschke s₀ 1.4 ρ) s =
        -star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)) - 1 / (s - ρ) := fun ρ hρ => by
    have hnum_ne := blaschke_num_ne_zero (s₀ := s₀) (ρ := ρ) (s := s) (R := (1.4 : ℝ))
      (by norm_num) (lt_of_le_of_lt (hZ_mem ρ hρ) (by norm_num)) (by linarith)
    have hden_ne : (1.4 : ℂ) * (s - ρ) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ))
    have hdn : HasDerivAt (fun w : ℂ => (1.4 : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) (-star (ρ - s₀)) s :=
      ((((hasDerivAt_id s).sub_const s₀).const_mul (star (ρ - s₀))).const_sub ((1.4 : ℂ) ^ 2)).congr_deriv (by ring)
    have hdd : HasDerivAt (fun w : ℂ => (1.4 : ℂ) * (w - ρ)) (1.4 : ℂ) s :=
      (((hasDerivAt_id s).sub_const ρ).const_mul (1.4 : ℂ)).congr_deriv (by ring)
    have hbeq : blaschke s₀ 1.4 ρ = (fun w : ℂ => (1.4 : ℂ) ^ 2 - star (ρ - s₀) * (w - s₀)) /
        (fun w : ℂ => (1.4 : ℂ) * (w - ρ)) := by
      ext w; unfold blaschke; push_cast; rfl
    rw [hbeq, logDeriv_div s hnum_ne hden_ne hdn.differentiableAt hdd.differentiableAt,
        logDeriv_apply, logDeriv_apply, hdn.deriv, hdd.deriv]
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr fun h => hs_notZ (h ▸ hρ)
    field_simp
  have hldF_eq : logDeriv F s = logDeriv riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀))) := by
    have hz1_ne : riemannZeta₁ s ≠ 0 := fun h0 => hs_notZ ((hZ_eq s (by linarith)).mp h0)
    have hld_eq : logDeriv F s =
        logDeriv (fun w => riemannZeta₁ w * ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
      rw [logDeriv_apply, logDeriv_apply, hF_loc.deriv_eq, hF_loc.self_of_nhds]
    have hprod_d : DifferentiableAt ℂ
        (fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
      have aux : ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ∈ Z) →
          DifferentiableAt ℂ (fun w => ∏ ρ ∈ T, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp [differentiableAt_const]
        | cons b T hb ih =>
          intro hsub
          have h1 := (hB_diff b (hsub b (Finset.mem_cons_self _ _))).pow (analyticOrderNatAt riemannZeta₁ b)
          have h2 := ih fun ρ hρ => hsub ρ (Finset.mem_cons_of_mem hρ)
          exact (h1.mul h2).congr_of_eventuallyEq (.of_forall fun w => by
            dsimp only
            rw [Finset.prod_cons, Pi.mul_apply, Pi.pow_apply])
      exact aux Z fun _ h => h
    have hmul_ld := logDeriv_mul (f := riemannZeta₁)
      (g := fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s hz1_ne
      (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hB_ne ρ hρ))
      (differentiable_riemannZeta₁ s) hprod_d
    rw [hld_eq]
    change logDeriv (riemannZeta₁ * fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s = _
    have hprod_fun_eq : (fun w => ∏ ρ ∈ Z, (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) =
        ∏ ρ ∈ Z, fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ := by
      ext w; simp [Finset.prod_apply]
    rw [hmul_ld, logDeriv_riemannZeta₁_eq hne1 hzs, hprod_fun_eq,
        logDeriv_prod (f := fun ρ w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ)
          (fun ρ hρ => pow_ne_zero _ (hB_ne ρ hρ)) (fun ρ hρ => (hB_diff ρ hρ).pow _)]
    have hterms : ∑ ρ ∈ Z, logDeriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
        -(∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)) -
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
          (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hld_pow : logDeriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
          (analyticOrderNatAt riemannZeta₁ ρ : ℂ) * logDeriv (blaschke s₀ 1.4 ρ) s := by
        have hdp : deriv (fun w => (blaschke s₀ 1.4 ρ w) ^ analyticOrderNatAt riemannZeta₁ ρ) s =
            (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
              (blaschke s₀ 1.4 ρ s) ^ (analyticOrderNatAt riemannZeta₁ ρ - 1) *
              deriv (blaschke s₀ 1.4 ρ) s :=
          ((hB_diff ρ hρ).hasDerivAt.pow (analyticOrderNatAt riemannZeta₁ ρ)).deriv
        have hb0 := hB_ne ρ hρ
        rw [logDeriv_apply, logDeriv_apply, hdp]
        cases hm : analyticOrderNatAt riemannZeta₁ ρ with
        | zero => simp
        | succ k => simp [pow_succ]; field_simp
      rw [hld_pow, hld_blaschke ρ hρ]; ring
    rw [hterms]; ring
  have hsum_B_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
      (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ ≤ 2 * N_Z := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * 2 := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_mul, Complex.norm_natCast, norm_div, star_def, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hnum : ‖ρ - s₀‖ ≤ 1.2 := hZ_mem ρ hρ
          have hden : (0.7 : ℝ) ≤ ‖(1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)‖ := by
            have htri : ‖(1.4 : ℂ) ^ 2‖ - ‖star (ρ - s₀) * (s - s₀)‖ ≤
                ‖(1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)‖ := norm_sub_norm_le _ _
            have hprod : ‖star (ρ - s₀) * (s - s₀)‖ ≤ 1.2 * 1.02 := by
              rw [norm_mul, star_def, Complex.norm_conj]; nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (s - s₀)]
            have h14 : ‖(1.4 : ℂ) ^ 2‖ = 1.96 := by norm_num
            linarith
          exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)
      _ = 2 * N_Z := by rw [← Finset.sum_mul, mul_comm]
  have htarget : logDeriv riemannZeta s + 1 / (s - 1) -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ) =
      logDeriv F s + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀))) := by
    linear_combination -hldF_eq
  rw [htarget]
  calc ‖logDeriv F s + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖
      ≤ ‖logDeriv F s‖ + ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
            (star (ρ - s₀) / ((1.4 : ℂ) ^ 2 - star (ρ - s₀) * (s - s₀)))‖ := norm_add_le _ _
    _ ≤ 306 * M + 2 * N_Z := add_le_add hldF_bd hsum_B_bd
    _ ≤ 306 * (3.6 * Real.log (|t| + 4)) + 2 * (24 * Real.log (|t| + 4)) := by linarith
    _ ≤ 1200 * Real.log (|t| + 4) := by linarith

/-! ## Classical `3 + 4 cos θ + cos (2θ) ≥ 0` zero-free region & log-derivative bound -/

/-- The explicit zero-free-region constant `c₀ = 1 / 120000`. -/
noncomputable def zetaC0 : ℝ := 1 / 120000

/-- Trigonometric `3-4-1` inequality on `-Re (logDeriv riemannZeta)`. -/
lemma three_four_one_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (σ : ℂ)).re +
        4 * (-logDeriv riemannZeta ((σ : ℂ) + t * I)).re +
        (-logDeriv riemannZeta ((σ : ℂ) + 2 * t * I)).re := by
  have hterm_eq : ∀ y : ℝ,
      (-logDeriv riemannZeta ((σ : ℂ) + y * I)).re =
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n) := by
    intro y
    have hre : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have hsum : HasSum (fun n : ℕ => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + y * I) n) (-logDeriv riemannZeta ((σ : ℂ) + y * I)) := by
      rw [logDeriv_apply, ← neg_div, ← hL]
      exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).LSeriesHasSum
    have hre_has := (Complex.reCLM.hasSum hsum)
    rw [show (-logDeriv riemannZeta ((σ : ℂ) + y * I)).re = Complex.reCLM (-logDeriv riemannZeta ((σ : ℂ) + y * I)) from rfl,
        ← hre_has.tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ ((σ : ℂ) + y * I))⁻¹ =
          ((n : ℝ) ^ (-σ) : ℝ) * ((Real.cos (y * Real.log n) : ℝ) -
            (Real.sin (y * Real.log n) : ℝ) * I) := by
        rw [← Complex.cpow_neg,
            show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
            ← Complex.ofReal_log hpos.le,
            show (Real.log n : ℂ) * -((σ : ℂ) + y * I) =
              ((-σ * Real.log n : ℝ) : ℂ) + ((-(y * Real.log n) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_add, Complex.exp_mul_I]
        have he1 : Complex.exp ((-σ * Real.log n : ℝ) : ℂ) = ((n : ℝ) ^ (-σ) : ℝ) := by
          rw [← Complex.ofReal_exp, mul_comm (-σ), ← Real.rpow_def_of_pos hpos]
        have he2 : Complex.cos ((-(y * Real.log n) : ℝ) : ℂ) = (Real.cos (y * Real.log n) : ℝ) := by
          rw [← Complex.ofReal_cos, Real.cos_neg]
        have he3 : Complex.sin ((-(y * Real.log n) : ℝ) : ℂ) = -(Real.sin (y * Real.log n) : ℝ) := by
          rw [← Complex.ofReal_sin, Real.sin_neg]; push_cast; rfl
        rw [he1, he2, he3]
        ring
      rw [div_eq_mul_inv, hcpow, ← mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.I_re, Complex.I_im]
      ring
  have hsumm : ∀ y : ℝ, Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n)) := by
    intro y
    have hre : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
    have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).norm
    refine hs.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, Real.norm_eq_abs, Real.rpow_neg hpos.le,
        abs_mul, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpos.le σ))]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          show ((σ : ℂ) + y * I).re = σ by simp, div_eq_mul_inv]
      exact mul_le_of_le_one_right
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hpos.le σ)))
        (Real.abs_cos_le_one _)
  have hsumm0 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) :=
    (hsumm 0).congr fun n => by simp
  rw [show (σ : ℂ) = (σ : ℂ) + (0 : ℝ) * I by simp, hterm_eq 0,
      show (σ : ℂ) + (0 : ℝ) * I + t * I = (σ : ℂ) + t * I by simp, hterm_eq t,
      show (σ : ℂ) + (0 : ℝ) * I + 2 * t * I = (σ : ℂ) + (2 * t : ℝ) * I by push_cast; ring, hterm_eq (2 * t)]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hsumm0.mul_left 3).tsum_add (hsumm t |>.mul_left 4),
      ← ((hsumm0.mul_left 3).add (hsumm t |>.mul_left 4)).tsum_add (hsumm (2 * t))]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n) := by
      rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]
      nlinarith [sq_nonneg (1 + Real.cos (t * Real.log n))]
    have hcoeff : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc 0 ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) *
            (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n)) :=
            mul_nonneg hcoeff htrig
      _ = 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
            4 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
            ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n) := by
            ring

/-- **Explicit de la Vallée Poussin zero-free region**:
`riemannZeta s ≠ 0` whenever `s ≠ 1` and `1 - zetaC0 / log (|s.im| + 4) ≤ s.re`. -/
theorem riemannZeta_ne_zero_zeroFree {s : ℂ} (hs1 : s ≠ 1)
    (hre : 1 - zetaC0 / Real.log (|s.im| + 4) ≤ s.re) : riemannZeta s ≠ 0 := by
  by_cases hge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1
  push Not at hge1
  set β := s.re
  set t := s.im
  set L := Real.log (|t| + 4)
  have hL_ge : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog4_gt : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hc0_div_le : zetaC0 / L ≤ 0.001 := by
    dsimp [zetaC0]; rw [div_le_iff₀ hL_pos]; linarith
  -- Small |t| < 1/4: inside closedBall 1 0.3, where riemannZeta has no zeros!
  by_cases ht_small : |t| < 1 / 4
  · refine riemannZeta_ne_zero_near_one ?_
    have hre_sub : |β - 1| ≤ 0.001 := by rw [abs_le]; constructor <;> linarith
    have hsq : ‖s - 1‖ ^ 2 = (β - 1) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [β, t]; ring
    nlinarith [sq_nonneg (β - 1), sq_nonneg t, abs_le.mp hre_sub, abs_lt.mp ht_small, norm_nonneg (s - 1)]
  push Not at ht_small
  -- |t| ≥ 1/4: apply 3-4-1 at σ = 1 + 1 / (14400 * L)
  intro hz
  set σ : ℝ := 1 + 1 / (14400 * L)
  have hσ_gt1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / (14400 * L) by positivity]
  have hσ_sub_le : σ - 1 ≤ 0.001 := by
    dsimp [σ]; rw [add_sub_cancel_left, div_le_iff₀ (by positivity)]; linarith
  have h341 := three_four_one_logDeriv_zeta hσ_gt1 t
  -- Bound 1: (-logDeriv riemannZeta σ).re ≤ 1 / (σ - 1) + 260
  have hb1 : (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 260 := by
    have hne : (σ : ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hld := logDeriv_riemannZeta₁_eq hne (riemannZeta_ne_zero_of_one_le_re (by simpa using hσ_gt1.le))
    have hsub_eq : -logDeriv riemannZeta (σ : ℂ) = 1 / ((σ : ℂ) - 1) - logDeriv riemannZeta₁ (σ : ℂ) := by
      rw [hld]; ring
    rw [hsub_eq, sub_re, show (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_one,
          ← Complex.ofReal_div, Complex.ofReal_re]]
    have hnorm := norm_logDeriv_riemannZeta₁_le_near_one (s := (σ : ℂ)) (by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      linarith)
    linarith [neg_le_abs (logDeriv riemannZeta₁ (σ : ℂ)).re, abs_re_le_norm (logDeriv riemannZeta₁ (σ : ℂ))]
  -- Helper: Re(1 / (σ + y*I - ρ)) ≥ 0 for any zeta zero ρ (since ρ.re < 1 < σ)
  have hre_inv_zero : ∀ y : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 →
      0 ≤ (1 / ((σ : ℂ) + y * I - ρ)).re := fun y ρ hρ => by
    have hρ_lt1 : ρ.re < 1 := by
      by_contra hc; push Not at hc; exact riemannZeta_ne_zero_of_one_le_re hc hρ
    rw [one_div, Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  -- Helper: Re(1 / (σ + y*I - 1)) ≤ 1 whenever |y| ≥ 1/4 and σ - 1 ≤ 0.001
  have hre_pole : ∀ y : ℝ, (1 : ℝ) / 4 ≤ |y| → (1 / ((σ : ℂ) + y * I - 1)).re ≤ 1 := fun y hy => by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hnum : ((σ : ℂ) + y * I - 1).re = σ - 1 := by simp
    have him : ((σ : ℂ) + y * I - 1).im = y := by simp
    rw [hnum, him]
    have hy2 : (1 : ℝ) / 16 ≤ y ^ 2 := by nlinarith [sq_abs y]
    rw [div_le_one (by nlinarith)]; nlinarith
  -- Bound 2: (-logDeriv riemannZeta (σ + t*I)).re ≤ 1 - 1 / (σ - β) + 1200 * L
  have hb2 : (-logDeriv riemannZeta ((σ : ℂ) + t * I)).re ≤ 1 - 1 / (σ - β) + 1200 * L := by
    have hpf := (partial_fraction_logDeriv_zeta t).2 ((σ : ℂ) + t * I)
      (by rw [show (σ : ℂ) + t * I - (2 + t * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    set Zt : Finset ℂ := zetaZerosFin t
    have hs_mem : s ∈ Zt := mem_zetaZerosFin.mpr ⟨by
      rw [show s - (2 + t * I) = ((β - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [β, t],
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith, hz⟩
    have hord_ge1 : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta₁ s : ℝ) := by
      have hz1 : riemannZeta₁ s = 0 := by
        rw [riemannZeta_eq_inv_sub_mul hs1, mul_eq_zero] at hz
        exact hz.resolve_left (inv_ne_zero (sub_ne_zero.mpr hs1))
      have hne_top : analyticOrderAt riemannZeta₁ s ≠ ⊤ := fun htop => by
        have hall : Set.EqOn riemannZeta₁ 0 univ :=
          ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
            differentiable_riemannZeta₁.differentiableOn).eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const isPreconnected_univ trivial (analyticOrderAt_eq_top.mp htop)
        have := hall (Set.mem_univ (1 : ℂ)); simp at this
      have hne0 : analyticOrderNatAt riemannZeta₁ s ≠ 0 := by
        intro h0
        have := (((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
          differentiable_riemannZeta₁.differentiableOn) s trivial).analyticOrderAt_eq_zero.mp
          (by rw [← Nat.cast_analyticOrderNatAt hne_top, h0]; simp)
        exact this hz1
      exact_mod_cast Nat.pos_of_ne_zero hne0
    have hsum_ge : 1 / (σ - β) ≤ (∑ ρ ∈ Zt, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re := by
      rw [Complex.re_sum]
      have hterm_nn : ∀ ρ ∈ Zt, 0 ≤ ((analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re := by
        intro ρ hρ
        have hρz : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
        rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (by simpa [one_div] using hre_inv_zero t ρ hρz)
      calc 1 / (σ - β)
          ≤ (analyticOrderNatAt riemannZeta₁ s : ℝ) * (1 / (σ - β)) := by
            have hinv_nn : 0 ≤ 1 / (σ - β) := div_nonneg zero_le_one (by linarith)
            nlinarith
        _ = ((analyticOrderNatAt riemannZeta₁ s : ℂ) / ((σ : ℂ) + t * I - s)).re := by
            rw [show (σ : ℂ) + t * I - s = ((σ - β : ℝ) : ℂ) by apply Complex.ext <;> simp [β, t],
                ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]; ring
        _ ≤ ∑ ρ ∈ Zt, ((analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + t * I - ρ)).re :=
            Finset.single_le_sum hterm_nn hs_mem
    have hre_err := (abs_le.mp ((abs_re_le_norm _).trans hpf)).1
    simp only [sub_re, add_re, neg_re] at hre_err ⊢
    linarith [hre_pole t ht_small]
  -- Bound 3: (-logDeriv riemannZeta (σ + 2*t*I)).re ≤ 1 + 1800 * L
  have hb3 : (-logDeriv riemannZeta ((σ : ℂ) + 2 * t * I)).re ≤ 1 + 1800 * L := by
    have hpf := (partial_fraction_logDeriv_zeta (2 * t)).2 ((σ : ℂ) + (2 * t : ℝ) * I)
      (by rw [show (σ : ℂ) + (2 * t : ℝ) * I - (2 + (2 * t : ℝ) * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
      (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    set Z2 : Finset ℂ := zetaZerosFin (2 * t)
    have hsum_nn : 0 ≤ (∑ ρ ∈ Z2, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / ((σ : ℂ) + (2 * t : ℝ) * I - ρ)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun ρ hρ => ?_
      have hρz : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
      rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by simpa [one_div] using hre_inv_zero (2 * t) ρ hρz)
    have hlog2t : Real.log (|2 * t| + 4) ≤ 1.5 * L := by
      have hle : |2 * t| + 4 ≤ 2 * (|t| + 4) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      calc Real.log (|2 * t| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1.5 * L := by
            have : Real.log 2 = Real.log 4 / 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith
    have hre_err := (abs_le.mp ((abs_re_le_norm _).trans hpf)).1
    have hpole2 := hre_pole (2 * t) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    simp only [sub_re, add_re, neg_re, Complex.ofReal_mul, Complex.ofReal_ofNat] at hre_err hsum_nn hpole2 ⊢
    linarith
  -- Combine: 0 ≤ 3/(σ-1) - 4/(σ-β) + 7200*L, contradiction!
  have hcomb : 4 / (σ - β) ≤ 3 / (σ - 1) + 7200 * L := by
    have hmul : 3 * (1 / (σ - 1)) = 3 / (σ - 1) := by ring
    have hmul' : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    linarith
  have hσ_sub : σ - 1 = 1 / (14400 * L) := by dsimp [σ]; ring
  have hσβ_pos : 0 < σ - β := by linarith
  have hσβ_le : σ - β ≤ (1 / 14400 + zetaC0) / L := by
    have : 1 - β ≤ zetaC0 / L := by linarith
    calc σ - β = (σ - 1) + (1 - β) := by ring
      _ ≤ 1 / (14400 * L) + zetaC0 / L := by rw [hσ_sub]; linarith
      _ = (1 / 14400 + zetaC0) / L := by ring
  have h4_ge : 4 * L / (1 / 14400 + zetaC0) ≤ 4 / (σ - β) := by
    rw [show 4 * L / (1 / 14400 + zetaC0) = 4 / ((1 / 14400 + zetaC0) / L) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) hσβ_pos hσβ_le
  have hrhs_eq : 3 / (σ - 1) + 7200 * L = 50400 * L := by rw [hσ_sub]; field_simp; ring
  have hcontra : (50400 : ℝ) < 4 / (1 / 14400 + zetaC0) := by dsimp [zetaC0]; norm_num
  have hstep : 4 * L / (1 / 14400 + zetaC0) ≤ 50400 * L := by linarith
  have hmul_c := mul_lt_mul_of_pos_right hcontra hL_pos
  linarith [show 4 / (1 / 14400 + zetaC0) * L = 4 * L / (1 / 14400 + zetaC0) by ring]

/-- **Explicit log-derivative bound** in the halved zero-free region:
for `1/4 ≤ |s.im|` and `1 - zetaC0 / (2 * log (|s.im| + 4)) ≤ s.re ≤ 2`,
`‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (log (|s.im| + 4)) ^ 2`. -/
theorem norm_logDeriv_riemannZeta_le {s : ℂ} (ht : (1 : ℝ) / 4 ≤ |s.im|)
    (hlo : 1 - zetaC0 / (2 * Real.log (|s.im| + 4)) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * 10 ^ 7 * (Real.log (|s.im| + 4)) ^ 2 := by
  set t := s.im
  set L := Real.log (|t| + 4)
  have hL_ge : (1.38 : ℝ) < L := by
    have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hgap_le : zetaC0 / (2 * L) ≤ 0.01 := by
    dsimp [zetaC0]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs_ball : ‖s - (2 + t * I)‖ ≤ 1.02 := by
    rw [show s - (2 + t * I) = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [t],
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hs1 : s ≠ 1 := fun h => by
    have : t = 0 := by simpa [t] using congrArg Complex.im h
    rw [this, abs_zero] at ht; norm_num at ht
  have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_zeroFree hs1 (by
    have : zetaC0 / (2 * L) ≤ zetaC0 / L := div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hL_pos (by linarith)
    linarith)
  obtain ⟨hNZ, hpf⟩ := partial_fraction_logDeriv_zeta t
  have hpf' := hpf s hs_ball hs1 hzs
  set Z : Finset ℂ := zetaZerosFin t
  have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ ≤
      (144 / zetaC0) * L ^ 2 := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * (6 * L / zetaC0) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hρ_ball : ‖ρ - (2 + t * I)‖ ≤ 1.2 := (mem_zetaZerosFin.mp hρ).1
          have hρ_z : riemannZeta ρ = 0 := (mem_zetaZerosFin.mp hρ).2
          have hρ_ne1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hρ_z)
          have hρ_im : |ρ.im - t| ≤ 1.2 := by
            have := abs_im_le_norm (ρ - (2 + t * I)); simpa using this.trans hρ_ball
          have hlog_ρ : Real.log (|ρ.im| + 4) ≤ 1.5 * L := by
            have hle1 : |ρ.im| + 4 ≤ |t| + 5.2 := by
              have := abs_add_le (ρ.im - t) t; rw [sub_add_cancel] at this; linarith
            have hle2 : |t| + 5.2 ≤ 2 * (|t| + 4) := by linarith [abs_nonneg t]
            calc Real.log (|ρ.im| + 4) ≤ Real.log (2 * (|t| + 4)) := Real.log_le_log (by positivity) (hle1.trans hle2)
              _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
              _ ≤ 1.5 * L := by
                  have h1 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1; push_cast at h1; linarith
          have hρ_re : ρ.re < 1 - zetaC0 / Real.log (|ρ.im| + 4) := by
            by_contra hc; push Not at hc
            exact riemannZeta_ne_zero_zeroFree hρ_ne1 hc hρ_z
          have hlog_ρ_pos : 0 < Real.log (|ρ.im| + 4) :=
            lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
              (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [abs_nonneg ρ.im]))
          have hdiv_ge : zetaC0 / (1.5 * L) ≤ zetaC0 / Real.log (|ρ.im| + 4) :=
            div_le_div_of_nonneg_left (by dsimp [zetaC0]; norm_num) hlog_ρ_pos hlog_ρ
          have hre_gap : zetaC0 / (6 * L) ≤ s.re - ρ.re := by
            have heq : zetaC0 / (1.5 * L) - zetaC0 / (2 * L) = zetaC0 / (6 * L) := by ring
            linarith
          have hnorm_ge : zetaC0 / (6 * L) ≤ ‖s - ρ‖ :=
            hre_gap.trans ((le_abs_self _).trans (abs_re_le_norm (s - ρ)))
          exact (inv_anti₀ (by dsimp [zetaC0]; positivity) hnorm_ge).trans_eq (by rw [inv_div])
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ)) * (6 * L / zetaC0) := by
          rw [← Finset.sum_mul]
      _ ≤ (24 * L) * (6 * L / zetaC0) := by
          exact mul_le_mul_of_nonneg_right hNZ (by dsimp [zetaC0]; positivity)
      _ = (144 / zetaC0) * L ^ 2 := by ring
  have hpole : ‖1 / (s - 1)‖ ≤ 4 := by
    rw [norm_div, norm_one]
    have him : (1 : ℝ) / 4 ≤ ‖s - 1‖ := ht.trans (by simpa using abs_im_le_norm (s - 1))
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) him).trans_eq (by norm_num)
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
  nlinarith

end Erdos320Proofs
