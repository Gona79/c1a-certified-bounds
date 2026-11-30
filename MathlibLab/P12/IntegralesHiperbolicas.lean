/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P12.NucleoTiendas

/-!
# P12 — Integrales cerradas y cotas racionales de Taylor para `cosh` y `sinh`

Demuestra:
- Integrales exactas en `[-1/2, 1/2]` de tiendas, productos de tiendas, `cosh(16 t)`,
  `cosh(16 t)²` y productos `T_w(t) cosh(16 t)` por el teorema fundamental del cálculo.
- Cotas inferiores y superiores por sumas parciales de Taylor + cola geométrica para
  `Real.cosh x` y `Real.sinh x` (`x ≥ 0`), con versiones computables en `ℚ`.
-/

@[expose] public section

namespace P12.IntegralesHiperbolicas

open MeasureTheory Set P12.NucleoTiendas

private theorem setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

private theorem intervalIntegral_even_cont {a : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (heven : ∀ t, f (-t) = f t) :
    (∫ t in (-a)..a, f t) = 2 * ∫ t in (0 : ℝ)..a, f t := by
  have h1 : (∫ t in (-a)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..a, f t := by
    have hc : (∫ t in (0 : ℝ)..a, f t) = ∫ t in (0 : ℝ)..a, f (-t) :=
      intervalIntegral.integral_congr fun t _ => (heven t).symm
    rw [hc, intervalIntegral.integral_comp_neg]
    simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-a) 0) (hf.intervalIntegrable (μ := volume) 0 a)
  linarith

private theorem intervalIntegral_zero_above {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hzero : ∀ t, a ≤ t → f t = 0) :
    (∫ t in (0 : ℝ)..b, f t) = ∫ t in (0 : ℝ)..a, f t := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a b)
  have htail : (∫ t in a..b, f t) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hab] at ht
    exact hzero t ht.1
  linarith

/-- Integral exacta de una tienda en `[-1/2, 1/2]`: `∫ T_w = 1` para `0 < w ≤ 1/2`. -/
theorem integral_tent_eq_one {w : ℝ} (hw : 0 < w) (hw_le : w ≤ 1 / 2) :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), tent w t) = 1 := by
  rw [setIntegral_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral_even_cont (tent_continuous w) (tent_even w),
    intervalIntegral_zero_above hw_le (tent_continuous w)
      (fun t ht => tent_eq_zero_of_le (by rw [abs_of_nonneg (hw.le.trans ht)]; exact ht))]
  have hcongr : (∫ t in (0 : ℝ)..w, tent w t) = ∫ t in (0 : ℝ)..w, (w - t) / w ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hw.le] at ht
    unfold tent
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
  rw [hcongr]
  let F : ℝ → ℝ := fun t => (w * t - t ^ 2 / 2) / w ^ 2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w, HasDerivAt F ((w - t) / w ^ 2) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => w * x - x ^ 2 / 2) (w - t) t := by
      have ha : HasDerivAt (fun x : ℝ => w * x) (w * 1) t := (hasDerivAt_id t).const_mul w
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * t ^ 1 / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      convert ha.sub hb using 1; ring
    exact h1.div_const (w ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).div_const _).intervalIntegrable 0 w)]
  dsimp only [F]
  field_simp [ne_of_gt hw]
  ring

/-- Producto interno exacto de dos tiendas: `∫ T_a T_b = (1 - min a b / (3 max a b)) / max a b`. -/
theorem integral_tent_mul_tent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha_le : a ≤ 1 / 2) (hb_le : b ≤ 1 / 2) :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), tent a t * tent b t) =
      (1 - min a b / (3 * max a b)) / max a b := by
  suffices hord : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ≤ 1 / 2 →
      (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), tent u t * tent v t) = (1 - u / (3 * v)) / v by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact hord ha hab hb_le
    · rw [min_eq_right hba, max_eq_left hba]
      have hcomm : (fun t : ℝ => tent a t * tent b t) = fun t => tent b t * tent a t := by
        funext t; ring
      rw [hcomm]
      exact hord hb hba ha_le
  intro u v hu huv hv_le
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hcont : Continuous (fun t => tent u t * tent v t) :=
    (tent_continuous u).mul (tent_continuous v)
  rw [setIntegral_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral_even_cont hcont (fun t => by simp [tent_even]),
    intervalIntegral_zero_above (huv.trans hv_le) hcont
      (fun t ht => by
        rw [tent_eq_zero_of_le (by rw [abs_of_nonneg (hu.le.trans ht)]; exact ht), zero_mul])]
  have hcongr : (∫ t in (0 : ℝ)..u, tent u t * tent v t) =
      ∫ t in (0 : ℝ)..u, (u * v - (u + v) * t + t ^ 2) / (u ^ 2 * v ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hu.le] at ht
    unfold tent
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2]),
      max_eq_right (by linarith [ht.2, huv])]
    ring
  rw [hcongr]
  let F : ℝ → ℝ := fun t => (u * v * t - (u + v) * t ^ 2 / 2 + t ^ 3 / 3) / (u ^ 2 * v ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt F ((u * v - (u + v) * t + t ^ 2) / (u ^ 2 * v ^ 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => u * v * x) (u * v * 1) t :=
      (hasDerivAt_id t).const_mul (u * v)
    have h2 : HasDerivAt (fun x : ℝ => (u + v) * x ^ 2 / 2) ((u + v) * (2 * t ^ 1) / 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (u + v)).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * t ^ 2 / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    have hsum : HasDerivAt (fun x : ℝ => u * v * x - (u + v) * x ^ 2 / 2 + x ^ 3 / 3)
        (u * v - (u + v) * t + t ^ 2) t := by
      convert (h1.sub h2).add h3 using 1; ring
    exact hsum.div_const (u ^ 2 * v ^ 2)
  have hcont_poly : Continuous fun x : ℝ =>
      (u * v - (u + v) * x + x ^ 2) / (u ^ 2 * v ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_poly.intervalIntegrable 0 u)]
  dsimp only [F]
  field_simp [ne_of_gt hu, ne_of_gt hv]
  ring

/-- Integral exacta: `∫_{-1/2}^{1/2} cosh(16 t) dt = sinh(8) / 8`. -/
theorem integral_cosh_16 :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), Real.cosh (16 * t)) = Real.sinh 8 / 8 := by
  rw [setIntegral_Icc_eq_intervalIntegral (by norm_num)]
  let F : ℝ → ℝ := fun t => Real.sinh (16 * t) / 16
  have hderiv : ∀ t ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (Real.cosh (16 * t)) t :=
    fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.sinh (16 * x)) (Real.cosh (16 * t) * 16) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sinh (16 * t)).comp t ((hasDerivAt_id t).const_mul 16)
      convert h1.div_const 16 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  dsimp only [F]
  rw [show (16 : ℝ) * (1 / 2) = 8 by norm_num, show (16 : ℝ) * -(1 / 2) = -8 by norm_num,
    Real.sinh_neg]
  ring

/-- Integral exacta: `∫_{-1/2}^{1/2} cosh(16 t)² dt = 1/2 + sinh(16) / 32`. -/
theorem integral_cosh_16_sq :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), Real.cosh (16 * t) ^ 2) =
      1 / 2 + Real.sinh 16 / 32 := by
  rw [setIntegral_Icc_eq_intervalIntegral (by norm_num)]
  let F : ℝ → ℝ := fun t => t / 2 + Real.sinh (32 * t) / 64
  have hderiv : ∀ t ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (Real.cosh (16 * t) ^ 2) t :=
    fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => Real.sinh (32 * x) / 64)
          (Real.cosh (32 * t) * 32 / 64) t := by
        have hs : HasDerivAt (fun x : ℝ => Real.sinh (32 * x)) (Real.cosh (32 * t) * 32) t := by
          simpa [Function.comp_def, mul_one] using
            (Real.hasDerivAt_sinh (32 * t)).comp t ((hasDerivAt_id t).const_mul 32)
        exact hs.div_const 64
      have hident : 1 / 2 + Real.cosh (32 * t) * 32 / 64 = Real.cosh (16 * t) ^ 2 := by
        have hch : Real.cosh (32 * t) = Real.cosh (16 * t + 16 * t) := by
          congr 1; ring
        rw [hch, Real.cosh_add]
        have hsq := Real.cosh_sq_sub_sinh_sq (16 * t)
        linarith
      rw [← hident]
      exact h1.add h2
  have hcont_ch2 : Continuous fun x : ℝ => Real.cosh (16 * x) ^ 2 :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_ch2.intervalIntegrable _ _)]
  dsimp only [F]
  rw [show (32 : ℝ) * (1 / 2) = 16 by norm_num, show (32 : ℝ) * -(1 / 2) = -16 by norm_num,
    Real.sinh_neg]
  ring

/-- Producto interno exacto `∫_{-1/2}^{1/2} T_w(t) cosh(16 t) dt = 2 (cosh(16 w) - 1) / (16 w)²`. -/
theorem integral_tent_mul_cosh_16 {w : ℝ} (hw : 0 < w) (hw_le : w ≤ 1 / 2) :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), tent w t * Real.cosh (16 * t)) =
      2 * (Real.cosh (16 * w) - 1) / (16 * w) ^ 2 := by
  have hcont : Continuous (fun t => tent w t * Real.cosh (16 * t)) :=
    (tent_continuous w).mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  rw [setIntegral_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral_even_cont hcont (fun t => by rw [tent_even, mul_neg, Real.cosh_neg]),
    intervalIntegral_zero_above hw_le hcont
      (fun t ht => by
        rw [tent_eq_zero_of_le (by rw [abs_of_nonneg (hw.le.trans ht)]; exact ht), zero_mul])]
  have hcongr : (∫ t in (0 : ℝ)..w, tent w t * Real.cosh (16 * t)) =
      ∫ t in (0 : ℝ)..w, (w - t) * Real.cosh (16 * t) / w ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hw.le] at ht
    unfold tent
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2])]
    ring
  rw [hcongr]
  let F : ℝ → ℝ := fun t =>
    ((w - t) * Real.sinh (16 * t) / 16 + Real.cosh (16 * t) / 256) / w ^ 2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w, HasDerivAt F ((w - t) * Real.cosh (16 * t) / w ^ 2) t :=
    fun t _ => by
      have ha : HasDerivAt (fun x : ℝ => w - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub w
      have hb : HasDerivAt (fun x : ℝ => Real.sinh (16 * x)) (Real.cosh (16 * t) * 16) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sinh (16 * t)).comp t ((hasDerivAt_id t).const_mul 16)
      have hc : HasDerivAt (fun x : ℝ => Real.cosh (16 * x)) (Real.sinh (16 * t) * 16) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_cosh (16 * t)).comp t ((hasDerivAt_id t).const_mul 16)
      have hnum : HasDerivAt
          (fun x : ℝ => (w - x) * Real.sinh (16 * x) / 16 + Real.cosh (16 * x) / 256)
          ((w - t) * Real.cosh (16 * t)) t := by
        convert ((ha.mul hb).div_const 16).add (hc.div_const 256) using 1
        ring
      exact hnum.div_const (w ^ 2)
  have hcont_tc : Continuous fun x : ℝ => (w - x) * Real.cosh (16 * x) / w ^ 2 :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_tc.intervalIntegrable _ _)]
  dsimp only [F]
  simp only [sub_self, zero_mul, zero_div, zero_add, mul_zero, Real.sinh_zero, Real.cosh_zero]
  field_simp [ne_of_gt hw]
  ring

/-- Suma parcial de Taylor (términos pares) para `cosh x`. -/
def coshPartialQ (x : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℚ)

/-- Cota superior racional por serie geométrica para `cosh x` (`x ≥ 0`). -/
def coshUpperQ (x : ℚ) (N : ℕ) : ℚ :=
  let r : ℚ := x ^ 2 / (((2 * N + 1) * (2 * N + 2) : ℕ) : ℚ)
  coshPartialQ x N + (x ^ (2 * N) / ((2 * N).factorial : ℚ)) / (1 - r)

/-- Suma parcial de Taylor (términos impares) para `sinh x`. -/
def sinhPartialQ (x : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ)

/-- Cota superior racional por serie geométrica para `sinh x` (`x ≥ 0`). -/
def sinhUpperQ (x : ℚ) (N : ℕ) : ℚ :=
  let r : ℚ := x ^ 2 / (((2 * N + 2) * (2 * N + 3) : ℕ) : ℚ)
  sinhPartialQ x N + (x ^ (2 * N + 1) / ((2 * N + 1).factorial : ℚ)) / (1 - r)

private theorem hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [smul_eq_mul, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_cosh_real (x : ℝ) :
    HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
  have h1 := ((hasSum_exp_real x).add (hasSum_exp_real (-x))).div_const 2
  rw [← Real.cosh_eq] at h1
  convert h1 using 1
  funext n
  ring

private theorem hasSum_sinh_real (x : ℝ) :
    HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
  have h1 := ((hasSum_exp_real x).sub (hasSum_exp_real (-x))).div_const 2
  rw [← Real.sinh_eq] at h1
  convert h1 using 1
  funext n
  ring

private theorem cosh_term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (-x) ^ (k + k) = x ^ (k + k) := by
      rw [show k + k = 2 * k by omega, pow_mul, neg_sq, ← pow_mul]
    rw [this]; positivity
  · have : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [this, add_neg_cancel, zero_div]

private theorem sinh_term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (-x) ^ (k + k) = x ^ (k + k) := by
      rw [show k + k = 2 * k by omega, pow_mul, neg_sq, ← pow_mul]
    rw [this, sub_self, zero_div]
  · have : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [this, sub_neg_eq_add]; positivity

private theorem sum_range_two_mul_cosh (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (2 * N), (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) =
      ∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hodd : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [hodd, heven, add_neg_cancel, zero_div, add_zero]
      have hfac : ((2 * N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]
      ring

private theorem sum_range_two_mul_sinh (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (2 * N), (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) =
      ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hodd : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [hodd, heven, sub_self, zero_div, add_zero, sub_neg_eq_add]
      have hfac : ((2 * N + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]
      ring

private theorem tail_geom_bound {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∀ k : ℕ,
      x ^ (m + 2 * k) / ((m + 2 * k).factorial : ℝ) ≤
        (x ^ m / (m.factorial : ℝ)) *
          (x ^ 2 / (((m + 1) * (m + 2) : ℕ) : ℝ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : x ^ (m + 2 * (k + 1)) / ((m + 2 * (k + 1)).factorial : ℝ) =
          (x ^ (m + 2 * k) / ((m + 2 * k).factorial : ℝ)) *
            (x ^ 2 / (((m + 2 * k + 1) * (m + 2 * k + 2) : ℕ) : ℝ)) := by
        have heq : m + 2 * (k + 1) = (m + 2 * k + 1) + 1 := by omega
        rw [heq, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have h1 : ((m + 2 * k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((m + 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : ((m + 2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show m + 2 * k + 1 + 1 = m + 2 * k + 2 by omega]
        rw [show x ^ (m + 2 * k + 2) = x ^ (m + 2 * k) * x ^ 2 by rw [← pow_add]]
        field_simp [h1]
        ring
      rw [hstep, pow_succ _ k, ← mul_assoc]
      have hden : (((m + 1) * (m + 2) : ℕ) : ℝ) ≤
          (((m + 2 * k + 1) * (m + 2 * k + 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
      have hrat : x ^ 2 / (((m + 2 * k + 1) * (m + 2 * k + 2) : ℕ) : ℝ) ≤
          x ^ 2 / (((m + 1) * (m + 2) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) hden
      exact mul_le_mul ih hrat (by positivity) (by positivity)

/-- Cota inferior racional de Taylor: `(coshPartialQ x N : ℝ) ≤ Real.cosh x` para `0 ≤ x`. -/
theorem coshPartialQ_le_cosh {x : ℚ} (hx : 0 ≤ x) (N : ℕ) :
    (coshPartialQ x N : ℝ) ≤ Real.cosh (x : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hcast : (coshPartialQ x N : ℝ) =
      ∑ k ∈ Finset.range N, (x : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    unfold coshPartialQ; push_cast; rfl
  rw [hcast, ← sum_range_two_mul_cosh]
  exact sum_le_hasSum (Finset.range (2 * N))
    (fun n _ => cosh_term_nonneg hxR n) (hasSum_cosh_real (x : ℝ))

/-- Cota inferior racional de Taylor: `(sinhPartialQ x N : ℝ) ≤ Real.sinh x` para `0 ≤ x`. -/
theorem sinhPartialQ_le_sinh {x : ℚ} (hx : 0 ≤ x) (N : ℕ) :
    (sinhPartialQ x N : ℝ) ≤ Real.sinh (x : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hcast : (sinhPartialQ x N : ℝ) =
      ∑ k ∈ Finset.range N, (x : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    unfold sinhPartialQ; push_cast; rfl
  rw [hcast, ← sum_range_two_mul_sinh]
  exact sum_le_hasSum (Finset.range (2 * N))
    (fun n _ => sinh_term_nonneg hxR n) (hasSum_sinh_real (x : ℝ))

/-- Cota superior racional de Taylor + cola geométrica para `cosh x` (`0 ≤ x`). -/
theorem cosh_le_coshUpperQ {x : ℚ} (hx : 0 ≤ x) (N : ℕ)
    (hr : x ^ 2 / (((2 * N + 1) * (2 * N + 2) : ℕ) : ℚ) < 1) :
    Real.cosh (x : ℝ) ≤ (coshUpperQ x N : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set r : ℝ := (x : ℝ) ^ 2 / (((2 * N + 1) * (2 * N + 2) : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : (x ^ 2 / (((2 * N + 1) * (2 * N + 2) : ℕ) : ℚ) : ℝ) < (1 : ℚ) := by
      exact_mod_cast hr
    simpa [r] using this
  let f : ℕ → ℝ := fun n => ((x : ℝ) ^ n + (-(x : ℝ)) ^ n) / (2 * (n.factorial : ℝ))
  have htail : HasSum (fun n => f (n + 2 * N))
      (Real.cosh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n) :=
    (hasSum_nat_add_iff' (2 * N)).mpr (hasSum_cosh_real (x : ℝ))
  -- Empaquetar pares (2k, 2k+1) en la cola: cada par suma f(2N+2k) + 0 ≤ a * r^k
  let a : ℝ := (x : ℝ) ^ (2 * N) / ((2 * N).factorial : ℝ)
  have hgeom : HasSum (fun k : ℕ => a * r ^ k) (a * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left a
  have hpair : ∀ k : ℕ, f (2 * k + 2 * N) + f (2 * k + 1 + 2 * N) ≤ a * r ^ k := by
    intro k
    have hev : f (2 * k + 2 * N) = (x : ℝ) ^ (2 * N + 2 * k) / ((2 * N + 2 * k).factorial : ℝ) := by
      dsimp only [f]
      rw [show 2 * k + 2 * N = 2 * N + 2 * k by omega]
      have hneg : (-(x : ℝ)) ^ (2 * N + 2 * k) = (x : ℝ) ^ (2 * N + 2 * k) := by
        rw [show 2 * N + 2 * k = 2 * (N + k) by omega, pow_mul, neg_sq, ← pow_mul]
      rw [hneg]
      have hfac : ((2 * N + 2 * k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]; ring
    have hodd : f (2 * k + 1 + 2 * N) = 0 := by
      dsimp only [f]
      have hneg : (-(x : ℝ)) ^ (2 * k + 1 + 2 * N) = -((x : ℝ) ^ (2 * k + 1 + 2 * N)) := by
        rw [show 2 * k + 1 + 2 * N = 2 * (k + N) + 1 by omega, pow_succ, pow_mul, neg_sq,
          ← pow_mul]
        ring
      rw [hneg, add_neg_cancel, zero_div]
    rw [hev, hodd, add_zero]
    exact tail_geom_bound hxR (2 * N) k
  have hle_tail : Real.cosh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n ≤ a * (1 - r)⁻¹ := by
    have hsum_le : ∀ K : ℕ,
        (∑ n ∈ Finset.range (2 * K), f (n + 2 * N)) ≤ a * (1 - r)⁻¹ := by
      intro K
      have hgrp : (∑ n ∈ Finset.range (2 * K), f (n + 2 * N)) =
          ∑ k ∈ Finset.range K, (f (2 * k + 2 * N) + f (2 * k + 1 + 2 * N)) := by
        induction K with
        | zero => simp
        | succ K ih =>
            rw [show 2 * (K + 1) = 2 * K + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih]
            ring
      rw [hgrp]
      calc
        _ ≤ ∑ k ∈ Finset.range K, a * r ^ k := Finset.sum_le_sum fun k _ => hpair k
        _ ≤ a * (1 - r)⁻¹ := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hgeom
    have htend : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 * K), f (n + 2 * N))
        Filter.atTop (nhds (Real.cosh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n)) :=
      htail.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
    exact le_of_tendsto htend (Filter.Eventually.of_forall hsum_le)
  have hcast : (coshUpperQ x N : ℝ) =
      (∑ n ∈ Finset.range (2 * N), f n) + a * (1 - r)⁻¹ := by
    unfold coshUpperQ coshPartialQ
    rw [sum_range_two_mul_cosh]
    dsimp only [a, r]
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast]
  linarith

/-- Cota superior racional de Taylor + cola geométrica para `sinh x` (`0 ≤ x`). -/
theorem sinh_le_sinhUpperQ {x : ℚ} (hx : 0 ≤ x) (N : ℕ)
    (hr : x ^ 2 / (((2 * N + 2) * (2 * N + 3) : ℕ) : ℚ) < 1) :
    Real.sinh (x : ℝ) ≤ (sinhUpperQ x N : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set r : ℝ := (x : ℝ) ^ 2 / (((2 * N + 2) * (2 * N + 3) : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : (x ^ 2 / (((2 * N + 2) * (2 * N + 3) : ℕ) : ℚ) : ℝ) < (1 : ℚ) := by
      exact_mod_cast hr
    simpa [r] using this
  let f : ℕ → ℝ := fun n => ((x : ℝ) ^ n - (-(x : ℝ)) ^ n) / (2 * (n.factorial : ℝ))
  have htail : HasSum (fun n => f (n + 2 * N))
      (Real.sinh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n) :=
    (hasSum_nat_add_iff' (2 * N)).mpr (hasSum_sinh_real (x : ℝ))
  let a : ℝ := (x : ℝ) ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ)
  have hgeom : HasSum (fun k : ℕ => a * r ^ k) (a * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left a
  have hpair : ∀ k : ℕ, f (2 * k + 2 * N) + f (2 * k + 1 + 2 * N) ≤ a * r ^ k := by
    intro k
    have hev : f (2 * k + 2 * N) = 0 := by
      dsimp only [f]
      have hneg : (-(x : ℝ)) ^ (2 * k + 2 * N) = (x : ℝ) ^ (2 * k + 2 * N) := by
        rw [show 2 * k + 2 * N = 2 * (k + N) by omega, pow_mul, neg_sq, ← pow_mul]
      rw [hneg, sub_self, zero_div]
    have hodd : f (2 * k + 1 + 2 * N) =
        (x : ℝ) ^ (2 * N + 1 + 2 * k) / ((2 * N + 1 + 2 * k).factorial : ℝ) := by
      dsimp only [f]
      rw [show 2 * k + 1 + 2 * N = 2 * N + 1 + 2 * k by omega]
      have hneg : (-(x : ℝ)) ^ (2 * N + 1 + 2 * k) = -((x : ℝ) ^ (2 * N + 1 + 2 * k)) := by
        rw [show 2 * N + 1 + 2 * k = 2 * (N + k) + 1 by omega, pow_succ, pow_mul, neg_sq,
          ← pow_mul]
        ring
      rw [hneg, sub_neg_eq_add]
      have hfac : ((2 * N + 1 + 2 * k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]; ring
    rw [hev, hodd, zero_add]
    exact tail_geom_bound hxR (2 * N + 1) k
  have hle_tail : Real.sinh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n ≤ a * (1 - r)⁻¹ := by
    have hsum_le : ∀ K : ℕ,
        (∑ n ∈ Finset.range (2 * K), f (n + 2 * N)) ≤ a * (1 - r)⁻¹ := by
      intro K
      have hgrp : (∑ n ∈ Finset.range (2 * K), f (n + 2 * N)) =
          ∑ k ∈ Finset.range K, (f (2 * k + 2 * N) + f (2 * k + 1 + 2 * N)) := by
        induction K with
        | zero => simp
        | succ K ih =>
            rw [show 2 * (K + 1) = 2 * K + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih]
            ring
      rw [hgrp]
      calc
        _ ≤ ∑ k ∈ Finset.range K, a * r ^ k := Finset.sum_le_sum fun k _ => hpair k
        _ ≤ a * (1 - r)⁻¹ := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hgeom
    have htend : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 * K), f (n + 2 * N))
        Filter.atTop (nhds (Real.sinh (x : ℝ) - ∑ n ∈ Finset.range (2 * N), f n)) :=
      htail.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
    exact le_of_tendsto htend (Filter.Eventually.of_forall hsum_le)
  have hcast : (sinhUpperQ x N : ℝ) =
      (∑ n ∈ Finset.range (2 * N), f n) + a * (1 - r)⁻¹ := by
    unfold sinhUpperQ sinhPartialQ
    rw [sum_range_two_mul_sinh]
    dsimp only [a, r]
    push_cast
    rw [div_eq_mul_inv]
  rw [hcast]
  linarith

end P12.IntegralesHiperbolicas

end
