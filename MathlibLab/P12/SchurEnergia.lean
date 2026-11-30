/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace P12.SchurEnergia

/-- Cota de energía a partir de la positividad de una forma de Gram de dos testigos. -/
theorem energy_lower_of_gram {e u₁ u₂ q₁₁ q₁₂ q₂₂ m y c : ℝ}
    (hm : 0 ≤ m) (hu : m ≤ u₁) (hy : 0 ≤ y) (hy₂ : y ≤ u₂) (hc : 0 ≤ c)
    (hΔ : 0 < q₁₁ * q₂₂ - q₁₂ ^ 2)
    (hNum : 0 ≤ 1 - c * q₂₂)
    (hDen : 0 < q₁₁ - c * (q₁₁ * q₂₂ - q₁₂ ^ 2))
    (hGram : ∀ a b : ℝ, 0 ≤
      e - 2 * a * u₁ - 2 * b * u₂ + a ^ 2 * q₁₁ + 2 * a * b * q₁₂ + b ^ 2 * q₂₂) :
    m ^ 2 * (1 - c * q₂₂) / (q₁₁ - c * (q₁₁ * q₂₂ - q₁₂ ^ 2)) ≤ e - c * y ^ 2 := by
  let Δ := q₁₁ * q₂₂ - q₁₂ ^ 2
  let D := q₁₁ - c * Δ
  have hd : 0 < Δ := hΔ
  have hD : 0 < D := hDen
  let a := (q₂₂ * u₁ - q₁₂ * u₂) / Δ
  let b := (q₁₁ * u₂ - q₁₂ * u₁) / Δ
  have proj :
      (q₂₂ * u₁ ^ 2 - 2 * q₁₂ * u₁ * u₂ + q₁₁ * u₂ ^ 2) / Δ ≤ e := by
    have hid :
        e - 2 * a * u₁ - 2 * b * u₂ + a ^ 2 * q₁₁ + 2 * a * b * q₁₂ + b ^ 2 * q₂₂ =
          e - (q₂₂ * u₁ ^ 2 - 2 * q₁₂ * u₁ * u₂ + q₁₁ * u₂ ^ 2) / Δ := by
      dsimp only [a, b]
      simp only [div_pow]
      field_simp [ne_of_gt hd]
      dsimp [Δ]
      ring
    have h := hGram a b
    rw [hid] at h
    linarith
  have hsq : y ^ 2 ≤ u₂ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ u₂ + y by linarith)]
  have hmsq : m ^ 2 ≤ u₁ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u₁ + m by linarith)]
  have hcomp :
      (q₂₂ * u₁ ^ 2 - 2 * q₁₂ * u₁ * u₂ + q₁₁ * u₂ ^ 2) / Δ - c * u₂ ^ 2 =
        u₁ ^ 2 * (1 - c * q₂₂) / D + (D / Δ) * (u₂ - q₁₂ * u₁/D) ^ 2 := by
    have hrewrite : u₂ - q₁₂ * u₁ / D = (u₂ * D - q₁₂ * u₁) / D := by
      apply (eq_div_iff (ne_of_gt hD)).2
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hD)]
    rw [hrewrite, div_pow]
    field_simp [ne_of_gt hd, ne_of_gt hD]
    dsimp [D, Δ]
    ring
  have harr :
      u₁ ^ 2 * (1 - c * q₂₂) / D ≤
        (q₂₂ * u₁ ^ 2 - 2 * q₁₂ * u₁ * u₂ + q₁₁ * u₂ ^ 2) / Δ - c * u₂ ^ 2 := by
    rw [hcomp]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hD.le hd.le) (sq_nonneg _))
  change m ^ 2 * (1 - c * q₂₂) / D ≤ e - c * y ^ 2
  calc
    _ ≤ u₁ ^ 2 * (1 - c * q₂₂) / D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmsq hNum) hD.le
    _ ≤ _ := harr
    _ ≤ e - c * y ^ 2 := sub_le_sub proj (mul_le_mul_of_nonneg_left hsq hc)

end P12.SchurEnergia

end
