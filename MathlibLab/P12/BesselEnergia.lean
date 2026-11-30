/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace P12.BesselEnergia

open scoped InnerProductSpace

/-- Cota de covarianza tras retirar la componente constante de los dos testigos. -/
theorem centered_pairing_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v e : H) (M : ℝ)
    (he : ⟪e, e⟫_ℝ = 1) (hu : ⟪u, e⟫_ℝ = 1) (hM : ⟪u, u⟫_ℝ ≤ M) :
    (⟪u, v⟫_ℝ - ⟪e, v⟫_ℝ) ^ 2 ≤
      (M - 1) * (⟪v, v⟫_ℝ - ⟪e, v⟫_ℝ ^ 2) := by
  let μ := ⟪e, v⟫_ℝ
  let u₀ := u - e
  let v₀ := v - μ • e
  have hue : ⟪e, u⟫_ℝ = 1 := (real_inner_comm u e).trans hu
  have hev : ⟪v, e⟫_ℝ = μ := real_inner_comm e v
  have huv : ⟪u₀, v₀⟫_ℝ = ⟪u, v⟫_ℝ - μ := by
    simp only [u₀, v₀, inner_sub_left, inner_sub_right, real_inner_smul_right, hu, he]
    dsimp [μ]
    ring
  have huu : ⟪u₀, u₀⟫_ℝ ≤ M - 1 := by
    simp only [u₀, inner_sub_left, inner_sub_right, hu, hue, he]
    linarith
  have hvv : ⟪v₀, v₀⟫_ℝ = ⟪v, v⟫_ℝ - μ ^ 2 := by
    simp only [v₀, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, he, hev]
    dsimp [μ]
    ring
  calc
    _ = ⟪u₀, v₀⟫_ℝ * ⟪u₀, v₀⟫_ℝ := by rw [huv, sq]
    _ ≤ ⟪u₀, u₀⟫_ℝ * ⟪v₀, v₀⟫_ℝ := real_inner_mul_inner_self_le _ _
    _ ≤ _ := by
      rw [← hvv]
      exact mul_le_mul_of_nonneg_right huu (real_inner_self_nonneg)

end P12.BesselEnergia

end
