/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# P12 — Cierre algebraico de una cota por energía

La cota combina una estimación inferior de la energía y una estimación
superior de la varianza del testigo. Los lemas analíticos que producen esas
hipótesis dependen de la elección del núcleo y de los testigos.
-/

public section

namespace P12.CierreEnergia

/-- Cierre por contradicción de la desigualdad de dos testigos.
`M` es el supremo, `A` el emparejamiento y `V` la cota superior de la varianza. -/
theorem lower_bound_of_energy {M L A E μ μhi W V : ℝ}
    (hM : 1 ≤ M) (hV : 0 ≤ V) (hWV : W ≤ V) (hμ : μ ≤ μhi)
    (hA : E - M ≤ A) (hVar : (A - μ) ^ 2 ≤ (M - 1) * W)
    (hGap : 0 < E - L - μhi)
    (hMargin : (L - 1) * V < (E - L - μhi) ^ 2) : L ≤ M := by
  by_contra! hlt
  have hltGap : E - L - μhi < A - μ := by linarith
  have hsq : (E - L - μhi) ^ 2 < (A - μ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hltGap)
      (show 0 < (A - μ) + (E - L - μhi) by linarith)]
  have hprod : (M - 1) * V ≤ (L - 1) * V :=
    mul_le_mul_of_nonneg_right (by linarith) hV
  have hvarBound : (M - 1) * W ≤ (M - 1) * V :=
    mul_le_mul_of_nonneg_left hWV (sub_nonneg.mpr hM)
  exact (not_lt_of_ge (hsq.le.trans (hVar.trans (hvarBound.trans hprod)))) hMargin

end P12.CierreEnergia

end
