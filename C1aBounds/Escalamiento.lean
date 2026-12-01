/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import MathlibLab.P09.EscalamientoContinuo
public import MathlibLab.P11.DesigualdadesBasicas

/-!
# Cambio de escala entre [0,1] y [-1/4,1/4]

Las identidades son puntuales y no suponen integrabilidad de la convolución.
-/

@[expose] public section

namespace C1aBounds

open MeasureTheory

/-- Densidad centrada de masa preservada. -/
noncomputable def centered (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * f (2 * x + 1 / 2)

/-- La traslación y el cambio de escala conservan la masa total. -/
theorem integral_centered (f : ℝ → ℝ) :
    (∫ x, centered f x) = ∫ x, f x := by
  unfold centered
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x : ℝ => f (x + 1 / 2)) 2]
  rw [integral_add_right_eq_self]
  norm_num
  ring

/-- El soporte unitario pasa al intervalo de la definición oficial. -/
theorem centered_support {f : ℝ → ℝ}
    (hf : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0) :
    ∀ x, x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) → centered f x = 0 := by
  intro x hx
  unfold centered
  rw [hf]
  · ring
  · intro h
    apply hx
    constructor <;> linarith [h.1, h.2]

/-- La autoconvolución se multiplica por dos y su argumento pasa a `2t+1`. -/
theorem convCont_centered (f : ℝ → ℝ) (t : ℝ) :
    P09.Continuo.convCont (centered f) (centered f) t =
      2 * P09.Continuo.convCont f f (2 * t + 1) := by
  unfold P09.Continuo.convCont centered
  have hfun : (fun x : ℝ => (2 * f (2 * x + 1 / 2)) *
      (2 * f (2 * (t - x) + 1 / 2))) =
      fun x : ℝ => 4 * (f (2 * x + 1 / 2) *
        f ((2 * t + 1) - (2 * x + 1 / 2))) := by
    funext x
    have harg : 2 * (t - x) + 1 / 2 = (2 * t + 1) - (2 * x + 1 / 2) := by ring
    rw [harg]
    ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ => f (u + 1 / 2) * f (2 * t + 1 - (u + 1 / 2))) 2]
  rw [integral_add_right_eq_self (fun u : ℝ => f u * f (2 * t + 1 - u)) (1 / 2)]
  norm_num
  ring

end C1aBounds

end
