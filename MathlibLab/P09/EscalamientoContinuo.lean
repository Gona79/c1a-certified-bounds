/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# P09 — Escalamiento continuo preservador de masa y soporte (F05 y soporte de F06)

Formalización en `ℝ` sobre medida de Lebesgue mediante `Measure.integral_comp_mul_left`:
- `convCont`: convolución continua `(f * g)(t) = ∫ x, f x * g (t - x)`.
- `scaleMass`: escalamiento `f_s(x) = s * f (s * x)` para `s > 0`.
- `integral_scaleMass`: conservación de masa bajo escalamiento (`∫ f_s = ∫ f`).
- `convCont_scaleMass`, `autoconvCont_scaleMass` (**F05**): `(f_s * f_s)(t) = s * (f * f)(s * t)`.
- `convCont_support_subset`: soporte de `f * g` contenido en la suma de soportes `[a+c, b+d]`.
-/

@[expose] public section

namespace P09.Continuo

/-- Convolución continua puntual en `ℝ` vía integral de Bochner respecto de Lebesgue. -/
noncomputable def convCont (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, f x * g (t - x)

/-- Escalamiento preservador de masa `f_s(x) = s * f (s * x)`. -/
noncomputable def scaleMass (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  s * f (s * x)

/-- **P09-F05 (masa):** El escalamiento `scaleMass s f` conserva la integral para `s > 0`. -/
theorem integral_scaleMass (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x : ℝ, scaleMass s f x) = ∫ u : ℝ, f u := by
  unfold scaleMass
  rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left f s,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp [hsne]

/-- **P09-F05 (convolución):** `(f_s * g_s)(t) = s * (f * g)(s * t)` para todo `s > 0`. -/
theorem convCont_scaleMass (s : ℝ) (hs : 0 < s) (f g : ℝ → ℝ) (t : ℝ) :
    convCont (scaleMass s f) (scaleMass s g) t = s * convCont f g (s * t) := by
  unfold convCont scaleMass
  have hrew :
      (fun x : ℝ => (s * f (s * x)) * (s * g (s * (t - x)))) =
        fun x : ℝ => (s * s) * (f (s * x) * g (s * t - s * x)) := by
    funext x
    have hsub : s * (t - x) = s * t - s * x := by ring
    rw [hsub]
    ring
  rw [hrew, MeasureTheory.integral_const_mul]
  have hcomp :=
    MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => f u * g (s * t - u)) s
  rw [hcomp, smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp [hsne]

/-- **P09-F05 (autoconvolución):** `(f_s * f_s)(t) = s * (f * f)(s * t)` para todo `s > 0`. -/
theorem autoconvCont_scaleMass (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (t : ℝ) :
    convCont (scaleMass s f) (scaleMass s f) t = s * convCont f f (s * t) :=
  convCont_scaleMass s hs f f t

/-- **P09-F06 (soporte continuo):** Si `f` se anula fuera de `[a, b]` y `g` fuera de `[c, d]`,
entonces `(f * g)(t) = 0` para todo `t ∉ [a + c, b + d]`. -/
theorem convCont_support_subset {a b c d : ℝ} (f g : ℝ → ℝ)
    (hf : ∀ x, x ∉ Set.Icc a b → f x = 0)
    (hg : ∀ y, y ∉ Set.Icc c d → g y = 0)
    (t : ℝ) (ht : t ∉ Set.Icc (a + c) (b + d)) :
    convCont f g t = 0 := by
  unfold convCont
  have hzero : (fun x : ℝ => f x * g (t - x)) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ Set.Icc a b
    · have htx : t - x ∉ Set.Icc c d := by
        intro hmem
        apply ht
        exact ⟨by linarith [hx.1, hmem.1], by linarith [hx.2, hmem.2]⟩
      rw [hg (t - x) htx, mul_zero]
    · rw [hf x hx, zero_mul]
  rw [hzero, MeasureTheory.integral_zero]

end P09.Continuo

end
