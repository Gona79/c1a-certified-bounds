/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import C1aBounds.LpOficial

/-!
# Traslado inverso y normalización de masa
-/

@[expose] public section

namespace C1aBounds

open MeasureTheory Set

/-- Cambio inverso hacia el soporte unitario. -/
noncomputable def unitized (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f ((x - 1 / 2) / 2) / 2

/-- Los dos cambios afines son inversos. -/
theorem centered_unitized (f : ℝ → ℝ) : centered (unitized f) = f := by
  funext x
  unfold centered unitized
  have hx : ((2 * x + 1 / 2) - 1 / 2) / 2 = x := by ring
  rw [hx]
  ring

/-- El cambio inverso conserva la integral. -/
theorem integral_unitized (f : ℝ → ℝ) :
    (∫ x, unitized f x) = ∫ x, f x := by
  rw [← integral_centered (unitized f), centered_unitized]

/-- El cambio inverso conserva integrabilidad. -/
theorem integrable_unitized {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (unitized f) := by
  have h := (hf.comp_div (by norm_num : (2 : ℝ) ≠ 0)).comp_add_right (-1 / 2)
  change Integrable (fun x => f ((x - 1 / 2) / 2) / 2)
  simpa only [sub_eq_add_neg, neg_div] using h.div_const 2

/-- El soporte centrado pasa al intervalo unitario. -/
theorem unitized_support {f : ℝ → ℝ}
    (hf : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0) :
    ∀ x, x ∉ Icc (0 : ℝ) 1 → unitized f x = 0 := by
  intro x hx
  unfold unitized
  rw [hf, zero_div]
  intro h
  apply hx
  constructor <;> linarith [h.1, h.2]

/-- La convolución inversa incluye exactamente el factor un medio. -/
theorem convCont_unitized (f : ℝ → ℝ) (t : ℝ) :
    P09.Continuo.convCont (unitized f) (unitized f) t =
      P09.Continuo.convCont f f ((t - 1) / 2) / 2 := by
  have h := convCont_centered (unitized f) ((t - 1) / 2)
  rw [centered_unitized] at h
  have ht : 2 * ((t - 1) / 2) + 1 = t := by ring
  rw [ht] at h
  linarith

/-- Dividir las alturas por la masa divide la convolución por su cuadrado. -/
theorem convCont_div (f : ℝ → ℝ) (m t : ℝ) :
    P09.Continuo.convCont (fun x => f x / m) (fun x => f x / m) t =
      P09.Continuo.convCont f f t / m ^ 2 := by
  unfold P09.Continuo.convCont
  simp_rw [div_mul_div_comm, ← sq]
  exact integral_div _ _

/-- Toda función positiva de soporte centrado y masa positiva produce una densidad admisible. -/
theorem normalized_unitized_admissible {f : ℝ → ℝ}
    (hi : Integrable f) (hn : 0 ≤ f)
    (hs : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0)
    (hm : 0 < ∫ x, f x) :
    P11.IsAdmissible (fun x => unitized f x / (∫ y, f y)) := by
  refine ⟨(integrable_unitized hi).div_const _, ?_, ?_, ?_⟩
  · intro x
    exact div_nonneg (div_nonneg (hn _) (by norm_num)) hm.le
  · intro x hx
    change unitized f x / (∫ y, f y) = 0
    rw [unitized_support hs x hx, zero_div]
  · rw [integral_div, integral_unitized, div_self hm.ne']

/-- La masa del soporte centrado puede escribirse como integral de intervalo. -/
theorem interval_mass_of_centered_support {f : ℝ → ℝ}
    (hs : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0) :
    (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hs

end C1aBounds

end
