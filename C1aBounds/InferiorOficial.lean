/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import C1aBounds.Normalizacion
public import MathlibLab.P12.CotaInferiorFrontera

/-!
# Desigualdad inferior para las funciones del enunciado oficial

La restricción al intervalo central reduce la autoconvolución de una función no negativa.
La masa nula se trata por separado; no se divide por ella.
-/

public section

namespace C1aBounds

open MeasureTheory Set

/-- La cota certificada vale para toda función no negativa de L² en la escala oficial. -/
theorem official_lower_inequality {f : ℝ → ℝ} (hn : 0 ≤ f) (hf : MemLp f 2) :
    (102476 : ℝ) / 78125 * (∫ x in (-1 / 4)..(1 / 4), f x) ^ 2 ≤
      sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
  let g := (Icc (-1 / 4 : ℝ) (1 / 4)).indicator f
  let K := sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  have hgn : 0 ≤ g := fun x => indicator_nonneg (fun y _ => hn y) x
  have hgs : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → g x = 0 := by
    intro x hx
    exact indicator_of_notMem hx f
  have hglp : MemLp g 2 := hf.indicator measurableSet_Icc.nullMeasurableSet
  have hgi : Integrable g := by
    change Integrable ((Icc (-1 / 4 : ℝ) (1 / 4)).indicator f)
    rw [integrable_indicator_iff measurableSet_Icc]
    exact MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
      (hf.mono_measure Measure.restrict_le_self)
  have hgle : ∀ x, g x ≤ f x := by
    intro x
    by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
    · exact le_of_eq (indicator_of_mem hx f)
    · change (Icc (-1 / 4 : ℝ) (1 / 4)).indicator f x ≤ f x
      rw [indicator_of_notMem hx]
      exact hn x
  have hm_eq : (∫ x, g x) = ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x := by
    rw [show (∫ x, g x) = ∫ x in Icc (-1 / 4 : ℝ) (1 / 4), f x from
      integral_indicator measurableSet_Icc]
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  have hK : 0 ≤ K := official_peak_nonneg hf hn
  rw [← hm_eq]
  have hm : 0 ≤ ∫ x, g x := integral_nonneg hgn
  rcases hm.eq_or_lt with hm | hm
  · rw [← hm]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using hK
  have hgp : ∀ t, P09.Continuo.convCont g g t ≤ K := by
    intro t
    by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · apply le_trans _ (le_csSup (official_peak_bddAbove hf) ⟨t, ht, rfl⟩)
      have hgt := hglp.comp_measurePreserving (volume.measurePreserving_sub_left t)
      have hft := hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
      unfold P09.Continuo.convCont
      apply integral_mono (hglp.integrable_mul hgt) (hft.integrable_mul hf)
      intro x
      calc
        g x * g (t - x) ≤ f x * f (t - x) :=
          mul_le_mul (hgle x) (hgle (t - x)) (hgn _) (hn _)
        _ = f (t - x) * f x := mul_comm _ _
    · have hs := P09.Continuo.convCont_support_subset g g hgs hgs t
      have heq : (-1 / 4 : ℝ) + (-1 / 4) = -1 / 2 := by norm_num
      have heq' : (1 / 4 : ℝ) + (1 / 4) = 1 / 2 := by norm_num
      rw [heq, heq'] at hs
      rw [hs ht]
      exact hK
  have had := normalized_unitized_admissible hgi hgn hgs hm
  have hbound : ∀ t, P09.Continuo.convCont
      (fun x => unitized g x / (∫ y, g y))
      (fun x => unitized g x / (∫ y, g y)) t ≤ (K / 2) / (∫ y, g y) ^ 2 := by
    intro t
    rw [convCont_div, convCont_unitized]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (hgp _) (by norm_num)) (sq_nonneg _)
  have h := P12.CotaInferiorFrontera.autoconv_lower_bound_S_13116928 had
    (Filter.Eventually.of_forall hbound)
  have h' : (102476 : ℝ) / 78125 ≤ K / (∫ y, g y) ^ 2 := by
    convert h using 1
    ring
  exact (le_div_iff₀ (sq_pos_of_pos hm)).mp h'

end C1aBounds

end
