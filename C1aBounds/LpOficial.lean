/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import C1aBounds.Defs
public import C1aBounds.Escalamiento
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Integrabilidad y supremos de la definición oficial

Las cotas de supremo se justifican antes de aplicar las reglas de `sSup` en ℝ.
-/

@[expose] public section

namespace C1aBounds

open MeasureTheory Set

/-- Trasladar y dilatar preserva la pertenencia a L². -/
theorem memLp_centered {f : ℝ → ℝ} (hf : MemLp f 2) : MemLp (centered f) 2 := by
  have ht : MemLp (fun x : ℝ => f (x + 1 / 2)) 2 :=
    hf.comp_measurePreserving (measurePreserving_add_right volume (1 / 2))
  have hm : MemLp (fun x : ℝ => f (x + 1 / 2)) 2
      (Measure.map (fun x : ℝ => 2 * x) volume) := by
    rw [Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
    exact ht.smul_measure (by finiteness)
  exact (hm.comp_of_map (measurable_const_mul 2).aemeasurable).const_mul 2

/-- Toda función escalonada finita de P09 pertenece a L². -/
theorem memLp_stepFn {N : ℕ} (a : Fin N → ℝ) :
    MemLp (P09.InterfazP10.stepFn a) 2 := by
  unfold P09.InterfazP10.stepFn
  apply memLp_finsetSum
  intro i _
  exact (memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet 1
    (Or.inr measure_Ico_lt_top.ne)).const_mul _

/-- La autoconvolución de una función L² está acotada por su energía cuadrática. -/
theorem official_convolution_le_energy {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    (∫ x, f (t - x) * f x) ≤ ∫ x, f x * f x := by
  have hs : Integrable (fun x => f x * f x) := hf.integrable_mul hf
  have ht := hf.comp_measurePreserving (volume.measurePreserving_sub_left t)
  have hp := ht.integrable_mul hf
  have hb : (∫ x, 2 * (f (t - x) * f x)) ≤
      ∫ x, f (t - x) * f (t - x) + f x * f x := by
    apply integral_mono (hp.const_mul 2) ((hs.comp_sub_left t).add hs)
    intro x
    change 2 * (f (t - x) * f x) ≤ f (t - x) * f (t - x) + f x * f x
    nlinarith [sq_nonneg (f (t - x) - f x)]
  rw [integral_const_mul, integral_add (hs.comp_sub_left t) hs,
    integral_sub_left_eq_self (fun x => f x * f x) volume t] at hb
  linarith

/-- El conjunto de valores de convolución del enunciado oficial tiene cota superior. -/
theorem official_peak_bddAbove {f : ℝ → ℝ} (hf : MemLp f 2) :
    BddAbove {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
  refine ⟨∫ x, f x * f x, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact official_convolution_le_energy hf t

/-- El supremo oficial es no negativo para funciones no negativas. -/
theorem official_peak_nonneg {f : ℝ → ℝ} (hf : MemLp f 2) (hn : 0 ≤ f) :
    0 ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
  apply le_trans (show 0 ≤ ∫ x, f (0 - x) * f x from
    integral_nonneg (fun x => mul_nonneg (hn _) (hn _)))
  apply le_csSup (official_peak_bddAbove hf)
  exact ⟨0, by norm_num, rfl⟩

/-- Cero pertenece al conjunto de constantes admisibles de la definición oficial. -/
theorem official_zero_valid :
    (0 : ℝ) ∈ {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}} := by
  intro f hn hf
  simpa only [zero_mul] using official_peak_nonneg hf hn

end C1aBounds

end
