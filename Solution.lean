/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import C1aBounds.InferiorOficial
public import C1aBounds.SuperiorOficial
public import C1aBounds.Superior

public section

namespace C1aBounds

open MeasureTheory

/-- Cota universal original para densidades de masa uno en [0,1]. -/
theorem normalized_lower_bound {f : ℝ → ℝ} (hf : P11.IsAdmissible f) {M : ℝ}
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) :
    (102476 : ℝ) / 78125 ≤ 2 * M :=
  P12.CotaInferiorFrontera.autoconv_lower_bound_S_13116928 hf hM

/-- Testigo original de la cota superior en la escala local C. -/
theorem normalized_upper_bound :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤
        (6110077422976451092894456531124224 : ℝ) / 8132323564866346800956367528162722 :=
  P12.SuperiorEmpaquetada.certified_upper_bound

/-- Cota inferior certificada contra la definición oficial de C1a. -/
theorem lower_bound : (102476 : ℝ) / 78125 ≤ Constant1a.C1a := by
  let a : Fin 1 → ℝ := fun _ => 1
  let f := P09.InterfazP10.stepFn a
  have hf : P11.IsAdmissible f := P11.CotaNoTrivial.stepFn_admissible_of_pmf
    (by decide) a (by intro i; norm_num [a]) (by simp [a])
  have hlp : MemLp f 2 := memLp_stepFn a
  have hM : ∀ t, P09.Continuo.convCont f f t ≤ ∫ x, f x * f x := by
    intro t
    have h := official_convolution_le_energy hlp t
    convert h using 1
    unfold P09.Continuo.convCont
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  unfold Constant1a.C1a
  apply le_csSup (official_constants_bddAbove_of_witness hf hlp hM)
  intro g hn hg
  exact official_lower_inequality hn hg

/-- Cota superior certificada contra la definición oficial de C1a. -/
theorem upper_bound : Constant1a.C1a ≤
    (6110077422976451092894456531124224 : ℝ) / 4066161782433173400478183764081361 := by
  obtain ⟨f, hf, hlp, hM⟩ := P12.SuperiorEmpaquetada.certified_upper_bound_memLp
  have h := official_upper_of_witness hf hlp hM
  norm_num at h ⊢
  exact h

end C1aBounds

end
