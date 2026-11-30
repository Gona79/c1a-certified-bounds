/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import MathlibLab.P12.CotaInferiorFrontera
public import C1aBounds.Superior

public section

namespace C1aBounds

open MeasureTheory

/-- Cota universal en la clase admisible de densidades de masa uno en [0,1]. -/
theorem lower_bound {f : ℝ → ℝ} (hf : P11.IsAdmissible f) {M : ℝ}
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) :
    (102476 : ℝ) / 78125 ≤ 2 * M :=
  P12.CotaInferiorFrontera.autoconv_lower_bound_S_13116928 hf hM

/-- Densidad admisible con la cota superior puntual en la escala C. -/
theorem upper_bound :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤
        (6110077422976451092894456531124224 : ℝ) / 8132323564866346800956367528162722 :=
  P12.SuperiorEmpaquetada.certified_upper_bound

end C1aBounds

end
