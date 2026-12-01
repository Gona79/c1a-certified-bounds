/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
See LICENSES/Apache-2.0.txt.

Definition extracted from FormalConjectures/OptimizationConstants/1a.lean,
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Local adaptation: specific Mathlib imports; registry attributes omitted.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Definición oficial de la constante C1a

El cuerpo y los cuantificadores se conservan literalmente desde la revisión fijada.
No se importan los resultados pendientes del archivo original.
-/

@[expose] public section

open MeasureTheory Set

namespace Constant1a

/-- Constante oficial: funciones no negativas globalmente cuadrado-integrables. -/
noncomputable def C1a : ℝ :=
  sSup {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}}

end Constant1a

namespace C1aBounds

/-- Cota inferior que debe satisfacer la constante oficial. -/
theorem lower_bound : (102476 : Real) / 78125 ≤ Constant1a.C1a := by
  sorry

/-- Cota superior que debe satisfacer la constante oficial. -/
theorem upper_bound : Constant1a.C1a ≤
    (6110077422976451092894456531124224 : Real) / 4066161782433173400478183764081361 := by
  sorry

end C1aBounds

end
