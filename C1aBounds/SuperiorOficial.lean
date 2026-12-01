/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import C1aBounds.Normalizacion

/-!
# Paso de un testigo L² a la constante oficial
-/

public section

namespace C1aBounds

open MeasureTheory Set

/-- Cada constante admisible queda acotada por un testigo L2 normalizado. -/
theorem valid_constant_le_of_witness {f : Real -> Real} (hf : P11.IsAdmissible f)
    (hlp : MemLp f 2) {M : Real} (hM : forall t, P09.Continuo.convCont f f t <= M)
    {c : Real} (hc : forall {g : Real -> Real}, 0 <= g -> MemLp g 2 ->
      c * (∫ x in (-1 / 4)..(1 / 4), g x) ^ 2 <=
        sSup {∫ x, g (t - x) * g x | t ∈ Icc (-1 / 2 : Real) (1 / 2)}) :
    c <= 2 * M := by
  have hn : 0 ≤ centered f := fun x => mul_nonneg (by norm_num) (hf.2.1 _)
  have hmass : (∫ x in (-1 / 4 : ℝ)..(1 / 4), centered f x) = 1 := by
    rw [interval_mass_of_centered_support (centered_support hf.2.2.1),
      integral_centered, hf.2.2.2]
  have h := hc hn (memLp_centered hlp)
  rw [hmass, one_pow, mul_one] at h
  apply h.trans
  apply csSup_le (s := {∫ x, centered f (t - x) * centered f x |
    t ∈ Icc (-1 / 2 : ℝ) (1 / 2)})
    ⟨∫ x, centered f (0 - x) * centered f x, 0, by norm_num, rfl⟩
  rintro y ⟨t, _, rfl⟩
  have heq : (∫ x, centered f (t - x) * centered f x) =
      P09.Continuo.convCont (centered f) (centered f) t := by
    unfold P09.Continuo.convCont
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [heq, convCont_centered]
  exact mul_le_mul_of_nonneg_left (hM _) (by norm_num)

/-- El testigo finito prueba la acotacion del conjunto de constantes admisibles. -/
theorem official_constants_bddAbove_of_witness {f : Real -> Real}
    (hf : P11.IsAdmissible f) (hlp : MemLp f 2) {M : Real}
    (hM : forall t, P09.Continuo.convCont f f t <= M) :
    BddAbove {c : Real | forall {g : Real -> Real}, 0 <= g -> MemLp g 2 ->
      c * (∫ x in (-1 / 4)..(1 / 4), g x) ^ 2 <=
        sSup {∫ x, g (t - x) * g x | t ∈ Icc (-1 / 2 : Real) (1 / 2)}} := by
  exact ⟨2 * M, fun c hc => valid_constant_le_of_witness hf hlp hM (fun {g} hn hg => hc hn hg)⟩

/-- Un testigo admisible L2 controla la constante oficial con factor de escala dos. -/
theorem official_upper_of_witness {f : Real -> Real} (hf : P11.IsAdmissible f)
    (hlp : MemLp f 2) {M : Real} (hM : forall t, P09.Continuo.convCont f f t <= M) :
    Constant1a.C1a <= 2 * M := by
  unfold Constant1a.C1a
  exact csSup_le ⟨0, official_zero_valid⟩
    (fun c hc => valid_constant_le_of_witness hf hlp hM (fun {g} hn hg => hc hn hg))

end C1aBounds

end
