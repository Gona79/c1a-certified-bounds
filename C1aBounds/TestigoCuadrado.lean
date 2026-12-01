/-
Copyright (c) 2026 Will Kirschenman and Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Will Kirschenman, Gona79
-/
module

public import C1aBounds.LpOficial
public import MathlibLab.P12.Kronecker

/-!
# Testigo escalonado cuadrado-integrable

Refuerzo del puente del laboratorio: conserva la prueba y agrega pertenencia a L2.
-/

public section

namespace P12.Kronecker

open Finset

theorem exists_admissible_memLp_of_packed
    {B N amax M fuel₁ fuel₂ A D p q : ℕ}
    (hN : 1 ≤ N) (hA : A < B ^ N)
    (hamax : chk B amax fuel₁ A N = true) (hB : N * amax ^ 2 < B)
    (hM : chk B M fuel₂ (A * A) (2 * N) = true)
    (hD : 0 < D) (hSum : D ≤ dsum B fuel₁ A N) (hq : 0 < q)
    (hRatio : q * N * M ≤ p * D ^ 2) :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧ MeasureTheory.MemLp f 2 ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤ (p : ℝ) / (q : ℝ) := by
  let b : Fin N → ℕ := fun i => digit B A i
  let mass := ∑ i : Fin N, b i
  have hmass : D ≤ mass := by
    have h := hSum.trans (dsum_le B fuel₁ A N)
    simpa only [mass, b, Fin.sum_univ_eq_sum_range] using h
  have hmasspos := lt_of_lt_of_le hD hmass
  have hconv (k : Fin (2 * N - 1)) :
      P09.InterfazP10.intAutoconv b k ≤ M := by
    rw [← conv_eq_intAutoconv]
    exact kron_cert B N amax M fuel₁ fuel₂ A hA hamax hB hM k (by omega)
  have hcert (k : Fin (2 * N - 1)) :
      q * N * P09.InterfazP10.intAutoconv b k ≤ p * mass ^ 2 := by
    calc
      _ ≤ q * N * M := Nat.mul_le_mul_left _ (hconv k)
      _ ≤ p * D ^ 2 := hRatio
      _ ≤ _ := by gcongr
  have hsound := P10.continuous_peak_cert_sound hN b mass p q hmasspos hq rfl hcert
  let aQ := P09.InterfazP10.ratWeight b mass
  let aR : Fin N → ℝ := fun i => (aQ i : ℝ)
  have hpmf : P05.IsPMF aQ := P09.InterfazP10.ratWeight_isPMF b mass hmasspos rfl
  have hnn (i : Fin N) : 0 ≤ aR i := by
    change (0 : ℝ) ≤ (aQ i : ℝ)
    exact_mod_cast hpmf.1 i
  have htotal : ∑ i : Fin N, aR i = 1 := by
    change (∑ i : Fin N, (aQ i : ℝ)) = 1
    have h : (∑ i : Fin N, aQ i) = 1 := hpmf.2
    exact_mod_cast h
  exact ⟨P09.InterfazP10.stepFn aR,
    P11.CotaNoTrivial.stepFn_admissible_of_pmf hN aR hnn htotal,
    C1aBounds.memLp_stepFn aR, hsound.2.2.2.2⟩

end P12.Kronecker

end
