/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import MathlibLab.P11.DesigualdadesBasicas

public section

namespace P12.Truncacion

open Filter MeasureTheory Set
open scoped Topology

/-- Transfiere una cota homogénea en L¹ ∩ L² a toda densidad admisible de P11. -/
theorem lower_bound_of_memLp_two {L M : ℝ} {f : ℝ → ℝ} (hf : P11.IsAdmissible f)
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M)
    (hTwo : ∀ u : ℝ → ℝ, Integrable u volume → MemLp u 2 volume →
      (∀ x, 0 ≤ u x) → (∀ x, x ∉ Icc 0 1 → u x = 0) →
      (∀ᵐ t ∂volume, P09.Continuo.convCont u u t ≤ M) →
      L * (∫ x, u x) ^ 2 ≤ M) : L ≤ M := by
  let u (n : ℕ) (x : ℝ) := min (f x) (n : ℝ)
  have nonneg (n : ℕ) (x : ℝ) : 0 ≤ u n x := le_min (hf.2.1 x) (by positivity)
  have le_f (n : ℕ) (x : ℝ) : u n x ≤ f x := min_le_left _ _
  have meas (n : ℕ) : AEStronglyMeasurable (u n) volume :=
    (hf.1.aestronglyMeasurable.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have int (n : ℕ) : Integrable (u n) volume :=
    hf.1.mono' (meas n) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (nonneg n x)]
      exact le_f n x)
  have masses : Tendsto (fun n => ∫ x, u n x) atTop (𝓝 1) := by
    rw [← hf.2.2.2]
    refine tendsto_integral_of_dominated_convergence f meas hf.1 ?_ ?_
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (nonneg n x)]
        exact le_f n x
    · apply ae_of_all
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (f x)
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop n] with m hm
      exact min_eq_left (hn.le.trans (by exact_mod_cast hm))
  have hprod := (hf.1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.1).prod_right_ae
  have hb (n : ℕ) : L * (∫ x, u n x) ^ 2 ≤ M := by
    have hLp : MemLp (u n) 2 volume := by
      apply (memLp_two_iff_integrable_sq (meas n)).2
      refine ((int n).const_mul (n : ℝ)).mono'
        (((meas n).aemeasurable.pow_const 2).aestronglyMeasurable) ?_
      apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (nonneg n x)
    refine hTwo (u n) (int n) hLp (nonneg n) ?_ ?_
    · intro x hx
      simp [u, hf.2.2.1 x hx]
    · filter_upwards [hprod, hM] with t ht hm
      refine le_trans ?_ hm
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => mul_nonneg (nonneg n x) (nonneg n (t - x))
      · exact ht
      · exact ae_of_all _ fun x =>
          mul_le_mul (le_f n x) (le_f n (t - x)) (nonneg n (t - x)) (hf.2.1 x)
  have hlim : Tendsto (fun n => L * (∫ x, u n x) ^ 2) atTop (𝓝 (L * 1 ^ 2)) :=
    tendsto_const_nhds.mul (masses.pow 2)
  simpa using le_of_tendsto hlim (Eventually.of_forall hb)

end P12.Truncacion

end
