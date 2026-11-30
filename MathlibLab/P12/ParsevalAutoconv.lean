/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P09.EscalamientoContinuo
public import MathlibLab.P11.DesigualdadesBasicas
public import MathlibLab.P12.BesselEnergia
public import MathlibLab.P12.Truncacion

/-!
# P12 — Identidad de energía L² entre autoconvolución y autocorrelación

Demuestra la igualdad `‖g * g‖₂² = ‖g ⋆ g‖₂²` para funciones no negativas `g ∈ L¹(ℝ)` mediante
Tonelli e invariancia por traslación (sin transformada de Fourier), deriva la cota de varianza
sobre `[-1/2, 1/2]` reutilizando `P12.BesselEnergia`, y establece el reescalamiento desde
`[-1/4, 1/4]` hasta la clase admisible `P11.IsAdmissible` en `[0, 1]` vía `P12.Truncacion`.
-/

@[expose] public section

namespace P12.ParsevalAutoconv

open MeasureTheory Set
open scoped InnerProductSpace

/-- Autocorrelación continua `(g ⋆ g)(t) = ∫ x, g x * g (x - t)`, expresada como convolución
de `g` con su reflexión `y ↦ g (-y)`. -/
noncomputable def autocorrCont (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  P09.Continuo.convCont g (fun y => g (-y)) t

/-- Fórmula explícita de la autocorrelación continua. -/
theorem autocorrCont_eq (g : ℝ → ℝ) (t : ℝ) :
    autocorrCont g t = ∫ x : ℝ, g x * g (x - t) := by
  unfold autocorrCont P09.Continuo.convCont
  congr 1
  funext x
  dsimp only
  rw [neg_sub]

/-- La reflexión `y ↦ g (-y)` de una función integrable en `ℝ` es integrable. -/
private theorem integrable_comp_neg_real {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun y : ℝ => g (-y)) volume := by
  simpa using hg.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)

/-- La autocorrelación de una función integrable es integrable. -/
theorem integrable_autocorrCont {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (autocorrCont g) volume :=
  P11.integrable_convCont hg (integrable_comp_neg_real hg)

/-- Masa integral de la autocorrelación continua: `∫ (g ⋆ g) = (∫ g)²`. -/
theorem integral_autocorrCont {g : ℝ → ℝ} (hg : Integrable g volume) :
    (∫ t : ℝ, autocorrCont g t) = (∫ x : ℝ, g x) ^ 2 := by
  unfold autocorrCont
  rw [P11.integral_convCont hg (integrable_comp_neg_real hg)]
  have hneg : (∫ y : ℝ, g (-y)) = ∫ x : ℝ, g x := by
    have h := Measure.integral_comp_mul_left g (-1 : ℝ)
    simpa using h
  rw [hneg, sq]

/-- No negatividad puntual de la autocorrelación para funciones no negativas. -/
theorem autocorrCont_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (t : ℝ) :
    0 ≤ autocorrCont g t :=
  P11.convCont_nonneg hg (fun y => hg (-y)) t

/-- Si `g` se anula fuera de `[-1/4, 1/4]`, `g ⋆ g` se anula fuera de `[-1/2, 1/2]`. -/
theorem autocorrCont_support_half {g : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    (t : ℝ) (ht : t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    autocorrCont g t = 0 := by
  have hneg : ∀ y : ℝ, y ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g (-y) = 0 := by
    intro y hy
    apply hsupp (-y)
    intro hmem
    apply hy
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have ht' : t ∉ Icc (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) ((1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
    convert ht using 2
    norm_num
  exact P09.Continuo.convCont_support_subset g (fun y => g (-y)) hsupp hneg t ht'

/-- Si `g` se anula fuera de `[-1/4, 1/4]`, `g * g` se anula fuera de `[-1/2, 1/2]`. -/
theorem autoconvCont_support_half {g : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    (t : ℝ) (ht : t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    P09.Continuo.convCont g g t = 0 := by
  have ht' : t ∉ Icc (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) ((1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
    convert ht using 2
    norm_num
  exact P09.Continuo.convCont_support_subset g g hsupp hsupp t ht'

/-- Identidad L² en `ENNReal` por Tonelli e invariancia por traslación:
`∫⁻ t, (g * g)(t)² = ∫⁻ s, (g ⋆ g)(s)²` para toda función medible no negativa `g`. -/
theorem lintegral_sq_autoconv_eq_autocorr {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) :
    (∫⁻ t : ℝ, ENNReal.ofReal (P09.Continuo.convCont g g t) ^ 2) =
      ∫⁻ s : ℝ, ENNReal.ofReal (autocorrCont g s) ^ 2 := by
  let G : ℝ → ENNReal := fun x => ENNReal.ofReal (g x)
  have hGm : AEMeasurable G volume :=
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hconv_ae : ∀ᵐ t ∂volume,
      ENNReal.ofReal (P09.Continuo.convCont g g t) = ∫⁻ x : ℝ, G x * G (t - x) := by
    have hprod := (hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_int).prod_right_ae
    filter_upwards [hprod] with t ht
    change Integrable (fun x : ℝ => g x * g (t - x)) volume at ht
    unfold P09.Continuo.convCont
    rw [ofReal_integral_eq_lintegral_ofReal ht
      (ae_of_all _ fun x => mul_nonneg (hg_nn x) (hg_nn (t - x)))]
    refine lintegral_congr fun x => ?_
    exact ENNReal.ofReal_mul (hg_nn x)
  have hcorr_ae : ∀ᵐ s ∂volume,
      ENNReal.ofReal (autocorrCont g s) = ∫⁻ x : ℝ, G x * G (x - s) := by
    have hprod :=
      (hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_comp_neg_real hg_int)).prod_right_ae
    filter_upwards [hprod] with s hs
    change Integrable (fun x : ℝ => g x * g (-(s - x))) volume at hs
    unfold autocorrCont P09.Continuo.convCont
    rw [ofReal_integral_eq_lintegral_ofReal hs
      (ae_of_all _ fun x => mul_nonneg (hg_nn x) (hg_nn (-(s - x))))]
    refine lintegral_congr fun x => ?_
    rw [neg_sub, ENNReal.ofReal_mul (hg_nn x)]
  have hlhs :
      (∫⁻ t : ℝ, ENNReal.ofReal (P09.Continuo.convCont g g t) ^ 2) =
        ∫⁻ t : ℝ, (∫⁻ x : ℝ, G x * G (t - x)) * (∫⁻ y : ℝ, G y * G (t - y)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hconv_ae] with t ht
    rw [ht, sq]
  have hrhs :
      (∫⁻ s : ℝ, ENNReal.ofReal (autocorrCont g s) ^ 2) =
        ∫⁻ s : ℝ, (∫⁻ x : ℝ, G x * G (x - s)) * (∫⁻ u : ℝ, G u * G (u - s)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hcorr_ae] with s hs
    rw [hs, sq]
  rw [hlhs, hrhs]
  obtain ⟨G', hG'm, hGG'⟩ := hGm
  have hswap1 :
      (∫⁻ t : ℝ, (∫⁻ x : ℝ, G x * G (t - x)) * (∫⁻ y : ℝ, G y * G (t - y))) =
        ∫⁻ t : ℝ, (∫⁻ x : ℝ, G' x * G' (t - x)) * (∫⁻ y : ℝ, G' y * G' (t - y)) := by
    refine lintegral_congr fun t => ?_
    have hqmp_sub : QuasiMeasurePreserving (fun x : ℝ => t - x) volume volume := by
      have h1 := (measurePreserving_add_left volume t).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num))
      convert h1 using 1
      funext x
      simp [sub_eq_add_neg]
    have hsub : ∀ᵐ x ∂volume, G (t - x) = G' (t - x) := hqmp_sub.ae hGG'
    have h1 : (∫⁻ x : ℝ, G x * G (t - x)) = ∫⁻ x : ℝ, G' x * G' (t - x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hGG', hsub] with x hx1 hx2
      rw [hx1, hx2]
    rw [h1]
  have hswap2 :
      (∫⁻ s : ℝ, (∫⁻ x : ℝ, G x * G (x - s)) * (∫⁻ u : ℝ, G u * G (u - s))) =
        ∫⁻ s : ℝ, (∫⁻ x : ℝ, G' x * G' (x - s)) * (∫⁻ u : ℝ, G' u * G' (u - s)) := by
    refine lintegral_congr fun s => ?_
    have hsub : ∀ᵐ x ∂volume, G (x - s) = G' (x - s) :=
      (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae hGG'
    have h1 : (∫⁻ x : ℝ, G x * G (x - s)) = ∫⁻ x : ℝ, G' x * G' (x - s) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hGG', hsub] with x hx1 hx2
      rw [hx1, hx2]
    rw [h1]
  rw [hswap1, hswap2]
  have hmeas_txy : Measurable fun p : (ℝ × ℝ) × ℝ =>
      G' p.1.2 * G' (p.1.1 - p.1.2) * (G' p.2 * G' (p.1.1 - p.2)) :=
    ((hG'm.comp (measurable_snd.comp measurable_fst)).mul
      (hG'm.comp ((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)))).mul
    ((hG'm.comp measurable_snd).mul
      (hG'm.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)))
  calc
    (∫⁻ t : ℝ, (∫⁻ x : ℝ, G' x * G' (t - x)) * (∫⁻ y : ℝ, G' y * G' (t - y)))
        = ∫⁻ t : ℝ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            G' x * G' (t - x) * (G' y * G' (t - y)) := by
          refine lintegral_congr fun t => ?_
          rw [← lintegral_mul_const (f := fun x : ℝ => G' x * G' (t - x)) _
            (hG'm.mul (hG'm.comp (measurable_const.sub measurable_id)))]
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul (f := fun y : ℝ => G' y * G' (t - y)) _
            (hG'm.mul (hG'm.comp (measurable_const.sub measurable_id)))]
    _ = ∫⁻ x : ℝ, ∫⁻ t : ℝ, ∫⁻ y : ℝ,
          G' x * G' (t - x) * (G' y * G' (t - y)) := by
          refine lintegral_lintegral_swap ?_
          exact (hmeas_txy.lintegral_prod_right').aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ t : ℝ,
          G' x * G' (t - x) * (G' y * G' (t - y)) := by
          refine lintegral_congr fun x => ?_
          refine lintegral_lintegral_swap ?_
          exact (((hG'm.comp measurable_const).mul
            (hG'm.comp (measurable_fst.sub measurable_const))).mul
            ((hG'm.comp measurable_snd).mul
            (hG'm.comp (measurable_fst.sub measurable_snd)))).aemeasurable
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ u : ℝ,
          G' x * G' u * (G' y * G' (u + x - y)) := by
          refine lintegral_congr fun x => lintegral_congr fun y => ?_
          rw [← lintegral_add_right_eq_self
            (fun u : ℝ => G' x * G' (u - x) * (G' y * G' (u - y))) x]
          refine lintegral_congr fun u => ?_
          rw [add_sub_cancel_right]
    _ = ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ u : ℝ,
          G' x * G' u * (G' (x + s) * G' (u - s)) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_add_left_eq_self
            (fun y : ℝ => ∫⁻ u : ℝ, G' x * G' u * (G' y * G' (u + x - y))) x]
          refine lintegral_congr fun s => lintegral_congr fun u => ?_
          have hsub : u + x - (x + s) = u - s := by ring
          rw [hsub]
    _ = ∫⁻ s : ℝ, ∫⁻ x : ℝ, ∫⁻ u : ℝ,
          G' x * G' u * (G' (x + s) * G' (u - s)) := by
          refine lintegral_lintegral_swap ?_
          have hm : Measurable fun p : (ℝ × ℝ) × ℝ =>
              G' p.1.1 * G' p.2 * (G' (p.1.1 + p.1.2) * G' (p.2 - p.1.2)) :=
            ((hG'm.comp (measurable_fst.comp measurable_fst)).mul
              (hG'm.comp measurable_snd)).mul
            ((hG'm.comp ((measurable_fst.comp measurable_fst).add
              (measurable_snd.comp measurable_fst))).mul
              (hG'm.comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
          exact (hm.lintegral_prod_right').aemeasurable
    _ = ∫⁻ s : ℝ, (∫⁻ x : ℝ, G' x * G' (x + s)) * (∫⁻ u : ℝ, G' u * G' (u - s)) := by
          refine lintegral_congr fun s => ?_
          rw [← lintegral_mul_const (f := fun x : ℝ => G' x * G' (x + s)) _
            (hG'm.mul (hG'm.comp (measurable_id.add measurable_const)))]
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul (f := fun u : ℝ => G' u * G' (u - s)) _
            (hG'm.mul (hG'm.comp (measurable_id.sub measurable_const)))]
          refine lintegral_congr fun u => ?_
          ring
    _ = ∫⁻ s : ℝ, (∫⁻ x : ℝ, G' x * G' (x - s)) * (∫⁻ u : ℝ, G' u * G' (u - s)) := by
          refine lintegral_congr fun s => ?_
          congr 1
          rw [← lintegral_sub_right_eq_self (fun x : ℝ => G' x * G' (x + s)) s]
          refine lintegral_congr fun x => ?_
          rw [sub_add_cancel, mul_comm]

/-- Cota L² de la autocorrelación a partir del supremo esencial `M` de la autoconvolución. -/
theorem integral_sq_autocorr_le {g : ℝ → ℝ} {M : ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_mass : (∫ x : ℝ, g x) = 1)
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont g g t ≤ M) :
    MemLp (autocorrCont g) 2 volume ∧ (∫ s : ℝ, (autocorrCont g s) ^ 2) ≤ M := by
  have hconv_int : Integrable (P09.Continuo.convCont g g) volume :=
    P11.integrable_convCont hg_int hg_int
  have hconv_nn : ∀ t, 0 ≤ P09.Continuo.convCont g g t := P11.convCont_nonneg hg_nn hg_nn
  have hconv_mass : (∫ t : ℝ, P09.Continuo.convCont g g t) = 1 := by
    rw [P11.integral_convCont hg_int hg_int, hg_mass, mul_one]
  have hM_nn : 0 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hzero : ∀ᵐ t ∂volume, P09.Continuo.convCont g g t = 0 := by
      filter_upwards [hM] with t ht
      linarith [hconv_nn t]
    have : (∫ t : ℝ, P09.Continuo.convCont g g t) = 0 := by
      rw [integral_congr_ae hzero, integral_zero]
    linarith
  have hconv_sq_le :
      (∫⁻ t : ℝ, ENNReal.ofReal (P09.Continuo.convCont g g t) ^ 2) ≤ ENNReal.ofReal M := by
    calc
      (∫⁻ t : ℝ, ENNReal.ofReal (P09.Continuo.convCont g g t) ^ 2)
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal M * ENNReal.ofReal (P09.Continuo.convCont g g t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hM] with t ht
            rw [sq]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ht) (bot_le)
      _ = ENNReal.ofReal M * ∫⁻ t : ℝ, ENNReal.ofReal (P09.Continuo.convCont g g t) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ENNReal.ofReal (∫ t : ℝ, P09.Continuo.convCont g g t) := by
            rw [ofReal_integral_eq_lintegral_ofReal hconv_int (ae_of_all _ hconv_nn)]
      _ = ENNReal.ofReal M := by rw [hconv_mass, ENNReal.ofReal_one, mul_one]
  have hcorr_sq_le :
      (∫⁻ s : ℝ, ENNReal.ofReal (autocorrCont g s) ^ 2) ≤ ENNReal.ofReal M := by
    rw [← lintegral_sq_autoconv_eq_autocorr hg_int hg_nn]
    exact hconv_sq_le
  have hcorr_int : Integrable (autocorrCont g) volume := integrable_autocorrCont hg_int
  have hcorr_nn : ∀ s, 0 ≤ autocorrCont g s := autocorrCont_nonneg hg_nn
  have hcorr_sq_int : Integrable (fun s => (autocorrCont g s) ^ 2) volume := by
    refine ⟨(hcorr_int.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (∫⁻ s : ℝ, ‖(autocorrCont g s) ^ 2‖ₑ) =
        ∫⁻ s : ℝ, ENNReal.ofReal (autocorrCont g s) ^ 2 := by
      refine lintegral_congr fun s => ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (hcorr_nn s) 2]
    rw [hEq]
    exact hcorr_sq_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hcorr_int.aestronglyMeasurable).2 hcorr_sq_int, ?_⟩
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcorr_sq_le
  rw [ENNReal.toReal_ofReal hM_nn] at htoReal
  have hEq2 : (∫ s : ℝ, (autocorrCont g s) ^ 2) =
      (∫⁻ s : ℝ, ENNReal.ofReal (autocorrCont g s) ^ 2).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => sq_nonneg _)
      hcorr_sq_int.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun s => ?_
    exact ENNReal.ofReal_pow (hcorr_nn s) 2
  rw [hEq2]
  exact htoReal

/-- Cota de covarianza en `[-1/2, 1/2]` para `u = g ⋆ g` y cualquier `ψ ∈ L²([-1/2, 1/2])`,
instanciando `P12.BesselEnergia.centered_pairing_sq_le` sobre `Lp ℝ 2`. -/
theorem autocorr_pairing_variance_le {g ψ : ℝ → ℝ} {M : ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_supp : ∀ x : ℝ, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    (hg_mass : (∫ x : ℝ, g x) = 1)
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont g g t ≤ M)
    (hψ_Lp : MemLp ψ 2 (volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2)))) :
    ((∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), autocorrCont g t * ψ t) -
      (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), ψ t)) ^ 2 ≤
      (M - 1) * ((∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), (ψ t) ^ 2) -
        (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), ψ t) ^ 2) := by
  set S : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
  set μ : Measure ℝ := volume.restrict S
  have hvolS : volume S = 1 := by
    simp [S, Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure μ := ⟨by simp [μ, hvolS]⟩
  obtain ⟨hu_Lp_all, hu_sq_le⟩ := integral_sq_autocorr_le hg_int hg_nn hg_mass hM
  have hu_Lp : MemLp (autocorrCont g) 2 μ := hu_Lp_all.restrict S
  have he_Lp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let U : Lp ℝ 2 μ := hu_Lp.toLp (autocorrCont g)
  let V : Lp ℝ 2 μ := hψ_Lp.toLp ψ
  let E : Lp ℝ 2 μ := he_Lp.toLp (fun _ => (1 : ℝ))
  have hinner_eq : ∀ {a b : ℝ → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ t in S, a t * b t := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with t hta htb
    rw [hta, htb, RCLike.inner_apply, conj_trivial, mul_comm]
  have hEE : ⟪E, E⟫_ℝ = 1 := by
    rw [hinner_eq he_Lp he_Lp]
    simp [S]
    norm_num
  have hUE : ⟪U, E⟫_ℝ = 1 := by
    rw [hinner_eq hu_Lp he_Lp]
    have : (∫ t in S, autocorrCont g t * 1) = ∫ t : ℝ, autocorrCont g t := by
      simp only [mul_one]
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext t
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, autocorrCont_support_half hg_supp t ht]
    rw [this, integral_autocorrCont hg_int, hg_mass, one_pow]
  have hUU : ⟪U, U⟫_ℝ ≤ M := by
    rw [hinner_eq hu_Lp hu_Lp]
    have hsq_eq : (∫ t in S, autocorrCont g t * autocorrCont g t) =
        ∫ t : ℝ, (autocorrCont g t) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext t
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht, sq]
      · rw [indicator_of_notMem ht, autocorrCont_support_half hg_supp t ht, zero_pow two_ne_zero]
    rw [hsq_eq]
    exact hu_sq_le
  have hbes := P12.BesselEnergia.centered_pairing_sq_le U V E M hEE hUE hUU
  have hUV : ⟪U, V⟫_ℝ = ∫ t in S, autocorrCont g t * ψ t := hinner_eq hu_Lp hψ_Lp
  have hEV : ⟪E, V⟫_ℝ = ∫ t in S, ψ t := by
    rw [hinner_eq he_Lp hψ_Lp]
    simp only [one_mul]
  have hVV : ⟪V, V⟫_ℝ = ∫ t in S, (ψ t) ^ 2 := by
    rw [hinner_eq hψ_Lp hψ_Lp]
    simp only [sq]
  rw [hUV, hEV, hVV] at hbes
  exact hbes

/-- Reescalamiento desde la clase centrada `[-1/4, 1/4]` a `P11.IsAdmissible` en `[0, 1]`:
si `L ≤ M'` para toda `g ∈ L¹ ∩ L²` no negativa en `[-1/4, 1/4]` de masa 1 con `g * g ≤ᵐ M'`,
entonces `L / 2 ≤ M` para toda densidad admisible `f` en `[0, 1]` con `f * f ≤ᵐ M`. -/
theorem lower_bound_admissible_of_centered {L M : ℝ} {f : ℝ → ℝ}
    (hf : P11.IsAdmissible f) (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M)
    (hCent : ∀ (g : ℝ → ℝ) (M' : ℝ),
      Integrable g volume → MemLp g 2 volume →
      (∀ x, 0 ≤ g x) → (∀ x, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0) →
      (∫ x, g x) = 1 → (∀ᵐ t ∂volume, P09.Continuo.convCont g g t ≤ M') →
      L ≤ M') :
    L / 2 ≤ M := by
  refine P12.Truncacion.lower_bound_of_memLp_two hf hM ?_
  intro u hu_int hu_Lp hu_nn hu_supp hu_M
  set m : ℝ := ∫ x : ℝ, u x
  by_cases hm : m = 0
  · have hM_nn : 0 ≤ M := by
      have hconv_nn : ∀ t, 0 ≤ P09.Continuo.convCont f f t :=
        P11.convCont_nonneg hf.2.1 hf.2.1
      have hconv_mass : (∫ t : ℝ, P09.Continuo.convCont f f t) = 1 := by
        rw [P11.integral_convCont hf.1 hf.1, hf.2.2.2, mul_one]
      by_contra hlt
      push Not at hlt
      have hz : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t = 0 := by
        filter_upwards [hM] with t ht
        linarith [hconv_nn t]
      have : (∫ t : ℝ, P09.Continuo.convCont f f t) = 0 := by
        rw [integral_congr_ae hz, integral_zero]
      linarith
    rw [hm, zero_pow two_ne_zero, mul_zero]
    exact hM_nn
  have hm_pos : 0 < m := lt_of_le_of_ne (integral_nonneg hu_nn) (Ne.symm hm)
  let g : ℝ → ℝ := fun x => (2 / m) * u (2 * x + 1 / 2)
  have hg_nn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (div_nonneg (by norm_num) hm_pos.le) (hu_nn _)
  have hg_supp : ∀ x, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0 := by
    intro x hx
    dsimp only [g]
    have hmem : 2 * x + 1 / 2 ∉ Icc (0 : ℝ) 1 := by
      intro h
      apply hx
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hu_supp _ hmem, mul_zero]
  have hcomp_int : Integrable (fun x : ℝ => u (2 * x + 1 / 2)) volume := by
    have h1 : Integrable (fun x : ℝ => u (x + 1 / 2)) volume := hu_int.comp_add_right (1 / 2)
    simpa [mul_comm] using h1.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
  have hg_int : Integrable g volume := hcomp_int.const_mul (2 / m)
  have hg_Lp : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq hg_int.aestronglyMeasurable).2 ?_
    have hu_sq : Integrable (fun x : ℝ => (u x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hu_int.aestronglyMeasurable).1 hu_Lp
    have h1 : Integrable (fun x : ℝ => (u (x + 1 / 2)) ^ 2) volume :=
      hu_sq.comp_add_right (1 / 2)
    have h2 : Integrable (fun x : ℝ => (u (2 * x + 1 / 2)) ^ 2) volume := by
      simpa [mul_comm] using h1.comp_mul_left' (show (2 : ℝ) ≠ 0 by norm_num)
    have hrew : (fun x : ℝ => (g x) ^ 2) = fun x : ℝ => (2 / m) ^ 2 * (u (2 * x + 1 / 2)) ^ 2 := by
      funext x
      dsimp only [g]
      ring
    rw [hrew]
    exact h2.const_mul ((2 / m) ^ 2)
  have hg_mass : (∫ x : ℝ, g x) = 1 := by
    dsimp only [g]
    rw [integral_const_mul]
    have h1 := Measure.integral_comp_mul_left (fun y : ℝ => u (y + 1 / 2)) (2 : ℝ)
    have h2 : (∫ y : ℝ, u (y + 1 / 2)) = m := integral_add_right_eq_self u (1 / 2)
    rw [h1, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), h2]
    field_simp [ne_of_gt hm_pos]
  have hg_conv : ∀ t : ℝ,
      P09.Continuo.convCont g g t = (2 / m ^ 2) * P09.Continuo.convCont u u (2 * t + 1) := by
    intro t
    unfold P09.Continuo.convCont
    dsimp only [g]
    have hrew : (fun x : ℝ => (2 / m * u (2 * x + 1 / 2)) * (2 / m * u (2 * (t - x) + 1 / 2))) =
        fun x : ℝ => (4 / m ^ 2) * (u (2 * x + 1 / 2) * u ((2 * t + 1) - (2 * x + 1 / 2))) := by
      funext x
      have harg : 2 * (t - x) + 1 / 2 = (2 * t + 1) - (2 * x + 1 / 2) := by ring
      rw [harg]
      ring
    rw [hrew, integral_const_mul]
    have h1 := Measure.integral_comp_mul_left
      (fun y : ℝ => u (y + 1 / 2) * u ((2 * t + 1) - (y + 1 / 2))) (2 : ℝ)
    rw [h1, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
      integral_add_right_eq_self (fun y : ℝ => u y * u ((2 * t + 1) - y)) (1 / 2)]
    field_simp [ne_of_gt hm_pos]
    ring
  have hg_M : ∀ᵐ t ∂volume, P09.Continuo.convCont g g t ≤ (2 / m ^ 2) * M := by
    have hqmp : QuasiMeasurePreserving (fun t : ℝ => 2 * t + 1) volume volume := by
      have h1 := (measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (show (2 : ℝ) ≠ 0 by norm_num))
      simpa [Function.comp_def, smul_eq_mul] using h1
    filter_upwards [hqmp.ae hu_M] with t ht
    rw [hg_conv t]
    exact mul_le_mul_of_nonneg_left ht (div_nonneg (by norm_num) (sq_nonneg m))
  have hL : L ≤ (2 / m ^ 2) * M := hCent g ((2 / m ^ 2) * M) hg_int hg_Lp hg_nn hg_supp hg_mass hg_M
  have hmul := mul_le_mul_of_nonneg_right hL (div_nonneg (sq_nonneg m) (by norm_num : (0 : ℝ) ≤ 2))
  have hcancel : (2 / m ^ 2) * M * (m ^ 2 / 2) = M := by
    field_simp [ne_of_gt hm_pos]
  rw [hcancel] at hmul
  calc
    L / 2 * m ^ 2 = L * (m ^ 2 / 2) := by ring
    _ ≤ M := hmul

end P12.ParsevalAutoconv

end
