/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibLab.P09.EscalamientoContinuo
public import MathlibLab.P09.InterfazP10
public import MathlibLab.P10.OptimosYCertificados
public import MathlibLab.P11.DesigualdadesBasicas

/-!
# P11 — Cota inferior continua no trivial `C ≥ 13/25 = 0.52` y corchete P10–P11

Formaliza la estrategia 3-bin (tipo Cloninger–Steinerberger, 2014) sobre el soporte `[0, 1]`
sin suponer continuidad ni acotación puntual de `f`, y la combina con `P10.Certificados`:
- `three_bin_algebraic_13_25`: reducción cuadrática pura en 4 ramas exactas (`nlinarith`)
  sobre el símplex `(p₀, p₁, p₂)`, sin raíces cuadradas ni aproximación numérica.
- `autoconv_lower_bound_13_25`: para **toda** densidad admisible `f ∈ 𝒜` y toda cota
  esencial `M` de `f * f`, se cumple `13 / 25 ≤ M` (`0.52 > 1/2`).
- `autoconv_eLpNorm_ge_13_25`: versión en `L^∞` (`ℝ≥0∞`), cubriendo el caso `⊤`.
- `stepFn_admissible_of_pmf`: puente de `P09.InterfazP10.stepFn` hacia `P11.IsAdmissible`.
- `certified_bracket_P10_P11`: corchete bilateral certificado en Lean sobre la misma clase `𝒜`:
  `13 / 25 = 0.52 ≤ C ≤ 24301 / 31250 = 0.777632`.
-/

@[expose] public section

namespace P11.CotaNoTrivial

open MeasureTheory

private lemma three_bin_wlog_13_25 {p0 p1 p2 M : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 + p2 = 1) (hle : p0 ≤ p2)
    (h1 : 2 * p0 * p2 + p1 ^ 2 ≤ 2 / 3 * M)
    (h2 : 1 - p0 ^ 2 - p2 ^ 2 ≤ 4 / 3 * M)
    (h4 : 1 - p0 ^ 2 - 2 * p0 * p1 ≤ 4 / 3 * M) :
    (13 : ℝ) / 25 ≤ M := by
  by_contra hM
  push Not at hM
  set d : ℝ := p2 - p0
  have hd : 0 ≤ d := sub_nonneg.mpr hle
  have hp2_eq : p2 = p0 + d := by ring
  have hp1_eq : p1 = 1 - 2 * p0 - d := by linarith
  have he1 : 2 * p0 * (p0 + d) + (1 - 2 * p0 - d) ^ 2 < 26 / 75 := by
    rw [hp2_eq, hp1_eq] at h1
    linarith
  have he2 : 23 / 75 < p0 ^ 2 + (p0 + d) ^ 2 := by
    rw [hp2_eq] at h2
    linarith
  have he4 : 23 / 75 < p0 ^ 2 + 2 * p0 * (1 - 2 * p0 - d) := by
    rw [hp1_eq] at h4
    linarith
  have h1_nonneg : 0 ≤ 1 - 2 * p0 - d := by linarith
  -- Rama A: p0 ≥ 382 / 1000 → contradicción directa con he1
  by_cases hA : (382 : ℝ) / 1000 ≤ p0
  · nlinarith [sq_nonneg (p0 - 382 / 1000), sq_nonneg d,
               mul_nonneg (by linarith : 0 ≤ 6 * p0 - 2) hd]
  · push Not at hA
    -- Rama B: p0 ≤ 370 / 1000 → he4 fuerza d < 41/1000, que contradice he2
    by_cases hB : p0 ≤ (370 : ℝ) / 1000
    · have hp0_pos : 0 < p0 := by
        by_contra h0
        push Not at h0
        have hp0_zero : p0 = 0 := le_antisymm h0 hp0
        rw [hp0_zero] at he4
        norm_num at he4
      have hd_small : d < (41 : ℝ) / 1000 := by
        by_contra hd_big
        push Not at hd_big
        have hmul : 2 * p0 * (41 / 1000) ≤ 2 * p0 * d := by nlinarith
        -- 3 p0^2 - (1918/1000) p0 + 23/75 > 0 para todo p0 real
        nlinarith [sq_nonneg (p0 - 959 / 3000)]
      nlinarith [sq_nonneg (370 / 1000 - p0), sq_nonneg (41 / 1000 - d)]
    · push Not at hB
      -- Rama C1: 370 / 1000 < p0 ≤ 377 / 1000
      by_cases hC1 : p0 ≤ (377 : ℝ) / 1000
      · by_cases hd1 : d ≤ (25 : ℝ) / 1000
        · nlinarith [sq_nonneg (377 / 1000 - p0), sq_nonneg (25 / 1000 - d)]
        · push Not at hd1
          nlinarith [sq_nonneg (p0 - 370 / 1000), sq_nonneg (d - 25 / 1000),
                     mul_nonneg (by linarith : 0 ≤ p0 - 370 / 1000)
                                (by linarith : 0 ≤ d - 25 / 1000)]
      · push Not at hC1
        -- Rama C2: 377 / 1000 < p0 < 382 / 1000
        by_cases hd2 : d ≤ (15 : ℝ) / 1000
        · nlinarith [sq_nonneg (382 / 1000 - p0), sq_nonneg (15 / 1000 - d)]
        · push Not at hd2
          nlinarith [sq_nonneg (p0 - 377 / 1000), sq_nonneg (d - 15 / 1000),
                     mul_nonneg (by linarith : 0 ≤ p0 - 377 / 1000)
                                (by linarith : 0 ≤ d - 15 / 1000)]

/-- **Reducción cuadrática 3-bin (`C ≥ 13/25 = 0.52`):** Si `(p₀, p₁, p₂)` pertenece al
símplex de dimensión 3 y satisface las 4 cotas de subintervalos de la autoconvolución,
entonces necesariamente `13 / 25 ≤ M`. -/
theorem three_bin_algebraic_13_25 {p0 p1 p2 M : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    (h1 : 2 * p0 * p2 + p1 ^ 2 ≤ 2 / 3 * M)
    (h2 : 1 - p0 ^ 2 - p2 ^ 2 ≤ 4 / 3 * M)
    (h3 : 1 - p2 ^ 2 - 2 * p1 * p2 ≤ 4 / 3 * M)
    (h4 : 1 - p0 ^ 2 - 2 * p0 * p1 ≤ 4 / 3 * M) :
    (13 : ℝ) / 25 ≤ M := by
  by_cases hle : p0 ≤ p2
  · exact three_bin_wlog_13_25 hp0 hp1 hsum hle h1 h2 h4
  · push Not at hle
    exact three_bin_wlog_13_25 hp2 hp1 (by linarith) (le_of_lt hle)
      (by linarith) (by linarith) (by linarith)

private lemma convCont_add_left_ae {u v w : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) (hw : Integrable w volume) :
    P09.Continuo.convCont (fun x => u x + v x) w =ᵐ[volume]
      fun t => P09.Continuo.convCont u w t + P09.Continuo.convCont v w t := by
  have huw := hu.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hw
  have hvw := hv.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hw
  filter_upwards [huw, hvw] with t htu htv
  unfold P09.Continuo.convCont
  have hrew :
      (fun x : ℝ => (u x + v x) * w (t - x)) =
      fun x : ℝ => u x * w (t - x) + v x * w (t - x) := by
    funext x; ring
  rw [hrew]
  exact integral_add htu htv

private lemma convCont_add_right_ae {u v w : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) (hw : Integrable w volume) :
    P09.Continuo.convCont u (fun y => v y + w y) =ᵐ[volume]
      fun t => P09.Continuo.convCont u v t + P09.Continuo.convCont u w t := by
  have huv := hu.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hv
  have huw := hu.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hw
  filter_upwards [huv, huw] with t htv htw
  unfold P09.Continuo.convCont
  have hrew :
      (fun x : ℝ => u x * (v (t - x) + w (t - x))) =
      fun x : ℝ => u x * v (t - x) + u x * w (t - x) := by
    funext x; ring
  rw [hrew]
  exact integral_add htv htw

private lemma setIntegral_convCont_eq_mul_of_subset {u v : ℝ → ℝ} {a b c d L R : ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hu_supp : ∀ x, x ∉ Set.Icc a b → u x = 0)
    (hv_supp : ∀ y, y ∉ Set.Icc c d → v y = 0)
    (hL : L ≤ a + c) (hR : b + d ≤ R) :
    (∫ t in Set.Icc L R, P09.Continuo.convCont u v t) = (∫ x : ℝ, u x) * (∫ y : ℝ, v y) := by
  rw [← P11.integral_convCont hu hv, ← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases ht : t ∈ Set.Icc L R
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    symm
    apply P09.Continuo.convCont_support_subset u v hu_supp hv_supp t
    intro hmem
    exact ht ⟨le_trans hL hmem.1, le_trans hmem.2 hR⟩

private lemma setIntegral_convCont_nonneg {u v : ℝ → ℝ} {S : Set ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    0 ≤ ∫ t in S, P09.Continuo.convCont u v t :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (fun t => P11.convCont_nonneg hu hv t))

private lemma setIntegral_le_len_mul {g : ℝ → ℝ} {L R M : ℝ}
    (hg : Integrable g volume) (hLR : L ≤ R) (hM : ∀ᵐ t ∂volume, g t ≤ M) :
    (∫ t in Set.Icc L R, g t) ≤ (R - L) * M := by
  have hfin : volume (Set.Icc L R) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => M) (Set.Icc L R) volume :=
    integrableOn_const (hs := hfin)
  have hle := setIntegral_mono_ae_restrict hg.integrableOn hconst (ae_restrict_of_ae hM)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hLR)] at hle
  exact hle

/-- **Teorema central no trivial de P11 (`C ≥ 13/25 = 0.52 > 1/2`):**
Para **toda** densidad admisible `f ∈ 𝒜` (integrable, no negativa, soportada en `[0, 1]`,
`∫ f = 1`) y toda cota esencial `M` de `f * f`, se cumple `13 / 25 ≤ M`. -/
theorem autoconv_lower_bound_13_25 {f : ℝ → ℝ} (hf : P11.IsAdmissible f) {M : ℝ}
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) :
    (13 : ℝ) / 25 ≤ M := by
  let f0 : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) (1 / 3)) f
  let f1 : ℝ → ℝ := Set.indicator (Set.Ico (1 / 3 : ℝ) (2 / 3)) f
  let f2 : ℝ → ℝ := Set.indicator (Set.Icc (2 / 3 : ℝ) 1) f
  have hf0_int : Integrable f0 volume := hf.1.indicator measurableSet_Ico
  have hf1_int : Integrable f1 volume := hf.1.indicator measurableSet_Ico
  have hf2_int : Integrable f2 volume := hf.1.indicator measurableSet_Icc
  have hf0_nn : ∀ x, 0 ≤ f0 x := fun x => Set.indicator_nonneg (fun y _ => hf.2.1 y) x
  have hf1_nn : ∀ x, 0 ≤ f1 x := fun x => Set.indicator_nonneg (fun y _ => hf.2.1 y) x
  have hf2_nn : ∀ x, 0 ≤ f2 x := fun x => Set.indicator_nonneg (fun y _ => hf.2.1 y) x
  have hf0_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) (1 / 3) → f0 x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun (h : x ∈ Set.Ico (0 : ℝ) (1 / 3)) => hx ⟨h.1, le_of_lt h.2⟩) f
  have hf1_supp : ∀ x, x ∉ Set.Icc (1 / 3 : ℝ) (2 / 3) → f1 x = 0 := fun x hx =>
    Set.indicator_of_notMem
      (fun (h : x ∈ Set.Ico (1 / 3 : ℝ) (2 / 3)) => hx ⟨h.1, le_of_lt h.2⟩) f
  have hf2_supp : ∀ x, x ∉ Set.Icc (2 / 3 : ℝ) 1 → f2 x = 0 := fun x hx =>
    Set.indicator_of_notMem hx f
  have hdecomp : f = fun x => (f0 x + f1 x) + f2 x := by
    funext x
    by_cases hx0 : x < 0
    · have hnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
      have h0 : x ∉ Set.Ico (0 : ℝ) (1 / 3) := fun h => by linarith [h.1]
      have h1 : x ∉ Set.Ico (1 / 3 : ℝ) (2 / 3) := fun h => by linarith [h.1]
      have h2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h => by linarith [h.1]
      simp only [f0, f1, f2, hf.2.2.1 x hnot, Set.indicator_of_notMem h0,
                 Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    · push Not at hx0
      by_cases hx1 : x < 1 / 3
      · have h0 : x ∈ Set.Ico (0 : ℝ) (1 / 3) := ⟨hx0, hx1⟩
        have h1 : x ∉ Set.Ico (1 / 3 : ℝ) (2 / 3) := fun h => by linarith [h.1]
        have h2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h => by linarith [h.1]
        simp only [f0, f1, f2, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
                   Set.indicator_of_notMem h2, add_zero]
      · push Not at hx1
        by_cases hx2 : x < 2 / 3
        · have h0 : x ∉ Set.Ico (0 : ℝ) (1 / 3) := fun h => by linarith [h.2]
          have h1 : x ∈ Set.Ico (1 / 3 : ℝ) (2 / 3) := ⟨hx1, hx2⟩
          have h2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h => by linarith [h.1]
          simp only [f0, f1, f2, Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
                     Set.indicator_of_notMem h2, zero_add, add_zero]
        · push Not at hx2
          by_cases hx3 : x ≤ 1
          · have h0 : x ∉ Set.Ico (0 : ℝ) (1 / 3) := fun h => by linarith [h.2]
            have h1 : x ∉ Set.Ico (1 / 3 : ℝ) (2 / 3) := fun h => by linarith [h.2]
            have h2 : x ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hx2, hx3⟩
            simp only [f0, f1, f2, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
                       Set.indicator_of_mem h2, zero_add]
          · push Not at hx3
            have hnot : x ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
            have h0 : x ∉ Set.Ico (0 : ℝ) (1 / 3) := fun h => by linarith [h.2]
            have h1 : x ∉ Set.Ico (1 / 3 : ℝ) (2 / 3) := fun h => by linarith [h.2]
            have h2 : x ∉ Set.Icc (2 / 3 : ℝ) 1 := fun h => by linarith [h.2]
            simp only [f0, f1, f2, hf.2.2.1 x hnot, Set.indicator_of_notMem h0,
                       Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  set p0 : ℝ := ∫ x : ℝ, f0 x
  set p1 : ℝ := ∫ x : ℝ, f1 x
  set p2 : ℝ := ∫ x : ℝ, f2 x
  have hp0 : 0 ≤ p0 := integral_nonneg hf0_nn
  have hp1 : 0 ≤ p1 := integral_nonneg hf1_nn
  have hp2 : 0 ≤ p2 := integral_nonneg hf2_nn
  have hsum : p0 + p1 + p2 = 1 := by
    have h1 := hf.2.2.2
    rw [hdecomp] at h1
    have hadd1 : (∫ x : ℝ, (f0 x + f1 x) + f2 x) =
        (∫ x : ℝ, f0 x + f1 x) + (∫ x : ℝ, f2 x) :=
      integral_add (hf0_int.add hf1_int) hf2_int
    have hadd2 : (∫ x : ℝ, f0 x + f1 x) = (∫ x : ℝ, f0 x) + (∫ x : ℝ, f1 x) :=
      integral_add hf0_int hf1_int
    rw [hadd1, hadd2] at h1
    exact h1
  -- Expansión a.e. de f * f en los 9 términos c_rs = f_r * f_s
  let c00 := P09.Continuo.convCont f0 f0
  let c01 := P09.Continuo.convCont f0 f1
  let c02 := P09.Continuo.convCont f0 f2
  let c10 := P09.Continuo.convCont f1 f0
  let c11 := P09.Continuo.convCont f1 f1
  let c12 := P09.Continuo.convCont f1 f2
  let c20 := P09.Continuo.convCont f2 f0
  let c21 := P09.Continuo.convCont f2 f1
  let c22 := P09.Continuo.convCont f2 f2
  have hc00_i : Integrable c00 volume := P11.integrable_convCont hf0_int hf0_int
  have hc01_i : Integrable c01 volume := P11.integrable_convCont hf0_int hf1_int
  have hc02_i : Integrable c02 volume := P11.integrable_convCont hf0_int hf2_int
  have hc10_i : Integrable c10 volume := P11.integrable_convCont hf1_int hf0_int
  have hc11_i : Integrable c11 volume := P11.integrable_convCont hf1_int hf1_int
  have hc12_i : Integrable c12 volume := P11.integrable_convCont hf1_int hf2_int
  have hc20_i : Integrable c20 volume := P11.integrable_convCont hf2_int hf0_int
  have hc21_i : Integrable c21 volume := P11.integrable_convCont hf2_int hf1_int
  have hc22_i : Integrable c22 volume := P11.integrable_convCont hf2_int hf2_int
  have hff_ae : P09.Continuo.convCont f f =ᵐ[volume]
      fun t => (((((c00 t + c01 t) + c02 t) + ((c10 t + c11 t) + c12 t)) +
                ((c20 t + c21 t) + c22 t))) := by
    have hL1 := convCont_add_left_ae (hf0_int.add hf1_int) hf2_int hf.1
    have hL2 := convCont_add_left_ae hf0_int hf1_int hf.1
    have hR0a := convCont_add_right_ae hf0_int (hf0_int.add hf1_int) hf2_int
    have hR0b := convCont_add_right_ae hf0_int hf0_int hf1_int
    have hR1a := convCont_add_right_ae hf1_int (hf0_int.add hf1_int) hf2_int
    have hR1b := convCont_add_right_ae hf1_int hf0_int hf1_int
    have hR2a := convCont_add_right_ae hf2_int (hf0_int.add hf1_int) hf2_int
    have hR2b := convCont_add_right_ae hf2_int hf0_int hf1_int
    filter_upwards [hL1, hL2, hR0a, hR0b, hR1a, hR1b, hR2a, hR2b]
      with t htL1 htL2 htR0a htR0b htR1a htR1b htR2a htR2b
    have hL : P09.Continuo.convCont f f t =
        P09.Continuo.convCont f0 f t + P09.Continuo.convCont f1 f t +
        P09.Continuo.convCont f2 f t := by
      have hstep1 : P09.Continuo.convCont f f t =
          P09.Continuo.convCont (f0 + f1) f t + P09.Continuo.convCont f2 f t := by
        calc
          P09.Continuo.convCont f f t
            = P09.Continuo.convCont (fun x => (f0 + f1) x + f2 x) f t := by
                congr 1
          _ = P09.Continuo.convCont (f0 + f1) f t + P09.Continuo.convCont f2 f t := htL1
      rw [hstep1]
      have hstep2 : P09.Continuo.convCont (f0 + f1) f t =
          P09.Continuo.convCont f0 f t + P09.Continuo.convCont f1 f t := htL2
      rw [hstep2]
    have h0 : P09.Continuo.convCont f0 f t = (c00 t + c01 t) + c02 t := by
      have hs1 : P09.Continuo.convCont f0 f t =
          P09.Continuo.convCont f0 (f0 + f1) t + c02 t := by
        calc
          P09.Continuo.convCont f0 f t
            = P09.Continuo.convCont f0 (fun y => (f0 + f1) y + f2 y) t := by
                congr 1
          _ = P09.Continuo.convCont f0 (f0 + f1) t + c02 t := htR0a
      rw [hs1]
      have hs2 : P09.Continuo.convCont f0 (f0 + f1) t = c00 t + c01 t := htR0b
      rw [hs2]
    have h1 : P09.Continuo.convCont f1 f t = (c10 t + c11 t) + c12 t := by
      have hs1 : P09.Continuo.convCont f1 f t =
          P09.Continuo.convCont f1 (f0 + f1) t + c12 t := by
        calc
          P09.Continuo.convCont f1 f t
            = P09.Continuo.convCont f1 (fun y => (f0 + f1) y + f2 y) t := by
                congr 1
          _ = P09.Continuo.convCont f1 (f0 + f1) t + c12 t := htR1a
      rw [hs1]
      have hs2 : P09.Continuo.convCont f1 (f0 + f1) t = c10 t + c11 t := htR1b
      rw [hs2]
    have h2 : P09.Continuo.convCont f2 f t = (c20 t + c21 t) + c22 t := by
      have hs1 : P09.Continuo.convCont f2 f t =
          P09.Continuo.convCont f2 (f0 + f1) t + c22 t := by
        calc
          P09.Continuo.convCont f2 f t
            = P09.Continuo.convCont f2 (fun y => (f0 + f1) y + f2 y) t := by
                congr 1
          _ = P09.Continuo.convCont f2 (f0 + f1) t + c22 t := htR2a
      rw [hs1]
      have hs2 : P09.Continuo.convCont f2 (f0 + f1) t = c20 t + c21 t := htR2b
      rw [hs2]
    rw [hL, h0, h1, h2]
  have hset_expand : ∀ S : Set ℝ,
      (∫ t in S, P09.Continuo.convCont f f t) =
        (((∫ t in S, c00 t) + (∫ t in S, c01 t)) + (∫ t in S, c02 t)) +
        (((∫ t in S, c10 t) + (∫ t in S, c11 t)) + (∫ t in S, c12 t)) +
        (((∫ t in S, c20 t) + (∫ t in S, c21 t)) + (∫ t in S, c22 t)) := by
    intro S
    rw [integral_congr_ae (ae_restrict_of_ae hff_ae)]
    have h0a := hc00_i.integrableOn (s := S)
    have h0b := hc01_i.integrableOn (s := S)
    have h0c := hc02_i.integrableOn (s := S)
    have h1a := hc10_i.integrableOn (s := S)
    have h1b := hc11_i.integrableOn (s := S)
    have h1c := hc12_i.integrableOn (s := S)
    have h2a := hc20_i.integrableOn (s := S)
    have h2b := hc21_i.integrableOn (s := S)
    have h2c := hc22_i.integrableOn (s := S)
    have e1 := integral_add (μ := volume.restrict S)
      (((h0a.add h0b).add h0c).add ((h1a.add h1b).add h1c)) ((h2a.add h2b).add h2c)
    have e2 := integral_add (μ := volume.restrict S)
      ((h0a.add h0b).add h0c) ((h1a.add h1b).add h1c)
    have e3 := integral_add (μ := volume.restrict S) (h0a.add h0b) h0c
    have e4 := integral_add (μ := volume.restrict S) h0a h0b
    have e5 := integral_add (μ := volume.restrict S) (h1a.add h1b) h1c
    have e6 := integral_add (μ := volume.restrict S) h1a h1b
    have e7 := integral_add (μ := volume.restrict S) (h2a.add h2b) h2c
    have e8 := integral_add (μ := volume.restrict S) h2a h2b
    simp only [Pi.add_apply] at e1 e2 e3 e4 e5 e6 e7 e8
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
  have hff_int : Integrable (P09.Continuo.convCont f f) volume :=
    P11.integrable_convCont hf.1 hf.1
  -- Cota 1 sobre [2/3, 4/3]: 2 p0 p2 + p1^2 ≤ (2/3) M
  have hb1 : 2 * p0 * p2 + p1 ^ 2 ≤ 2 / 3 * M := by
    have hup := setIntegral_le_len_mul hff_int (L := 2 / 3) (R := 4 / 3) (by norm_num) hM
    rw [hset_expand] at hup
    have e02 := setIntegral_convCont_eq_mul_of_subset hf0_int hf2_int hf0_supp hf2_supp
      (L := 2 / 3) (R := 4 / 3) (by norm_num) (by norm_num)
    have e11 := setIntegral_convCont_eq_mul_of_subset hf1_int hf1_int hf1_supp hf1_supp
      (L := 2 / 3) (R := 4 / 3) (by norm_num) (by norm_num)
    have e20 := setIntegral_convCont_eq_mul_of_subset hf2_int hf0_int hf2_supp hf0_supp
      (L := 2 / 3) (R := 4 / 3) (by norm_num) (by norm_num)
    have n00 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf0_nn hf0_nn
    have n01 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf0_nn hf1_nn
    have n10 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf1_nn hf0_nn
    have n12 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf1_nn hf2_nn
    have n21 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf2_nn hf1_nn
    have n22 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) (4 / 3)) hf2_nn hf2_nn
    change _ = p0 * p2 at e02
    change _ = p1 * p1 at e11
    change _ = p2 * p0 at e20
    nlinarith
  -- Cota 2 sobre [1/3, 5/3]: 1 - p0^2 - p2^2 ≤ (4/3) M
  have hb2 : 1 - p0 ^ 2 - p2 ^ 2 ≤ 4 / 3 * M := by
    have hup := setIntegral_le_len_mul hff_int (L := 1 / 3) (R := 5 / 3) (by norm_num) hM
    rw [hset_expand] at hup
    have e01 := setIntegral_convCont_eq_mul_of_subset hf0_int hf1_int hf0_supp hf1_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e02 := setIntegral_convCont_eq_mul_of_subset hf0_int hf2_int hf0_supp hf2_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e10 := setIntegral_convCont_eq_mul_of_subset hf1_int hf0_int hf1_supp hf0_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e11 := setIntegral_convCont_eq_mul_of_subset hf1_int hf1_int hf1_supp hf1_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e12 := setIntegral_convCont_eq_mul_of_subset hf1_int hf2_int hf1_supp hf2_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e20 := setIntegral_convCont_eq_mul_of_subset hf2_int hf0_int hf2_supp hf0_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have e21 := setIntegral_convCont_eq_mul_of_subset hf2_int hf1_int hf2_supp hf1_supp
      (L := 1 / 3) (R := 5 / 3) (by norm_num) (by norm_num)
    have n00 := setIntegral_convCont_nonneg (S := Set.Icc (1 / 3 : ℝ) (5 / 3)) hf0_nn hf0_nn
    have n22 := setIntegral_convCont_nonneg (S := Set.Icc (1 / 3 : ℝ) (5 / 3)) hf2_nn hf2_nn
    change _ = p0 * p1 at e01
    change _ = p0 * p2 at e02
    change _ = p1 * p0 at e10
    change _ = p1 * p1 at e11
    change _ = p1 * p2 at e12
    change _ = p2 * p0 at e20
    change _ = p2 * p1 at e21
    have hsq : (p0 + p1 + p2) ^ 2 = 1 := by rw [hsum]; norm_num
    nlinarith
  -- Cota 3 sobre [0, 4/3]: 1 - p2^2 - 2 p1 p2 ≤ (4/3) M
  have hb3 : 1 - p2 ^ 2 - 2 * p1 * p2 ≤ 4 / 3 * M := by
    have hup := setIntegral_le_len_mul hff_int (L := 0) (R := 4 / 3) (by norm_num) hM
    rw [hset_expand] at hup
    have e00 := setIntegral_convCont_eq_mul_of_subset hf0_int hf0_int hf0_supp hf0_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have e01 := setIntegral_convCont_eq_mul_of_subset hf0_int hf1_int hf0_supp hf1_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have e02 := setIntegral_convCont_eq_mul_of_subset hf0_int hf2_int hf0_supp hf2_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have e10 := setIntegral_convCont_eq_mul_of_subset hf1_int hf0_int hf1_supp hf0_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have e11 := setIntegral_convCont_eq_mul_of_subset hf1_int hf1_int hf1_supp hf1_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have e20 := setIntegral_convCont_eq_mul_of_subset hf2_int hf0_int hf2_supp hf0_supp
      (L := 0) (R := 4 / 3) (by norm_num) (by norm_num)
    have n12 := setIntegral_convCont_nonneg (S := Set.Icc (0 : ℝ) (4 / 3)) hf1_nn hf2_nn
    have n21 := setIntegral_convCont_nonneg (S := Set.Icc (0 : ℝ) (4 / 3)) hf2_nn hf1_nn
    have n22 := setIntegral_convCont_nonneg (S := Set.Icc (0 : ℝ) (4 / 3)) hf2_nn hf2_nn
    change _ = p0 * p0 at e00
    change _ = p0 * p1 at e01
    change _ = p0 * p2 at e02
    change _ = p1 * p0 at e10
    change _ = p1 * p1 at e11
    change _ = p2 * p0 at e20
    have hsq : (p0 + p1 + p2) ^ 2 = 1 := by rw [hsum]; norm_num
    nlinarith
  -- Cota 4 sobre [2/3, 2]: 1 - p0^2 - 2 p0 p1 ≤ (4/3) M
  have hb4 : 1 - p0 ^ 2 - 2 * p0 * p1 ≤ 4 / 3 * M := by
    have hup := setIntegral_le_len_mul hff_int (L := 2 / 3) (R := 2) (by norm_num) hM
    rw [hset_expand] at hup
    have e02 := setIntegral_convCont_eq_mul_of_subset hf0_int hf2_int hf0_supp hf2_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have e11 := setIntegral_convCont_eq_mul_of_subset hf1_int hf1_int hf1_supp hf1_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have e12 := setIntegral_convCont_eq_mul_of_subset hf1_int hf2_int hf1_supp hf2_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have e20 := setIntegral_convCont_eq_mul_of_subset hf2_int hf0_int hf2_supp hf0_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have e21 := setIntegral_convCont_eq_mul_of_subset hf2_int hf1_int hf2_supp hf1_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have e22 := setIntegral_convCont_eq_mul_of_subset hf2_int hf2_int hf2_supp hf2_supp
      (L := 2 / 3) (R := 2) (by norm_num) (by norm_num)
    have n00 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) 2) hf0_nn hf0_nn
    have n01 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) 2) hf0_nn hf1_nn
    have n10 := setIntegral_convCont_nonneg (S := Set.Icc (2 / 3 : ℝ) 2) hf1_nn hf0_nn
    change _ = p0 * p2 at e02
    change _ = p1 * p1 at e11
    change _ = p1 * p2 at e12
    change _ = p2 * p0 at e20
    change _ = p2 * p1 at e21
    change _ = p2 * p2 at e22
    have hsq : (p0 + p1 + p2) ^ 2 = 1 := by rw [hsum]; norm_num
    nlinarith
  exact three_bin_algebraic_13_25 hp0 hp1 hp2 hsum hb1 hb2 hb3 hb4

/-- **Cota inferior `13/25` en `L^∞` (`ℝ≥0∞`):** Para toda densidad admisible `f ∈ 𝒜`,
`eLpNorm (f * f) ⊤ volume ≥ 13/25` (cubriendo también el caso no acotado `⊤`). -/
theorem autoconv_eLpNorm_ge_13_25 {f : ℝ → ℝ} (hf : P11.IsAdmissible f) :
    ENNReal.ofReal ((13 : ℝ) / 25) ≤ eLpNorm (P09.Continuo.convCont f f) ⊤ volume := by
  by_cases htop : eLpNorm (P09.Continuo.convCont f f) ⊤ volume = ⊤
  · rw [htop]
    exact le_top
  · have hff_int := P11.integrable_convCont hf.1 hf.1
    have hff_nn := P11.convCont_nonneg hf.2.1 hf.2.1
    have hae := ae_le_eLpNormEssSup (f := P09.Continuo.convCont f f) (μ := volume)
    have hbound : ∀ᵐ t ∂volume,
        P09.Continuo.convCont f f t ≤ (eLpNorm (P09.Continuo.convCont f f) ⊤ volume).toReal := by
      filter_upwards [hae] with t ht
      have h1 : ENNReal.ofReal (P09.Continuo.convCont f f t) ≤
          eLpNorm (P09.Continuo.convCont f f) ⊤ volume := by
        rw [eLpNorm_exponent_top]
        · calc
            ENNReal.ofReal (P09.Continuo.convCont f f t) = ‖P09.Continuo.convCont f f t‖ₑ := by
              rw [Real.eNorm_eq_ofReal (hff_nn t)]
            _ ≤ eLpNormEssSup (P09.Continuo.convCont f f) volume := ht
        · exact hff_int.aestronglyMeasurable
      have h2 := ENNReal.toReal_mono htop h1
      rwa [ENNReal.toReal_ofReal (hff_nn t)] at h2
    have h13 := autoconv_lower_bound_13_25 hf hbound
    calc
      ENNReal.ofReal ((13 : ℝ) / 25)
        ≤ ENNReal.ofReal ((eLpNorm (P09.Continuo.convCont f f) ⊤ volume).toReal) :=
          ENNReal.ofReal_le_ofReal h13
      _ = eLpNorm (P09.Continuo.convCont f f) ⊤ volume := ENNReal.ofReal_toReal htop

private lemma integrable_stepFn_cell {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    Integrable
      (fun x : ℝ => ((N : ℝ) * a i) *
        Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
          (fun _ => (1 : ℝ)) x)
      volume := by
  have hind : Integrable
      (Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
        (fun _ => (1 : ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_Ico]
    have hfin : volume (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ))) ≠ ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top.ne
    exact integrableOn_const (hs := hfin)
  exact hind.const_mul _

private lemma integrable_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, Integrable (F i) volume) :
    Integrable (fun x : ℝ => ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hk := hF k (Finset.mem_insert_self k s)
    have hs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hrew : (fun x : ℝ => ∑ i ∈ insert k s, F i x) = fun x => F k x + ∑ i ∈ s, F i x := by
      funext x
      exact Finset.sum_insert hks
    rw [hrew]
    exact hk.add hs

/-- **Puente `P09.InterfazP10.stepFn → P11.IsAdmissible`:** Toda densidad escalonada
asociada a pesos no negativos de suma `1` (`N ≥ 1`) pertenece a la clase admisible `𝒜`. -/
theorem stepFn_admissible_of_pmf {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : Fin N, a i = 1) :
    P11.IsAdmissible (P09.InterfazP10.stepFn a) := by
  have hint : Integrable (P09.InterfazP10.stepFn a) volume := by
    unfold P09.InterfazP10.stepFn
    exact integrable_sum_aux Finset.univ _ (fun i _ => integrable_stepFn_cell a i)
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → P09.InterfazP10.stepFn a x = 0 := by
    intro x hx
    by_cases hlt : x < 0
    · exact P09.InterfazP10.stepFn_eq_zero_of_lt_zero a hlt
    · push Not at hlt
      have hgt : 1 < x := by
        by_contra hle
        push Not at hle
        exact hx ⟨hlt, hle⟩
      exact P09.InterfazP10.stepFn_eq_zero_of_one_le hN a (le_of_lt hgt)
  have hmass : (∫ x : ℝ, P09.InterfazP10.stepFn a x) = 1 := by
    have h1 := P09.InterfazP10.integral_stepFn hN a
    rw [ha_sum] at h1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1
    have heq : (∫ x : ℝ, P09.InterfazP10.stepFn a x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, P09.InterfazP10.stepFn a x := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [h0] with x hx0
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hneg : x < 0
        · exact P09.InterfazP10.stepFn_eq_zero_of_lt_zero a hneg
        · push Not at hneg
          have hpos : 0 < x := lt_of_le_of_ne hneg (Ne.symm hx0)
          have hge1 : 1 ≤ x := by
            by_contra hlt1
            push Not at hlt1
            exact hx ⟨hpos, le_of_lt hlt1⟩
          exact P09.InterfazP10.stepFn_eq_zero_of_one_le hN a hge1
    rw [heq, h1]
  exact ⟨hint, P09.InterfazP10.stepFn_nonneg a ha_nn, hsupp, hmass⟩

/-- **Corchete bilateral certificado en Lean sobre la misma clase admisible `𝒜` (`P10 + P11`):**
1. Para **toda** `f ∈ 𝒜` y toda cota esencial `M` de `f * f`, `13 / 25 ≤ M` (`0.52`).
2. **Existe** una densidad `f ∈ 𝒜` (el candidato `N = 16` de P10) con
   `(f * f)(t) ≤ 24301 / 31250` (`0.777632`) para todo `t : ℝ`. -/
theorem certified_bracket_P10_P11 :
    (∀ f : ℝ → ℝ, P11.IsAdmissible f → ∀ M : ℝ,
      (∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) → (13 : ℝ) / 25 ≤ M) ∧
    (∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤ (24301 : ℝ) / 31250) := by
  refine ⟨fun _ hf _ hM => autoconv_lower_bound_13_25 hf hM, ?_⟩
  let aQ := P09.InterfazP10.ratWeight P10.Certificados.bCand16 1000
  let aR : Fin 16 → ℝ := fun i => (aQ i : ℝ)
  have hpmf : P05.IsPMF aQ :=
    P09.InterfazP10.ratWeight_isPMF P10.Certificados.bCand16 1000 (by decide) (by decide)
  have ha_nn : ∀ i : Fin 16, 0 ≤ aR i := by
    intro i
    change (0 : ℝ) ≤ (aQ i : ℝ)
    exact_mod_cast hpmf.1 i
  have ha_sum : ∑ i : Fin 16, aR i = 1 := by
    change ∑ i : Fin 16, (aQ i : ℝ) = 1
    have hm : ∑ i : Fin 16, aQ i = 1 := hpmf.2
    exact_mod_cast hm
  refine ⟨P09.InterfazP10.stepFn aR,
    stepFn_admissible_of_pmf (by decide) aR ha_nn ha_sum,
    P10.Certificados.cert_continuo_N16.2.2⟩

end P11.CotaNoTrivial

end
