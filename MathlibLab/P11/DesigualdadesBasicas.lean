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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P04.ConvolucionDiscreta
public import MathlibLab.P05.ProbabilidadDiscreta
public import MathlibLab.P09.Autoconvolucion
public import MathlibLab.P09.EscalamientoContinuo
public import MathlibLab.P10.PuenteEscalonado

/-!
# P11 — Desigualdades fundamentales y cotas base de autoconvolución (F01–F05)

Formaliza el núcleo obligatorio F01–F05 de P11 y cierra la masa integral continua de P09-F06:
- **P09-F06 (masa integral) / puente Bochner:** `convCont_eq_convolution`, `integrable_convCont`,
  `integral_convCont` (`∫ (f * g) = (∫ f) * (∫ g)` vía `MeasureTheory.integral_convolution`).
- **P11-F01:** `discrete_lower_bound` y `discrete_scaled_lower_bound`
  (`∃ k < 2N - 1, 1/(2N-1) ≤ (a * a)_k` y versión reescalada `N/(2N-1)`).
- **P11-F02:** `bound_ge_half_of_mass_one_support_two` y
  `eLpNorm_ge_half_of_mass_one_support_two` (`‖g‖_∞ ≥ 1/2` si `g ≥ 0`, soporte `[0, 2]`, masa `1`).
- **P11-F03:** `autoconv_lower_bound_half` y `autoconv_eLpNorm_ge_half`
  (`‖f * f‖_∞ ≥ 1/2` para toda densidad admisible `f ∈ 𝒜`).
- **P11-F04:** `uniformDensity`, `uniformDensity_admissible`, `uniform_autoconv_eq_tent`
  y `uniform_autoconv_peak_one` (`‖1_{[0,1)} * 1_{[0,1)}‖_∞ = 1`).
- **P11-F05:** `young_l1_linf_discrete` (reutiliza `P04.abs_conv_le`) y `young_l1_linf_cont`.
- **Control negativo:** `unnormalized_invalidates_F02` (sin `∫ f = 1`, `‖f * f‖_∞ = 1/4 < 1/2`).
-/

@[expose] public section

namespace P11

open MeasureTheory

/-- Clase admisible `𝒜` sobre `[0, 1]`: integrable en `ℝ`, no negativa en todo `ℝ`,
nula fuera de `[0, 1]` y con masa integral total igual a `1`. -/
def IsAdmissible (f : ℝ → ℝ) : Prop :=
  Integrable f volume ∧
  (∀ x : ℝ, 0 ≤ f x) ∧
  (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0) ∧
  (∫ x : ℝ, f x) = 1

/-- **P11-F01 (cota inferior discreta):** Para toda distribución `a : Fin N → ℚ` (`N ≥ 1`),
existe algún índice `k < 2N - 1` con `(a * a)_k ≥ 1 / (2N - 1)`. -/
theorem discrete_lower_bound {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℚ) (ha : P05.IsPMF a) :
    ∃ k < 2 * N - 1, (1 : ℚ) / ((2 * N - 1 : ℕ) : ℚ) ≤ P09.autoconv (P05.extZero a) k := by
  by_contra h
  push Not at h
  have hm_pos : (0 : ℚ) < ((2 * N - 1 : ℕ) : ℚ) := by
    have : 0 < 2 * N - 1 := by omega
    exact_mod_cast this
  have hne : (Finset.range (2 * N - 1)).Nonempty := by
    refine ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hlt :
      ∑ k ∈ Finset.range (2 * N - 1), P09.autoconv (P05.extZero a) k <
        ∑ _k ∈ Finset.range (2 * N - 1), (1 : ℚ) / ((2 * N - 1 : ℕ) : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun k hk => h k (Finset.mem_range.mp hk))
  rw [P09.autoconv_pmf_sum_one hN a ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have h1 : ((2 * N - 1 : ℕ) : ℚ) * ((1 : ℚ) / ((2 * N - 1 : ℕ) : ℚ)) = 1 := by
    field_simp [ne_of_gt hm_pos]
  rw [h1] at hlt
  exact lt_irrefl (1 : ℚ) hlt

/-- **P11-F01 (forma reescalada):** Para toda PMF `a : Fin N → ℚ` (`N ≥ 1`),
el pico reescalado `N * (a * a)_k` alcanza al menos `N / (2N - 1)` en algún índice `k < 2N - 1`. -/
theorem discrete_scaled_lower_bound {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℚ) (ha : P05.IsPMF a) :
    ∃ k < 2 * N - 1,
      (N : ℚ) / ((2 * N - 1 : ℕ) : ℚ) ≤ (N : ℚ) * P09.autoconv (P05.extZero a) k := by
  rcases discrete_lower_bound hN a ha with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have hN0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hmul := mul_le_mul_of_nonneg_left hle hN0
  rw [mul_one_div] at hmul
  exact hmul

/-- Identificación definicional de `P09.Continuo.convCont` con la convolución general de Mathlib
respecto del producto bilineal `ContinuousLinearMap.mul ℝ ℝ`. -/
theorem convCont_eq_convolution (f g : ℝ → ℝ) :
    P09.Continuo.convCont f g =
      convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext t
  rfl

/-- La convolución continua de dos funciones integrables en `ℝ` es integrable en `ℝ`. -/
theorem integrable_convCont {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (P09.Continuo.convCont f g) volume := by
  rw [convCont_eq_convolution]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg

/-- **Cierre de P09-F06 (masa integral) y base de P11-F03:**
Para `f, g ∈ L¹(ℝ)`, `∫ (f * g)(t) dt = (∫ f) * (∫ g)`. -/
theorem integral_convCont {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ t : ℝ, P09.Continuo.convCont f g t) = (∫ x : ℝ, f x) * (∫ y : ℝ, g y) := by
  rw [convCont_eq_convolution]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Positividad puntual de la convolución continua para funciones no negativas. -/
theorem convCont_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (t : ℝ) :
    0 ≤ P09.Continuo.convCont f g t :=
  integral_nonneg (fun x => mul_nonneg (hf x) (hg (t - x)))

/-- **P11-F02 (cota esencial sobre soporte `[0, 2]`):** Si `g ∈ L¹(ℝ)` es no negativa,
se anula fuera de `[0, 2]`, tiene masa integral `1` y satisface `g ≤ M` c.t.p.,
entonces `1 / 2 ≤ M`. -/
theorem bound_ge_half_of_mass_one_support_two {g : ℝ → ℝ} {M : ℝ}
    (hg_int : Integrable g volume)
    (hg_supp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 2 → g t = 0)
    (hg_mass : (∫ t : ℝ, g t) = 1)
    (hM : ∀ᵐ t ∂volume, g t ≤ M) :
    (1 : ℝ) / 2 ≤ M := by
  have h1 : (∫ t in Set.Icc (0 : ℝ) 2, g t) = 1 := by
    rw [← hg_mass, ← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hg_supp t ht]
  have hfin : volume (Set.Icc (0 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  have hconst_int : IntegrableOn (fun _ : ℝ => M) (Set.Icc (0 : ℝ) 2) volume :=
    integrableOn_const (hs := hfin)
  have hle : (∫ t in Set.Icc (0 : ℝ) 2, g t) ≤ ∫ _t in Set.Icc (0 : ℝ) 2, M :=
    setIntegral_mono_ae_restrict hg_int.integrableOn hconst_int
      (ae_restrict_of_ae hM)
  rw [h1, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc] at hle
  have hvol : (ENNReal.ofReal ((2 : ℝ) - 0)).toReal = 2 := by
    rw [sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  rw [hvol] at hle
  linarith

/-- **P11-F02 (forma en `L^∞` / `ℝ≥0∞`):** Bajo las hipótesis de F02,
`eLpNorm g ⊤ volume ≥ 1/2` (cubriendo también el caso no acotado `⊤`). -/
theorem eLpNorm_ge_half_of_mass_one_support_two {g : ℝ → ℝ}
    (hg_int : Integrable g volume)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t)
    (hg_supp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 2 → g t = 0)
    (hg_mass : (∫ t : ℝ, g t) = 1) :
    ENNReal.ofReal ((1 : ℝ) / 2) ≤ eLpNorm g ⊤ volume := by
  by_cases htop : eLpNorm g ⊤ volume = ⊤
  · rw [htop]
    exact le_top
  · have hae : ∀ᵐ t ∂volume, ‖g t‖ₑ ≤ eLpNormEssSup g volume :=
      ae_le_eLpNormEssSup (f := g) (μ := volume)
    have hbound : ∀ᵐ t ∂volume, g t ≤ (eLpNorm g ⊤ volume).toReal := by
      filter_upwards [hae] with t ht
      have h1 : ENNReal.ofReal (g t) ≤ eLpNorm g ⊤ volume := by
        rw [eLpNorm_exponent_top]
        · calc
            ENNReal.ofReal (g t) = ‖g t‖ₑ := by
              rw [Real.eNorm_eq_ofReal (hg_nonneg t)]
            _ ≤ eLpNormEssSup g volume := ht
        · exact hg_int.aestronglyMeasurable
      have h2 := ENNReal.toReal_mono htop h1
      rwa [ENNReal.toReal_ofReal (hg_nonneg t)] at h2
    have hhalf : (1 : ℝ) / 2 ≤ (eLpNorm g ⊤ volume).toReal :=
      bound_ge_half_of_mass_one_support_two hg_int hg_supp hg_mass hbound
    calc
      ENNReal.ofReal ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal ((eLpNorm g ⊤ volume).toReal) := ENNReal.ofReal_le_ofReal hhalf
      _ = eLpNorm g ⊤ volume := ENNReal.ofReal_toReal htop

/-- **P11-F03 (cota inferior continua universal `1/2`):** Para toda densidad admisible `f ∈ 𝒜`
y toda cota superior esencial `M` de `f * f`, se cumple `1 / 2 ≤ M`. -/
theorem autoconv_lower_bound_half {f : ℝ → ℝ} (hf : IsAdmissible f) {M : ℝ}
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) :
    (1 : ℝ) / 2 ≤ M := by
  have hint : Integrable (P09.Continuo.convCont f f) volume :=
    integrable_convCont hf.1 hf.1
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 2 → P09.Continuo.convCont f f t = 0 := by
    intro t ht
    have ht' : t ∉ Set.Icc ((0 : ℝ) + 0) (1 + 1) := by
      have : ((0 : ℝ) + 0 = 0) ∧ ((1 : ℝ) + 1 = 2) := by norm_num
      rwa [this.1, this.2]
    exact P09.Continuo.convCont_support_subset f f hf.2.2.1 hf.2.2.1 t ht'
  have hmass : (∫ t : ℝ, P09.Continuo.convCont f f t) = 1 := by
    rw [integral_convCont hf.1 hf.1, hf.2.2.2, mul_one]
  exact bound_ge_half_of_mass_one_support_two hint hsupp hmass hM

/-- **P11-F03 (forma en `L^∞`):** Para toda densidad admisible `f ∈ 𝒜`,
`eLpNorm (f * f) ⊤ volume ≥ 1/2`. -/
theorem autoconv_eLpNorm_ge_half {f : ℝ → ℝ} (hf : IsAdmissible f) :
    ENNReal.ofReal ((1 : ℝ) / 2) ≤ eLpNorm (P09.Continuo.convCont f f) ⊤ volume := by
  have hint : Integrable (P09.Continuo.convCont f f) volume :=
    integrable_convCont hf.1 hf.1
  have hnn : ∀ t : ℝ, 0 ≤ P09.Continuo.convCont f f t :=
    convCont_nonneg hf.2.1 hf.2.1
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 2 → P09.Continuo.convCont f f t = 0 := by
    intro t ht
    have ht' : t ∉ Set.Icc ((0 : ℝ) + 0) (1 + 1) := by
      have : ((0 : ℝ) + 0 = 0) ∧ ((1 : ℝ) + 1 = 2) := by norm_num
      rwa [this.1, this.2]
    exact P09.Continuo.convCont_support_subset f f hf.2.2.1 hf.2.2.1 t ht'
  have hmass : (∫ t : ℝ, P09.Continuo.convCont f f t) = 1 := by
    rw [integral_convCont hf.1 hf.1, hf.2.2.2, mul_one]
  exact eLpNorm_ge_half_of_mass_one_support_two hint hnn hsupp hmass

/-- Densidad uniforme `u = 1_{[0, 1)}` sobre `[0, 1]`. -/
noncomputable def uniformDensity : ℝ → ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ))

/-- **P11-F04 (admisibilidad de la densidad uniforme):** `u = 1_{[0, 1)} ∈ 𝒜`. -/
theorem uniformDensity_admissible : IsAdmissible uniformDensity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold uniformDensity
    rw [integrable_indicator_iff measurableSet_Ico]
    have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top.ne
    exact integrableOn_const (hs := hfin)
  · intro x
    unfold uniformDensity
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]
  · intro x hx
    unfold uniformDensity
    have hnot : x ∉ Set.Ico (0 : ℝ) 1 := fun h => hx ⟨h.1, le_of_lt h.2⟩
    exact Set.indicator_of_notMem hnot _
  · unfold uniformDensity
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]

/-- **P11-F04 (forma cerrada):** La autoconvolución de `1_{[0, 1)}` es la tienda triangular
`max 0 (1 - |t - 1|)` (reutiliza `P10.convCont_indicator_Ico`). -/
theorem uniform_autoconv_eq_tent (t : ℝ) :
    P09.Continuo.convCont uniformDensity uniformDensity t = max 0 (1 - |t - 1|) := by
  unfold uniformDensity
  have h := P10.convCont_indicator_Ico (0 : ℝ) 0 1 t
  simpa using h

/-- **P11-F04 (pico exacto y cota superior constructiva `1`):**
`(u * u)(1) = 1` y `(u * u)(t) ≤ 1` para todo `t : ℝ`. -/
theorem uniform_autoconv_peak_one :
    P09.Continuo.convCont uniformDensity uniformDensity 1 = 1 ∧
    ∀ t : ℝ, P09.Continuo.convCont uniformDensity uniformDensity t ≤ 1 := by
  constructor
  · rw [uniform_autoconv_eq_tent]
    norm_num
  · intro t
    rw [uniform_autoconv_eq_tent]
    have habs : 0 ≤ |t - 1| := abs_nonneg _
    exact max_le (by norm_num) (by linarith)

/-- **P11-F05 (Young discreto `L¹ × L^∞ → L^∞`):** Reutilización directa de `P04.abs_conv_le`. -/
theorem young_l1_linf_discrete (h u : ℕ → ℚ) (M : ℚ) (k : ℕ)
    (hu : ∀ j, j ≤ k → |u j| ≤ M) :
    |P04.conv h u k| ≤ M * ∑ j ∈ Finset.range (k + 1), |h j| :=
  P04.abs_conv_le h u M k hu

/-- **P11-F05 (Young continuo `L¹ × L^∞ → L^∞`):** Si `h ∈ L¹(ℝ)` y `|x(y)| ≤ M`
para todo `y : ℝ`, entonces `|(h * x)(t)| ≤ (∫ |h|) * M` para todo `t : ℝ`. -/
theorem young_l1_linf_cont {h x : ℝ → ℝ} {M : ℝ}
    (hh : Integrable h volume) (hx : ∀ y : ℝ, |x y| ≤ M) (t : ℝ) :
    |P09.Continuo.convCont h x t| ≤ (∫ u : ℝ, |h u|) * M := by
  unfold P09.Continuo.convCont
  have hdom : Integrable (fun u : ℝ => |h u| * M) volume := hh.norm.mul_const M
  have hle_pt : ∀ u : ℝ, ‖h u * x (t - u)‖ ≤ |h u| * M := by
    intro u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx (t - u)) (abs_nonneg _)
  have hnorm : ‖∫ u : ℝ, h u * x (t - u)‖ ≤ ∫ u : ℝ, |h u| * M :=
    norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hle_pt)
  rw [Real.norm_eq_abs, integral_mul_const] at hnorm
  exact hnorm

/-- **Control negativo formalizado:** Sin normalización unitaria (`f = (1/2) * uniformDensity`,
con `∫ f = 1/2`), la cota `1/2` de F02–F03 falla porque `(f * f)(t) ≤ 1/4 < 1/2` para todo `t`. -/
theorem unnormalized_invalidates_F02 :
    let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * uniformDensity x
    (∫ x : ℝ, f x) = 1 / 2 ∧
    (∀ t : ℝ, P09.Continuo.convCont f f t ≤ 1 / 4) ∧
    (1 / 4 : ℝ) < 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · rw [integral_const_mul, uniformDensity_admissible.2.2.2, mul_one]
  · intro t
    have heq :
        P09.Continuo.convCont (fun x => (1 / 2 : ℝ) * uniformDensity x)
          (fun x => (1 / 2 : ℝ) * uniformDensity x) t =
        (1 / 4 : ℝ) * P09.Continuo.convCont uniformDensity uniformDensity t := by
      unfold P09.Continuo.convCont
      have hrew :
          (fun x : ℝ => ((1 / 2 : ℝ) * uniformDensity x) *
            ((1 / 2 : ℝ) * uniformDensity (t - x))) =
          fun x : ℝ => (1 / 4 : ℝ) * (uniformDensity x * uniformDensity (t - x)) := by
        funext x
        ring
      rw [hrew, integral_const_mul]
    rw [heq]
    have hle := uniform_autoconv_peak_one.2 t
    linarith

end P11

end
