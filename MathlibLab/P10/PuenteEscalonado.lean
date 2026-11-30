/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P09.Autoconvolucion
public import MathlibLab.P09.EscalamientoContinuo
public import MathlibLab.P09.InterfazP10

/-!
# P10 — Puente exacto discreto–continuo para funciones escalonadas (F01–F04)

Formaliza la relación exacta entre una función escalonada $f_N$ sobre $[0, 1)$
(`P09.InterfazP10.stepFn`) y su autoconvolución continua (`P09.Continuo.convCont`):
- **F01:** `autoconv_fin_nonneg`, `autoconv_fin_sum_one` (reutiliza P09).
- **F02:** `convCont_indicator_Ico`: la convolución de dos indicadores de celdas de
  ancho `h` es el triángulo desplazado `max 0 (h - |t - (u + v + h)|)`.
- **F03:** `convCont_stepFn_eq_sum_hat`, `convCont_stepFn_at_node`
  ($(f_N * f_N)((m + 1)/N) = N c_m$), `sum_hat_le_one`, `convCont_stepFn_le_of_bound`.
- **F04:** `continuous_peak_cert_sound`: soundness continua del certificador entero
  combinando `P09.InterfazP10.peak_bound_of_int_cert` con el puente F02–F03.
-/

@[expose] public section

namespace P10

/-- Función sombrero unitaria centrada en `(k + 1) / N` con semiancho `1 / N`. -/
noncomputable def hat (N k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |(N : ℝ) * t - ((k : ℝ) + 1)|)

/-- Autoconvolución discreta real de un vector de pesos `a : Fin N → ℝ`. -/
noncomputable def realAutoconv {N : ℕ} (a : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = k then a i * a j else 0

/-- **P10-F01a:** No negatividad de la autoconvolución racional (reutiliza P09). -/
theorem autoconv_fin_nonneg {N : ℕ} (a : Fin N → ℚ) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    0 ≤ P09.autoconv (P05.extZero a) k :=
  P09.autoconv_nonneg (P05.extZero a) (P05.extZero_nonneg a ha) k

/-- **P10-F01b:** Conservación de suma unitaria en soporte `2N - 1` (reutiliza P09). -/
theorem autoconv_fin_sum_one {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℚ) (ha : P05.IsPMF a) :
    ∑ k ∈ Finset.range (2 * N - 1), P09.autoconv (P05.extZero a) k = 1 :=
  P09.autoconv_pmf_sum_one hN a ha

private lemma min_sub_max_eq_sub_abs (u v h t : ℝ) :
    min (u + h) (t - v) - max u (t - v - h) = h - |t - (u + v + h)| := by
  by_cases hle : t ≤ u + v + h
  · have h1 : t - v ≤ u + h := by linarith
    have h2 : t - v - h ≤ u := by linarith
    have h3 : t - (u + v + h) ≤ 0 := by linarith
    rw [min_eq_right h1, max_eq_left h2, abs_of_nonpos h3]
    ring
  · push Not at hle
    have h1 : u + h ≤ t - v := by linarith
    have h2 : u ≤ t - v - h := by linarith
    have h3 : 0 ≤ t - (u + v + h) := by linarith
    rw [min_eq_left h1, max_eq_right h2, abs_of_nonneg h3]
    ring

private lemma cell_prod_ae_eq_Ioo (u v h t : ℝ) :
    (fun x : ℝ =>
        Set.indicator (Set.Ico u (u + h)) (fun _ => (1 : ℝ)) x *
        Set.indicator (Set.Ico v (v + h)) (fun _ => (1 : ℝ)) (t - x))
      =ᵐ[MeasureTheory.volume]
    Set.indicator (Set.Ioo (max u (t - v - h)) (min (u + h) (t - v))) (fun _ => (1 : ℝ)) := by
  have hu : ∀ᵐ x ∂MeasureTheory.volume, x ≠ u := by
    rw [MeasureTheory.ae_iff]; simp
  have hv1 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ t - v - h := by
    rw [MeasureTheory.ae_iff]; simp
  have hv2 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ t - v := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hu, hv1, hv2] with x hxu hxv1 hxv2
  by_cases hmem : x ∈ Set.Ioo (max u (t - v - h)) (min (u + h) (t - v))
  · have hL : max u (t - v - h) < x := hmem.1
    have hR : x < min (u + h) (t - v) := hmem.2
    have h1 : x ∈ Set.Ico u (u + h) :=
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hL), lt_of_lt_of_le hR (min_le_left _ _)⟩
    have h2 : t - x ∈ Set.Ico v (v + h) := by
      have ha : t - v - h < x := lt_of_le_of_lt (le_max_right _ _) hL
      have hb : x < t - v := lt_of_lt_of_le hR (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    simp [hmem, h1, h2]
  · rw [Set.indicator_of_notMem hmem]
    by_cases h1 : x ∈ Set.Ico u (u + h)
    · by_cases h2 : t - x ∈ Set.Ico v (v + h)
      · exfalso
        apply hmem
        have hux : u < x := lt_of_le_of_ne h1.1 (Ne.symm hxu)
        have hvx1 : t - v - h < x := by
          have : t - x < v + h := h2.2
          linarith
        have hvx2 : x < t - v := by
          have : v ≤ t - x := h2.1
          have hle : x ≤ t - v := by linarith
          exact lt_of_le_of_ne hle hxv2
        exact ⟨max_lt hux hvx1, lt_min h1.2 hvx2⟩
      · simp [h2]
    · simp [h1]

private lemma integrable_indicator_Ioo (L R : ℝ) :
    MeasureTheory.Integrable
      (Set.indicator (Set.Ioo L R) (fun _ => (1 : ℝ))) MeasureTheory.volume := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
  have hfin : MeasureTheory.volume (Set.Ioo L R) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top.ne
  exact MeasureTheory.integrableOn_const (hs := hfin)

private lemma integrable_cell_prod (u v h t : ℝ) :
    MeasureTheory.Integrable
      (fun x : ℝ =>
        Set.indicator (Set.Ico u (u + h)) (fun _ => (1 : ℝ)) x *
        Set.indicator (Set.Ico v (v + h)) (fun _ => (1 : ℝ)) (t - x))
      MeasureTheory.volume :=
  (integrable_indicator_Ioo (max u (t - v - h)) (min (u + h) (t - v))).congr
    (cell_prod_ae_eq_Ioo u v h t).symm

/-- **P10-F02:** La convolución continua de dos indicadores de celdas de igual ancho `h`
produce el triángulo desplazado `max 0 (h - |t - (u + v + h)|)`. -/
theorem convCont_indicator_Ico (u v h t : ℝ) :
    P09.Continuo.convCont
      (Set.indicator (Set.Ico u (u + h)) (fun _ => (1 : ℝ)))
      (Set.indicator (Set.Ico v (v + h)) (fun _ => (1 : ℝ))) t =
    max 0 (h - |t - (u + v + h)|) := by
  unfold P09.Continuo.convCont
  rw [MeasureTheory.integral_congr_ae (cell_prod_ae_eq_Ioo u v h t)]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo]
  rw [min_sub_max_eq_sub_abs u v h t]
  by_cases hpos : 0 ≤ h - |t - (u + v + h)|
  · rw [ENNReal.toReal_ofReal hpos, max_eq_right hpos]
  · push Not at hpos
    rw [ENNReal.ofReal_of_nonpos (le_of_lt hpos), ENNReal.toReal_zero, max_eq_left (le_of_lt hpos)]

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, MeasureTheory.Integrable (F i) MeasureTheory.volume) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, F i x) MeasureTheory.volume ∧
    (∫ x : ℝ, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x : ℝ, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, by simp⟩
  | @insert k s hks ih =>
    have hk := hF k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, MeasureTheory.Integrable (F i) MeasureTheory.volume :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ⟨hint, heq⟩ := ih hs
    have hrew : (fun x => ∑ i ∈ insert k s, F i x) = fun x => F k x + ∑ i ∈ s, F i x := by
      funext x
      exact Finset.sum_insert hks
    refine ⟨?_, ?_⟩
    · rw [hrew]
      exact hk.add hint
    · rw [hrew, MeasureTheory.integral_add hk hint, heq, Finset.sum_insert hks]

/-- **P10-F02 / F03 (expansión sombrero):** Para todo `N ≥ 1` y todo `t : ℝ`,
`(f_N * f_N)(t) = ∑ k ∈ range (2N - 1), (N * realAutoconv a k) * hat N k t`. -/
theorem convCont_stepFn_eq_sum_hat {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) (t : ℝ) :
    P09.Continuo.convCont (P09.InterfazP10.stepFn a) (P09.InterfazP10.stepFn a) t =
      ∑ k ∈ Finset.range (2 * N - 1), ((N : ℝ) * realAutoconv a k) * hat N k t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold P09.Continuo.convCont P09.InterfazP10.stepFn
  have hexpand :
      (fun x : ℝ =>
        (∑ i : Fin N, ((N : ℝ) * a i) *
          Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
            (fun _ => (1 : ℝ)) x) *
        (∑ j : Fin N, ((N : ℝ) * a j) *
          Set.indicator (Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)))
            (fun _ => (1 : ℝ)) (t - x))) =
      fun x : ℝ =>
        ∑ i : Fin N, ∑ j : Fin N,
          (((N : ℝ) * a i) * ((N : ℝ) * a j)) *
            (Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) x *
             Set.indicator (Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) (t - x)) := by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  have hint_pair : ∀ (i j : Fin N),
      MeasureTheory.Integrable
        (fun x : ℝ =>
          (((N : ℝ) * a i) * ((N : ℝ) * a j)) *
            (Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) x *
             Set.indicator (Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) (t - x)))
        MeasureTheory.volume := by
    intro i j
    have hi_end : ((i.val : ℝ) + 1) / (N : ℝ) = (i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      field_simp [hNne]
    have hj_end : ((j.val : ℝ) + 1) / (N : ℝ) = (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      field_simp [hNne]
    rw [hi_end, hj_end]
    exact (integrable_cell_prod ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))
      (1 / (N : ℝ)) t).const_mul _
  have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      MeasureTheory.Integrable
        (fun x : ℝ => ∑ j : Fin N,
          (((N : ℝ) * a i) * ((N : ℝ) * a j)) *
            (Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) x *
             Set.indicator (Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)))
              (fun _ => (1 : ℝ)) (t - x)))
        MeasureTheory.volume := by
    intro i _
    exact (integral_finset_sum_aux Finset.univ _ (fun j _ => hint_pair i j)).1
  rw [(integral_finset_sum_aux Finset.univ _ hint_outer).2]
  have hdouble :
      (∑ i : Fin N, ∫ x : ℝ, ∑ j : Fin N,
        (((N : ℝ) * a i) * ((N : ℝ) * a j)) *
          (Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
            (fun _ => (1 : ℝ)) x *
           Set.indicator (Set.Ico ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)))
            (fun _ => (1 : ℝ)) (t - x))) =
      ∑ i : Fin N, ∑ j : Fin N, ((N : ℝ) * (a i * a j)) * hat N (i.val + j.val) t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(integral_finset_sum_aux Finset.univ _ (fun j _ => hint_pair i j)).2]
    apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_const_mul]
    have hi_end : ((i.val : ℝ) + 1) / (N : ℝ) = (i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      field_simp [hNne]
    have hj_end : ((j.val : ℝ) + 1) / (N : ℝ) = (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      field_simp [hNne]
    rw [hi_end, hj_end]
    have hcell := convCont_indicator_Ico ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))
      (1 / (N : ℝ)) t
    unfold P09.Continuo.convCont at hcell
    rw [hcell]
    have hscale :
        (N : ℝ) * max 0 (1 / (N : ℝ) -
          |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))|) =
        hat N (i.val + j.val) t := by
      unfold hat
      rw [mul_max_of_nonneg _ _ (le_of_lt hNpos), mul_zero, mul_sub]
      have h1 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNne]
      have h2 : (N : ℝ) * |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))| =
          |(N : ℝ) * t - (((i.val + j.val : ℕ) : ℝ) + 1)| := by
        calc
          (N : ℝ) * |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))|
            = |(N : ℝ)| * |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))| := by
                rw [abs_of_pos hNpos]
          _ = |(N : ℝ) * (t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)))| := by
                rw [abs_mul]
          _ = |(N : ℝ) * t - (((i.val + j.val : ℕ) : ℝ) + 1)| := by
                congr 1
                push_cast
                field_simp [hNne]
      rw [h1, h2]
    calc
      ((N : ℝ) * a i) * ((N : ℝ) * a j) *
          max 0 (1 / (N : ℝ) -
            |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))|)
        = ((N : ℝ) * (a i * a j)) *
          ((N : ℝ) * max 0 (1 / (N : ℝ) -
            |t - ((i.val : ℝ) / (N : ℝ) + (j.val : ℝ) / (N : ℝ) + 1 / (N : ℝ))|)) := by ring
      _ = ((N : ℝ) * (a i * a j)) * hat N (i.val + j.val) t := by rw [hscale]
  rw [hdouble]
  -- Reagrupar la doble suma por diagonales k = i + j en range (2N - 1)
  have hdiag :
      (∑ k ∈ Finset.range (2 * N - 1), ((N : ℝ) * realAutoconv a k) * hat N k t) =
        ∑ k ∈ Finset.range (2 * N - 1), ∑ i : Fin N, ∑ j : Fin N,
          if i.val + j.val = k then ((N : ℝ) * (a i * a j)) * hat N k t else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    unfold realAutoconv
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  symm
  rw [hdiag, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hlt : i.val + j.val < 2 * N - 1 := by omega
  rw [Finset.sum_eq_single (i.val + j.val)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hlt)).elim

/-- **P10-F03 (valores nodales exactos):** En cada nodo interior `(m + 1) / N`
(`m < 2N - 1`), `(f_N * f_N)((m + 1) / N) = N * realAutoconv a m`. -/
theorem convCont_stepFn_at_node {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ)
    (m : ℕ) (hm : m < 2 * N - 1) :
    P09.Continuo.convCont (P09.InterfazP10.stepFn a) (P09.InterfazP10.stepFn a)
      (((m : ℝ) + 1) / (N : ℝ)) =
    (N : ℝ) * realAutoconv a m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [convCont_stepFn_eq_sum_hat hN a]
  rw [Finset.sum_eq_single m]
  · unfold hat
    have hc : (N : ℝ) * (((m : ℝ) + 1) / (N : ℝ)) - ((m : ℝ) + 1) = 0 := by
      field_simp [hNne]
      ring
    rw [hc, abs_zero]
    norm_num
  · intro k _ hkm
    unfold hat
    have hc : (N : ℝ) * (((m : ℝ) + 1) / (N : ℝ)) - ((k : ℝ) + 1) = (m : ℝ) - (k : ℝ) := by
      field_simp [hNne]
      ring
    rw [hc]
    have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · have hnat : k + 1 ≤ m := hlt
        have hcast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnat
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hnat : m + 1 ≤ k := hgt
        have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hmax : max (0 : ℝ) (1 - |(m : ℝ) - (k : ℝ)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hm)).elim

/-- Partición de la unidad sub-unitaria de las funciones sombrero: para todo `M : ℕ`
y todo `t : ℝ`, `∑ k ∈ range M, hat N k t ≤ 1`. -/
theorem sum_hat_le_one (N M : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range M, hat N k t ≤ 1 := by
  set y : ℝ := (N : ℝ) * t
  have hnonneg : ∀ k : ℕ, 0 ≤ hat N k t := fun k => le_max_left 0 _
  by_cases hy : y < 0
  · have hzero : ∀ k ∈ Finset.range M, hat N k t = 0 := by
      intro k _
      unfold hat
      change max (0 : ℝ) (1 - |y - ((k : ℝ) + 1)|) = 0
      have h1 : y - ((k : ℝ) + 1) ≤ -1 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      rw [abs_of_nonpos (by linarith)]
      exact max_eq_left (by linarith)
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · push Not at hy
    set n : ℕ := Nat.floor y
    have hny : (n : ℝ) ≤ y := Nat.floor_le hy
    have hyn : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
    cases hn : n with
    | zero =>
      rw [hn] at hny hyn
      simp only [Nat.cast_zero, zero_add] at hny hyn
      have hout : ∀ k ∈ Finset.range M, k ≠ 0 → hat N k t = 0 := by
        intro k _ hk0
        unfold hat
        change max (0 : ℝ) (1 - |y - ((k : ℝ) + 1)|) = 0
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        rw [abs_of_nonpos (by linarith)]
        exact max_eq_left (by linarith)
      by_cases h0 : 0 ∈ Finset.range M
      · rw [Finset.sum_eq_single 0 hout (fun h => (h h0).elim)]
        unfold hat
        simp only [Nat.cast_zero, zero_add]
        change max (0 : ℝ) (1 - |y - 1|) ≤ 1
        rw [abs_of_nonpos (by linarith)]
        exact max_le (by norm_num) (by linarith)
      · rw [Finset.sum_eq_zero (fun k hk => hout k hk (fun h => h0 (h ▸ hk)))]
        norm_num
    | succ d =>
      rw [hn] at hny hyn
      push_cast at hny hyn
      have hout : ∀ k : ℕ, k ∉ ({d, d + 1} : Finset ℕ) → hat N k t = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        unfold hat
        change max (0 : ℝ) (1 - |y - ((k : ℝ) + 1)|) = 0
        by_cases hkd : k < d
        · have hle : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
          rw [abs_of_nonneg (by linarith)]
          exact max_eq_left (by linarith)
        · have hge : d + 2 ≤ k := by omega
          have hgeR : (d : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge
          rw [abs_of_nonpos (by linarith)]
          exact max_eq_left (by linarith)
      have hsub :
          ∑ k ∈ Finset.range M, hat N k t ≤
            ∑ k ∈ ({d, d + 1} : Finset ℕ), hat N k t := by
        have hle1 :
            ∑ k ∈ Finset.range M, hat N k t ≤
              ∑ k ∈ Finset.range M ∪ {d, d + 1}, hat N k t :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun k _ _ => hnonneg k)
        have heq2 :
            ∑ k ∈ Finset.range M ∪ {d, d + 1}, hat N k t =
              ∑ k ∈ ({d, d + 1} : Finset ℕ), hat N k t := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro k _ hnot
          exact hout k hnot
        linarith
      have hne : d ≠ d + 1 := by omega
      have hpair :
          ∑ k ∈ ({d, d + 1} : Finset ℕ), hat N k t = hat N d t + hat N (d + 1) t := by
        rw [Finset.sum_pair hne]
      have hd_val : hat N d t = 1 - (y - ((d : ℝ) + 1)) := by
        unfold hat
        change max (0 : ℝ) (1 - |y - ((d : ℝ) + 1)|) = 1 - (y - ((d : ℝ) + 1))
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_right (by linarith)
      have hd1_val : hat N (d + 1) t = 1 - (((d : ℝ) + 1 + 1) - y) := by
        unfold hat
        change max (0 : ℝ) (1 - |y - (((d + 1 : ℕ) : ℝ) + 1)|) = 1 - (((d : ℝ) + 1 + 1) - y)
        push_cast
        rw [abs_of_nonpos (by linarith)]
        have hneg : -(y - ((d : ℝ) + 1 + 1)) = (d : ℝ) + 1 + 1 - y := by ring
        rw [hneg]
        exact max_eq_right (by linarith)
      linarith

/-- **P10-F03 (cota puntual uniforme sobre todo `ℝ`):** Si `N * realAutoconv a k ≤ U`
en todos los nodos `k < 2N - 1` (`U ≥ 0`), entonces `(f_N * f_N)(t) ≤ U` para todo `t : ℝ`. -/
theorem convCont_stepFn_le_of_bound {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) (U : ℝ)
    (hU : 0 ≤ U) (hb : ∀ k, k < 2 * N - 1 → (N : ℝ) * realAutoconv a k ≤ U) (t : ℝ) :
    P09.Continuo.convCont (P09.InterfazP10.stepFn a) (P09.InterfazP10.stepFn a) t ≤ U := by
  rw [convCont_stepFn_eq_sum_hat hN a t]
  calc
    ∑ k ∈ Finset.range (2 * N - 1), ((N : ℝ) * realAutoconv a k) * hat N k t
      ≤ ∑ k ∈ Finset.range (2 * N - 1), U * hat N k t := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_right (hb k (Finset.mem_range.mp hk)) (le_max_left 0 _)
    _ = U * ∑ k ∈ Finset.range (2 * N - 1), hat N k t := by rw [← Finset.mul_sum]
    _ ≤ U * 1 := mul_le_mul_of_nonneg_left (sum_hat_le_one N (2 * N - 1) t) hU
    _ = U := mul_one U

/-- Puente algebraico entre `realAutoconv` sobre `ℝ` y `P09.autoconv` sobre `ℚ`. -/
theorem realAutoconv_cast_eq {N : ℕ} (a : Fin N → ℚ) (k : ℕ) :
    realAutoconv (fun i => (a i : ℝ)) k = (P09.autoconv (P05.extZero a) k : ℝ) := by
  unfold realAutoconv P09.autoconv
  by_cases hk : k < N + N
  · have hdiag := P05.convPMF_eq_diag_sum a a ⟨k, hk⟩
    unfold P05.convPMF at hdiag
    dsimp only at hdiag
    rw [hdiag]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · have hzeroR :
        (∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = k then (a i : ℝ) * (a j : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have hne : i.val + j.val ≠ k := by omega
      simp [hne]
    have hzeroQ : P04.conv (P05.extZero a) (P05.extZero a) k = 0 := by
      by_cases hN0 : N = 0
      · subst hN0
        unfold P04.conv P05.extZero
        simp
      · exact P04.conv_eq_zero_of_support (P05.extZero a) (P05.extZero a)
          (fun _ hj => P05.extZero_eq_zero a hj)
          (fun _ hj => P05.extZero_eq_zero a hj)
          k (by omega) (by omega) (by omega)
    rw [hzeroR, hzeroQ, Rat.cast_zero]

/-- **P10-F04 (soundness continua del verificador entero):**
Si `b : Fin N → ℕ` suma `D > 0` (`N ≥ 1`) y satisface el certificado entero
`∀ k : Fin (2N - 1), q * N * intAutoconv b k ≤ p * D²` (`q > 0`), entonces la
densidad escalonada asociada `f_N` cumple simultáneamente:
1. `f_N ≥ 0` en todo `ℝ` y soporte contenido en `[0, 1)`;
2. masa integral exacta `∫ x in 0..1, f_N x = 1`;
3. cota puntual uniforme `(f_N * f_N)(t) ≤ p / q` para **todo** `t : ℝ`. -/
theorem continuous_peak_cert_sound {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → ℕ) (D p q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hsum : ∑ i : Fin N, b i = D)
    (hcert : ∀ k : Fin (2 * N - 1), q * N * P09.InterfazP10.intAutoconv b k.val ≤ p * D ^ 2) :
    let aR : Fin N → ℝ := fun i => (P09.InterfazP10.ratWeight b D i : ℝ)
    let fN : ℝ → ℝ := P09.InterfazP10.stepFn aR
    (∀ x : ℝ, 0 ≤ fN x) ∧
    (∀ x : ℝ, x < 0 → fN x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → fN x = 0) ∧
    (∫ x in (0 : ℝ)..1, fN x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont fN fN t ≤ (p : ℝ) / (q : ℝ)) := by
  dsimp only
  have hpmf : P05.IsPMF (P09.InterfazP10.ratWeight b D) :=
    P09.InterfazP10.ratWeight_isPMF b D hD hsum
  have haR_nonneg : ∀ i : Fin N, 0 ≤ (P09.InterfazP10.ratWeight b D i : ℝ) := by
    intro i
    exact_mod_cast hpmf.1 i
  refine ⟨P09.InterfazP10.stepFn_nonneg _ haR_nonneg,
    fun x hx => P09.InterfazP10.stepFn_eq_zero_of_lt_zero _ hx,
    fun x hx => P09.InterfazP10.stepFn_eq_zero_of_one_le hN _ hx, ?_, ?_⟩
  · rw [P09.InterfazP10.integral_stepFn hN]
    have hm : (∑ i : Fin N, P09.InterfazP10.ratWeight b D i) = 1 := hpmf.2
    exact_mod_cast hm
  · intro t
    have hcert' : ∀ k, k < 2 * N - 1 → q * N * P09.InterfazP10.intAutoconv b k ≤ p * D ^ 2 :=
      fun k hk => hcert ⟨k, hk⟩
    apply convCont_stepFn_le_of_bound hN _ ((p : ℝ) / (q : ℝ)) (by positivity)
    intro k hk
    rw [realAutoconv_cast_eq]
    have hq_bound := P09.InterfazP10.peak_bound_of_int_cert hN b D p q hD hq hcert' k
    have hq_real :
        (((N : ℚ) * P09.autoconv (P05.extZero (P09.InterfazP10.ratWeight b D)) k : ℚ) : ℝ) ≤
          (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq_bound
    simpa using hq_real

end P10

end
