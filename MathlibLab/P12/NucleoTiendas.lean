/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P12.ParsevalAutoconv
public import MathlibLab.P12.SchurEnergia

/-!
# P12 — Núcleo de tiendas, positividad de Gram y dominación de potenciales

Formaliza el núcleo de mezcla de tiendas `tentMix` y su simetrización:
- Identidad elemental `∫ 1_{[x-w/2, x+w/2]} · 1_{[y-w/2, y+w/2]} = max 0 (w - |x - y|)`
  y positividad de la forma cuadrática de Gram (sin transformada de Fourier).
- Identidades de emparejamiento con `convCont`, `autocorrCont` y cota hiperbólica
  `∫ (g ⋆ g)(t) cosh(α t) dt ≤ (∫ g(x) cosh(α x) dx)²`.
- Interpolación afín a trozos entre nudos `j / (4P)` y dominación en `[-1/4, 1/4]`.
-/

@[expose] public section

namespace P12.NucleoTiendas

open MeasureTheory Set

/-- Núcleo tienda normalizado de semiancho `w > 0`: `T_w(t) = max(0, w - |t|) / w²`. -/
noncomputable def tent (w t : ℝ) : ℝ :=
  max 0 (w - |t|) / w ^ 2

/-- Mezcla finita de tiendas `K(t) = ∑_i m_i T_{w_i}(t)`. -/
noncomputable def tentMix {I : Type*} (s : Finset I) (w m : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, m i * tent (w i) t

/-- Núcleo simetrizado `K_sym(x, y) = K(x - y) + K(x + y)`. -/
def symKernel (K : ℝ → ℝ) (x y : ℝ) : ℝ :=
  K (x - y) + K (x + y)

/-- Indicadora simetrizada `φ_{w, x}(u) = 1_{[x-w/2, x+w/2]}(u) + 1_{[-x-w/2, -x+w/2]}(u)`. -/
noncomputable def symBox (w x u : ℝ) : ℝ :=
  (Icc (x - w / 2) (x + w / 2)).indicator (fun _ => (1 : ℝ)) u +
    (Icc (-x - w / 2) (-x + w / 2)).indicator (fun _ => (1 : ℝ)) u

private theorem integrable_add' {f₁ f₂ : ℝ → ℝ}
    (h1 : Integrable f₁ volume) (h2 : Integrable f₂ volume) :
    Integrable (fun u : ℝ => f₁ u + f₂ u) volume :=
  h1.add h2

private theorem integral_add' {f₁ f₂ : ℝ → ℝ}
    (h1 : Integrable f₁ volume) (h2 : Integrable f₂ volume) :
    (∫ u : ℝ, f₁ u + f₂ u) = (∫ u : ℝ, f₁ u) + ∫ u : ℝ, f₂ u :=
  integral_add h1 h2

private theorem integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun u : ℝ => ∑ i ∈ s, f i u) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      have h1 : Integrable (f a) volume := hf a (Finset.mem_insert_self a t)
      have h2 : Integrable (fun u => ∑ i ∈ t, f i u) volume :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hEq : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
        funext u; exact Finset.sum_insert hat
      rw [hEq]
      exact h1.add h2

private theorem integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ u : ℝ, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      have h1 : Integrable (f a) volume := hf a (Finset.mem_insert_self a t)
      have h2 : Integrable (fun u => ∑ i ∈ t, f i u) volume :=
        integrable_finset_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hEq : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
        funext u; exact Finset.sum_insert hat
      rw [hEq, integral_add' h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert hat]

private theorem indicator_Icc_mul (a b c d u : ℝ) :
    (Icc a b).indicator (fun _ => (1 : ℝ)) u * (Icc c d).indicator (fun _ => (1 : ℝ)) u =
      (Icc (max a c) (min b d)).indicator (fun _ => (1 : ℝ)) u := by
  by_cases h1 : u ∈ Icc a b <;> by_cases h2 : u ∈ Icc c d
  · have h12 : u ∈ Icc (max a c) (min b d) :=
      ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
    simp [h1, h2, h12]
  · have h12 : u ∉ Icc (max a c) (min b d) := fun h =>
      h2 ⟨(le_max_right a c).trans h.1, h.2.trans (min_le_right b d)⟩
    simp [h1, h2, h12]
  · have h12 : u ∉ Icc (max a c) (min b d) := fun h =>
      h1 ⟨(le_max_left a c).trans h.1, h.2.trans (min_le_left b d)⟩
    simp [h1, h2, h12]
  · have h12 : u ∉ Icc (max a c) (min b d) := fun h =>
      h1 ⟨(le_max_left a c).trans h.1, h.2.trans (min_le_left b d)⟩
    simp [h1, h2, h12]

theorem tent_nonneg {w t : ℝ} : 0 ≤ tent w t :=
  div_nonneg (le_max_left _ _) (sq_nonneg w)

theorem tent_even (w t : ℝ) : tent w (-t) = tent w t := by
  simp [tent]

theorem tent_eq_zero_of_le {w t : ℝ} (ht : w ≤ |t|) : tent w t = 0 := by
  unfold tent
  rw [max_eq_left (by linarith), zero_div]

theorem tent_continuous (w : ℝ) : Continuous (tent w) :=
  ((continuous_const.max (continuous_const.sub continuous_abs)).div_const _)

theorem tentMix_nonneg {I : Type*} {s : Finset I} {w m : I → ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (t : ℝ) : 0 ≤ tentMix s w m t :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi) tent_nonneg

theorem tentMix_even {I : Type*} (s : Finset I) (w m : I → ℝ) (t : ℝ) :
    tentMix s w m (-t) = tentMix s w m t := by
  simp [tentMix, tent_even]

theorem tentMix_continuous {I : Type*} (s : Finset I) (w m : I → ℝ) :
    Continuous (tentMix s w m) := by
  classical
  unfold tentMix
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
      have hEq : (fun x => ∑ i ∈ insert a t, m i * tent (w i) x) =
          fun x => m a * tent (w a) x + ∑ i ∈ t, m i * tent (w i) x := by
        funext x; exact Finset.sum_insert hat
      rw [hEq]
      exact (continuous_const.mul (tent_continuous (w a))).add ih

theorem tentMix_support_half {I : Type*} {s : Finset I} {w m : I → ℝ}
    (hw_le : ∀ i ∈ s, w i ≤ 1 / 2)
    (t : ℝ) (ht : t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    tentMix s w m t = 0 := by
  unfold tentMix
  refine Finset.sum_eq_zero fun i hi => ?_
  have habs : 1 / 2 ≤ |t| := by
    by_cases h0 : 0 ≤ t
    · rw [abs_of_nonneg h0]
      by_contra hlt
      exact ht ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge h0)]
      by_contra hlt
      exact ht ⟨by linarith, by linarith⟩
  rw [tent_eq_zero_of_le ((hw_le i hi).trans habs), mul_zero]

/-- Solapamiento de cajas: `∫ 1_{[x-w/2,x+w/2]} · 1_{[y-w/2,y+w/2]} = max(0, w - |x-y|)`. -/
theorem integral_box_mul_box (w x y : ℝ) :
    (∫ u : ℝ,
      (Icc (x - w / 2) (x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
      (Icc (y - w / 2) (y + w / 2)).indicator (fun _ => (1 : ℝ)) u) =
      max 0 (w - |x - y|) := by
  have hprod :
      (fun u : ℝ =>
        (Icc (x - w / 2) (x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
        (Icc (y - w / 2) (y + w / 2)).indicator (fun _ => (1 : ℝ)) u) =
      (Icc (max (x - w / 2) (y - w / 2)) (min (x + w / 2) (y + w / 2))).indicator
        (fun _ => (1 : ℝ)) := by
    funext u
    exact indicator_Icc_mul _ _ _ _ u
  rw [hprod, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Icc]
  have hdiff : min (x + w / 2) (y + w / 2) - max (x - w / 2) (y - w / 2) = w - |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
  rw [hdiff]
  by_cases h : 0 ≤ w - |x - y|
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), ENNReal.toReal_zero,
      max_eq_left (le_of_not_ge h)]

theorem integrable_box (a b : ℝ) :
    Integrable ((Icc a b).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
  (integrableOn_const (hs := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc

theorem integrable_symBox (w x : ℝ) : Integrable (symBox w x) volume :=
  (integrable_box _ _).add (integrable_box _ _)

/-- Producto interno de cajas: `(1 / (2w²)) ∫ φ_{w,x} φ_{w,y} = T_w(x-y) + T_w(x+y)`. -/
theorem integral_symBox_mul {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    (∫ u : ℝ, symBox w x u * symBox w y u) / (2 * w ^ 2) =
      symKernel (tent w) x y := by
  let p1 : ℝ → ℝ := fun u =>
    (Icc (x - w / 2) (x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
    (Icc (y - w / 2) (y + w / 2)).indicator (fun _ => (1 : ℝ)) u
  let p2 : ℝ → ℝ := fun u =>
    (Icc (x - w / 2) (x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
    (Icc (-y - w / 2) (-y + w / 2)).indicator (fun _ => (1 : ℝ)) u
  let p3 : ℝ → ℝ := fun u =>
    (Icc (-x - w / 2) (-x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
    (Icc (y - w / 2) (y + w / 2)).indicator (fun _ => (1 : ℝ)) u
  let p4 : ℝ → ℝ := fun u =>
    (Icc (-x - w / 2) (-x + w / 2)).indicator (fun _ => (1 : ℝ)) u *
    (Icc (-y - w / 2) (-y + w / 2)).indicator (fun _ => (1 : ℝ)) u
  have hint : ∀ a b c d : ℝ,
      Integrable (fun u : ℝ =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) u * (Icc c d).indicator (fun _ => (1 : ℝ)) u)
        volume := by
    intro a b c d
    have hEq : (fun u : ℝ =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) u * (Icc c d).indicator (fun _ => (1 : ℝ)) u) =
        (Icc (max a c) (min b d)).indicator (fun _ => (1 : ℝ)) := by
      funext u; exact indicator_Icc_mul a b c d u
    rw [hEq]
    exact integrable_box _ _
  have hp1 : Integrable p1 volume := hint _ _ _ _
  have hp2 : Integrable p2 volume := hint _ _ _ _
  have hp3 : Integrable p3 volume := hint _ _ _ _
  have hp4 : Integrable p4 volume := hint _ _ _ _
  have hexp : (fun u : ℝ => symBox w x u * symBox w y u) =
      fun u => (p1 u + p2 u) + (p3 u + p4 u) := by
    funext u; dsimp only [symBox, p1, p2, p3, p4]; ring
  rw [hexp, integral_add' (integrable_add' hp1 hp2) (integrable_add' hp3 hp4),
    integral_add' hp1 hp2, integral_add' hp3 hp4]
  dsimp only [p1, p2, p3, p4]
  rw [integral_box_mul_box w x y, integral_box_mul_box w x (-y),
    integral_box_mul_box w (-x) y, integral_box_mul_box w (-x) (-y)]
  have h1 : |-x - -y| = |x - y| := by rw [show -x - -y = -(x - y) by ring, abs_neg]
  have h2 : |-x - y| = |x + y| := by rw [show -x - y = -(x + y) by ring, abs_neg]
  have h3 : |x - -y| = |x + y| := by rw [sub_neg_eq_add]
  rw [h1, h2, h3]
  unfold symKernel tent
  field_simp [ne_of_gt hw]
  ring

/-- Forma cuadrática de Gram no negativa para una única tienda `T_w` (`w > 0`). -/
theorem gram_nonneg_single_tent {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_supp : ∀ x, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    {N : ℕ} (pts : Fin N → ℝ) (w₁ w₂ : Fin N → ℝ) (a b : ℝ) :
    0 ≤ (∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel (tent w) x y)
      - 2 * a * (∑ j : Fin N, w₁ j * ∫ x : ℝ, g x * symKernel (tent w) x (pts j))
      - 2 * b * (∑ j : Fin N, w₂ j * ∫ x : ℝ, g x * symKernel (tent w) x (pts j))
      + a ^ 2 * (∑ i : Fin N, ∑ j : Fin N, w₁ i * w₁ j * symKernel (tent w) (pts i) (pts j))
      + 2 * a * b * (∑ i : Fin N, ∑ j : Fin N, w₁ i * w₂ j * symKernel (tent w) (pts i) (pts j))
      + b ^ 2 * (∑ i : Fin N, ∑ j : Fin N, w₂ i * w₂ j * symKernel (tent w) (pts i) (pts j)) := by
  let F : ℝ → ℝ := fun u => ∫ x : ℝ, g x * symBox w x u
  let S₁ : ℝ → ℝ := fun u => ∑ j : Fin N, w₁ j * symBox w (pts j) u
  let S₂ : ℝ → ℝ := fun u => ∑ j : Fin N, w₂ j * symBox w (pts j) u
  let σ : ℝ → ℝ := fun u => F u - a * S₁ u - b * S₂ u
  have hbox_le : ∀ x u : ℝ, 0 ≤ symBox w x u ∧ symBox w x u ≤ 2 := by
    intro x u
    dsimp only [symBox]
    have h1 : ∀ c d : ℝ,
        0 ≤ (Icc c d).indicator (fun _ => (1 : ℝ)) u ∧
          (Icc c d).indicator (fun _ => (1 : ℝ)) u ≤ 1 := by
      intro c d
      by_cases hu : u ∈ Icc c d <;> simp [hu]
    obtain ⟨a1, b1⟩ := h1 (x - w / 2) (x + w / 2)
    obtain ⟨a2, b2⟩ := h1 (-x - w / 2) (-x + w / 2)
    exact ⟨by linarith, by linarith⟩
  have hmeas_box : Measurable fun p : ℝ × ℝ => symBox w p.2 p.1 := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.2 - w / 2 ≤ p.1 ∧ p.1 ≤ p.2 + w / 2} :=
      (measurableSet_le (measurable_snd.sub measurable_const) measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_snd.add measurable_const))
    have h2 : MeasurableSet {p : ℝ × ℝ | -p.2 - w / 2 ≤ p.1 ∧ p.1 ≤ -p.2 + w / 2} :=
      (measurableSet_le (measurable_snd.neg.sub measurable_const) measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_snd.neg.add measurable_const))
    have hEq : (fun p : ℝ × ℝ => symBox w p.2 p.1) =
        ({p : ℝ × ℝ | p.2 - w / 2 ≤ p.1 ∧ p.1 ≤ p.2 + w / 2}).indicator (fun _ => (1 : ℝ)) +
        ({p : ℝ × ℝ | -p.2 - w / 2 ≤ p.1 ∧ p.1 ≤ -p.2 + w / 2}).indicator (fun _ => (1 : ℝ)) := by
      funext p
      dsimp only [symBox, Pi.add_apply]
      rfl
    rw [hEq]
    exact (measurable_const.indicator h1).add (measurable_const.indicator h2)
  set B : Set ℝ := Icc (-(1 / 4 + w / 2)) (1 / 4 + w / 2)
  have hsupp_box : ∀ x u : ℝ, x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) → u ∉ B → symBox w x u = 0 := by
    intro x u hx hu
    dsimp only [symBox]
    have h1 : u ∉ Icc (x - w / 2) (x + w / 2) := by
      intro h; apply hu; exact ⟨by linarith [hx.1, h.1], by linarith [hx.2, h.2]⟩
    have h2 : u ∉ Icc (-x - w / 2) (-x + w / 2) := by
      intro h; apply hu; exact ⟨by linarith [hx.2, h.1], by linarith [hx.1, h.2]⟩
    simp [h1, h2]
  have hprod_g : Integrable (fun p : ℝ × ℝ => g p.2 * symBox w p.2 p.1)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2 * symBox w p.2 p.1)
        (volume.prod volume) :=
      (hg_int.aestronglyMeasurable.comp_snd).mul hmeas_box.aestronglyMeasurable
    have hB_int : Integrable (B.indicator (fun _ : ℝ => (2 : ℝ))) volume :=
      (integrableOn_const (hs := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hdom : Integrable (fun p : ℝ × ℝ => B.indicator (fun _ => (2 : ℝ)) p.1 * g p.2)
        (volume.prod volume) := hB_int.mul_prod hg_int
    refine hdom.mono' hm (ae_of_all _ fun p => ?_)
    by_cases hx : p.2 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
    · by_cases hu : p.1 ∈ B
      · rw [indicator_of_mem hu, Real.norm_of_nonneg (mul_nonneg (hg_nn p.2) (hbox_le _ _).1)]
        linarith [mul_le_mul_of_nonneg_left (hbox_le p.2 p.1).2 (hg_nn p.2)]
      · rw [hsupp_box p.2 p.1 hx hu, mul_zero, norm_zero]
        exact mul_nonneg (by by_cases h : p.1 ∈ B <;> simp [h]) (hg_nn p.2)
    · rw [hg_supp p.2 hx, zero_mul, norm_zero, mul_zero]
  have hF_int : Integrable F volume := hprod_g.integral_prod_left
  have hF_bound : ∀ u : ℝ, 0 ≤ F u ∧ F u ≤ 2 * ∫ x : ℝ, g x := by
    intro u
    refine ⟨integral_nonneg fun x => mul_nonneg (hg_nn x) (hbox_le x u).1, ?_⟩
    rw [← integral_const_mul]
    refine integral_mono ?_ (hg_int.const_mul 2) fun x => ?_
    · refine (hg_int.const_mul 2).mono'
        (hg_int.aestronglyMeasurable.mul
          (hmeas_box.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn x) (hbox_le x u).1)]
      linarith [mul_le_mul_of_nonneg_left (hbox_le x u).2 (hg_nn x)]
    · linarith [mul_le_mul_of_nonneg_left (hbox_le x u).2 (hg_nn x)]
  have hS_int : ∀ c : Fin N → ℝ,
      Integrable (fun u => ∑ j : Fin N, c j * symBox w (pts j) u) volume :=
    fun c => integrable_finset_sum' _ _ fun j _ => (integrable_symBox w (pts j)).const_mul (c j)
  have hS_bound : ∀ c : Fin N → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : ℝ, ‖∑ j : Fin N, c j * symBox w (pts j) u‖ ≤ M := by
    intro c
    refine ⟨∑ j : Fin N, |c j| * 2, Finset.sum_nonneg fun j _ => by positivity, fun u => ?_⟩
    calc
      ‖∑ j : Fin N, c j * symBox w (pts j) u‖
          ≤ ∑ j : Fin N, ‖c j * symBox w (pts j) u‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, |c j| * 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hbox_le _ _).1]
            exact mul_le_mul_of_nonneg_left (hbox_le _ _).2 (abs_nonneg _)
  have hFF_int : Integrable (fun u => F u * F u) volume := by
    refine (hF_int.const_mul (2 * ∫ x : ℝ, g x)).mono'
      (hF_int.aestronglyMeasurable.mul hF_int.aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hF_bound u).1 (hF_bound u).1)]
    exact mul_le_mul_of_nonneg_right (hF_bound u).2 (hF_bound u).1
  have hFS_int : ∀ c : Fin N → ℝ,
      Integrable (fun u => F u * ∑ j : Fin N, c j * symBox w (pts j) u) volume := by
    intro c
    obtain ⟨M, _, hMb⟩ := hS_bound c
    refine (hF_int.const_mul M).mono'
      (hF_int.aestronglyMeasurable.mul (hS_int c).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hF_bound u).1, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMb u) (hF_bound u).1
  have hSS_int : ∀ c d : Fin N → ℝ,
      Integrable (fun u =>
        (∑ i : Fin N, c i * symBox w (pts i) u) * (∑ j : Fin N, d j * symBox w (pts j) u))
        volume := by
    intro c d
    obtain ⟨M, _, hMb⟩ := hS_bound c
    refine ((hS_int d).norm.const_mul M).mono'
      ((hS_int c).aestronglyMeasurable.mul (hS_int d).aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMb u) (norm_nonneg _)
  have hFF_eq : (∫ u : ℝ, F u * F u) / (2 * w ^ 2) =
      ∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel (tent w) x y := by
    have hB_int : Integrable (B.indicator (fun _ : ℝ => (4 : ℝ))) volume :=
      (integrableOn_const (hs := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have htrip : Integrable
        (fun p : ℝ × ℝ × ℝ => g p.2.1 * g p.2.2 * (symBox w p.2.1 p.1 * symBox w p.2.2 p.1))
        (volume.prod (volume.prod volume)) := by
      have hm : AEStronglyMeasurable
          (fun p : ℝ × ℝ × ℝ => g p.2.1 * g p.2.2 * (symBox w p.2.1 p.1 * symBox w p.2.2 p.1))
          (volume.prod (volume.prod volume)) :=
        (((hg_int.aestronglyMeasurable.comp_fst.comp_snd).mul
          (hg_int.aestronglyMeasurable.comp_snd.comp_snd)).mul
          ((hmeas_box.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            (hmeas_box.comp
              (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable)
      have hdom : Integrable
          (fun p : ℝ × ℝ × ℝ => B.indicator (fun _ => (4 : ℝ)) p.1 * (g p.2.1 * g p.2.2))
          (volume.prod (volume.prod volume)) := hB_int.mul_prod (hg_int.mul_prod hg_int)
      refine hdom.mono' hm (ae_of_all _ fun p => ?_)
      by_cases hx : p.2.1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
      · by_cases hy : p.2.2 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
        · by_cases hu : p.1 ∈ B
          · rw [indicator_of_mem hu, Real.norm_of_nonneg
              (mul_nonneg (mul_nonneg (hg_nn _) (hg_nn _))
                (mul_nonneg (hbox_le _ _).1 (hbox_le _ _).1))]
            have h4 : symBox w p.2.1 p.1 * symBox w p.2.2 p.1 ≤ 4 := by
              nlinarith [(hbox_le p.2.1 p.1).1, (hbox_le p.2.1 p.1).2,
                (hbox_le p.2.2 p.1).1, (hbox_le p.2.2 p.1).2]
            nlinarith [mul_nonneg (hg_nn p.2.1) (hg_nn p.2.2)]
          · rw [hsupp_box p.2.1 p.1 hx hu, zero_mul, mul_zero, norm_zero]
            exact mul_nonneg (by by_cases h : p.1 ∈ B <;> simp [h])
              (mul_nonneg (hg_nn _) (hg_nn _))
        · rw [hg_supp p.2.2 hy, mul_zero, zero_mul, norm_zero, mul_zero]
      · rw [hg_supp p.2.1 hx, zero_mul, zero_mul, norm_zero, mul_zero]
    have hstep1 : (∫ u : ℝ, F u * F u) =
        ∫ u : ℝ, ∫ q : ℝ × ℝ, g q.1 * g q.2 * (symBox w q.1 u * symBox w q.2 u) := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [F]
      have h1 : (∫ x : ℝ, g x * symBox w x u) * (∫ y : ℝ, g y * symBox w y u) =
          ∫ q : ℝ × ℝ, (g q.1 * symBox w q.1 u) * (g q.2 * symBox w q.2 u) :=
        (integral_prod_mul (fun x => g x * symBox w x u) (fun y => g y * symBox w y u)).symm
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      ring
    rw [hstep1, integral_integral_swap htrip, ← integral_div]
    have hprod_q : Integrable
        (fun q : ℝ × ℝ =>
          (∫ u : ℝ, g q.1 * g q.2 * (symBox w q.1 u * symBox w q.2 u)) / (2 * w ^ 2))
        (volume.prod volume) := htrip.integral_prod_right.div_const (2 * w ^ 2)
    rw [show (∫ a : ℝ × ℝ,
          (∫ x : ℝ, g a.1 * g a.2 * (symBox w a.1 x * symBox w a.2 x)) / (2 * w ^ 2)) =
        ∫ a : ℝ × ℝ,
          (∫ x : ℝ, g a.1 * g a.2 * (symBox w a.1 x * symBox w a.2 x)) / (2 * w ^ 2)
          ∂(volume.prod volume) from rfl]
    rw [integral_prod _ hprod_q]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [integral_const_mul, mul_div_assoc, integral_symBox_mul hw x y]
  have hFS_eq : ∀ c : Fin N → ℝ,
      (∫ u : ℝ, F u * ∑ j : Fin N, c j * symBox w (pts j) u) / (2 * w ^ 2) =
        ∑ j : Fin N, c j * ∫ x : ℝ, g x * symKernel (tent w) x (pts j) := by
    intro c
    have hsum_eq : (fun u : ℝ => F u * ∑ j : Fin N, c j * symBox w (pts j) u) =
        fun u => ∑ j : Fin N, c j * (F u * symBox w (pts j) u) := by
      funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsum_eq, integral_finset_sum' _ _ (fun j _ => by
      have hterm : Integrable (fun u => F u * symBox w (pts j) u) volume := by
        refine (hF_int.const_mul 2).mono'
          (hF_int.aestronglyMeasurable.mul (integrable_symBox w (pts j)).aestronglyMeasurable)
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hF_bound u).1 (hbox_le _ _).1)]
        linarith [mul_le_mul_of_nonneg_left (hbox_le (pts j) u).2 (hF_bound u).1]
      exact hterm.const_mul (c j)), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, mul_div_assoc]
    congr 1
    have hprod2 : Integrable
        (fun p : ℝ × ℝ => g p.2 * (symBox w p.2 p.1 * symBox w (pts j) p.1))
        (volume.prod volume) := by
      have hm : AEStronglyMeasurable
          (fun p : ℝ × ℝ => g p.2 * (symBox w p.2 p.1 * symBox w (pts j) p.1))
          (volume.prod volume) :=
        (hg_int.aestronglyMeasurable.comp_snd).mul
          (hmeas_box.aestronglyMeasurable.mul
            (integrable_symBox w (pts j)).aestronglyMeasurable.comp_fst)
      have hdom : Integrable (fun p : ℝ × ℝ => (2 : ℝ) * (g p.2 * symBox w p.2 p.1))
          (volume.prod volume) := hprod_g.const_mul 2
      refine hdom.mono' hm (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg
        (mul_nonneg (hg_nn p.2) (mul_nonneg (hbox_le _ _).1 (hbox_le _ _).1))]
      have hle := mul_le_mul_of_nonneg_left (hbox_le (pts j) p.1).2 (hbox_le p.2 p.1).1
      nlinarith [hg_nn p.2]
    have hrew : (∫ u : ℝ, F u * symBox w (pts j) u) =
        ∫ u : ℝ, ∫ x : ℝ, g x * (symBox w x u * symBox w (pts j) u) := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [F]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      ring
    rw [hrew, integral_integral_swap hprod2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul, mul_div_assoc, integral_symBox_mul hw x (pts j)]
  have hSS_eq : ∀ c d : Fin N → ℝ,
      (∫ u : ℝ, (∑ i : Fin N, c i * symBox w (pts i) u) *
        (∑ j : Fin N, d j * symBox w (pts j) u)) / (2 * w ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, c i * d j * symKernel (tent w) (pts i) (pts j) := by
    intro c d
    have hsum_eq : (fun u : ℝ =>
        (∑ i : Fin N, c i * symBox w (pts i) u) * (∑ j : Fin N, d j * symBox w (pts j) u)) =
        fun u => ∑ i : Fin N, ∑ j : Fin N,
          c i * d j * (symBox w (pts i) u * symBox w (pts j) u) := by
      funext u
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hterm_int : ∀ i j : Fin N,
        Integrable (fun u => c i * d j * (symBox w (pts i) u * symBox w (pts j) u)) volume := by
      intro i j
      have h1 : Integrable (fun u => symBox w (pts i) u * symBox w (pts j) u) volume := by
        refine ((integrable_symBox w (pts i)).const_mul 2).mono'
          ((integrable_symBox w (pts i)).aestronglyMeasurable.mul
            (integrable_symBox w (pts j)).aestronglyMeasurable)
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hbox_le _ _).1 (hbox_le _ _).1)]
        linarith [mul_le_mul_of_nonneg_left (hbox_le (pts j) u).2 (hbox_le (pts i) u).1]
      exact h1.const_mul (c i * d j)
    rw [hsum_eq,
      integral_finset_sum' _ _ (fun i _ => integrable_finset_sum' _ _ (fun j _ => hterm_int i j)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum' _ _ (fun j _ => hterm_int i j), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, mul_div_assoc, integral_symBox_mul hw (pts i) (pts j)]
  have hnonneg : 0 ≤ (∫ u : ℝ, σ u ^ 2) / (2 * w ^ 2) :=
    div_nonneg (integral_nonneg fun u => sq_nonneg (σ u)) (by positivity)
  have hexp_σ : (fun u : ℝ => σ u ^ 2) = fun u =>
      ((F u * F u + (-(2 * a)) * (F u * S₁ u)) + (-(2 * b)) * (F u * S₂ u)) +
      ((a ^ 2 * (S₁ u * S₁ u) + (2 * a * b) * (S₁ u * S₂ u)) + b ^ 2 * (S₂ u * S₂ u)) := by
    funext u; dsimp only [σ]; ring
  have h1a : Integrable (fun u : ℝ => -(2 * a) * (F u * S₁ u)) volume :=
    (hFS_int w₁).const_mul _
  have h1b : Integrable (fun u : ℝ => -(2 * b) * (F u * S₂ u)) volume :=
    (hFS_int w₂).const_mul _
  have h2a : Integrable (fun u : ℝ => a ^ 2 * (S₁ u * S₁ u)) volume :=
    (hSS_int w₁ w₁).const_mul _
  have h2b : Integrable (fun u : ℝ => 2 * a * b * (S₁ u * S₂ u)) volume :=
    (hSS_int w₁ w₂).const_mul _
  have h2c : Integrable (fun u : ℝ => b ^ 2 * (S₂ u * S₂ u)) volume :=
    (hSS_int w₂ w₂).const_mul _
  rw [hexp_σ,
    integral_add' (integrable_add' (integrable_add' hFF_int h1a) h1b)
      (integrable_add' (integrable_add' h2a h2b) h2c),
    integral_add' (integrable_add' hFF_int h1a) h1b,
    integral_add' hFF_int h1a,
    integral_add' (integrable_add' h2a h2b) h2c,
    integral_add' h2a h2b,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at hnonneg
  simp only [add_div, mul_div_assoc] at hnonneg
  rw [hFF_eq, hFS_eq w₁, hFS_eq w₂, hSS_eq w₁ w₁, hSS_eq w₁ w₂, hSS_eq w₂ w₂] at hnonneg
  linarith

/-- Cota de emparejamiento hiperbólico:
`∫ (g ⋆ g)(t) cosh(α t) dt ≤ (∫ g(x) cosh(α x) dx)²`. -/
theorem pairing_autocorr_cosh_le {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hg_supp : ∀ x, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    (α : ℝ) :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2),
      P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (α * t)) ≤
      (∫ x : ℝ, g x * Real.cosh (α * x)) ^ 2 := by
  let Cch : ℝ := Real.exp (|α| * (1 / 2))
  have hCch_nn : 0 ≤ Cch := (Real.exp_pos _).le
  have hcosh_le_exp : ∀ u : ℝ, Real.cosh u ≤ Real.exp |u| := fun u => by
    rw [Real.cosh_eq]
    have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
    linarith
  have hCch : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |Real.cosh (α * x)| ≤ Cch := by
    intro x hx
    rw [abs_of_pos (Real.cosh_pos _)]
    have habs : |α * x| ≤ |α| * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (abs_nonneg _)
    exact (hcosh_le_exp (α * x)).trans (Real.exp_le_exp.mpr habs)
  have hCsh : ∀ x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), |Real.sinh (α * x)| ≤ Cch := by
    intro x hx
    have hle : |Real.sinh (α * x)| ≤ Real.cosh (α * x) := by
      rw [abs_le]
      have h1 := Real.sinh_sq (α * x)
      have hch := (Real.cosh_pos (α * x)).le
      constructor <;> nlinarith
    have h2 : Real.cosh (α * x) ≤ Cch := by
      have := hCch x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rwa [abs_of_pos (Real.cosh_pos _)] at this
    exact hle.trans h2
  have hg_ch_int : Integrable (fun x => g x * Real.cosh (α * x)) volume := by
    refine (hg_int.const_mul Cch).mono'
      (hg_int.aestronglyMeasurable.mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
    · rw [norm_mul, Real.norm_of_nonneg (hg_nn x), Real.norm_eq_abs, mul_comm Cch]
      exact mul_le_mul_of_nonneg_left
        (hCch x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hg_nn x)
    · rw [hg_supp x hx, zero_mul, norm_zero, mul_zero]
  have hg_sh_int : Integrable (fun x => g x * Real.sinh (α * x)) volume := by
    refine (hg_int.const_mul Cch).mono'
      (hg_int.aestronglyMeasurable.mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
    · rw [norm_mul, Real.norm_of_nonneg (hg_nn x), Real.norm_eq_abs, mul_comm Cch]
      exact mul_le_mul_of_nonneg_left (hCsh x hx) (hg_nn x)
    · rw [hg_supp x hx, zero_mul, norm_zero, mul_zero]
  have hg_neg_int : Integrable (fun y : ℝ => g (-y)) volume := by
    simpa using hg_int.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
  have hbase : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1)) (volume.prod volume) := by
    have hc := hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_neg_int
    have hEq : (fun p : ℝ × ℝ => ((ContinuousLinearMap.mul ℝ ℝ) (g p.2)) (g (-(p.1 - p.2)))) =
        fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1) := by
      funext p
      simp [neg_sub]
    rwa [hEq] at hc
  have hprod_tx : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1) * Real.cosh (α * p.1))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1) * Real.cosh (α * p.1)) (volume.prod volume) :=
      hbase.aestronglyMeasurable.mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ × ℝ => Cch * (g p.2 * g (p.2 - p.1))) (volume.prod volume) :=
      hbase.const_mul Cch
    refine hdom.mono' hm (ae_of_all _ fun p => ?_)
    by_cases h1 : p.2 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
    · by_cases h2 : p.2 - p.1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
      · have hp1 : p.1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
          ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), Real.norm_eq_abs,
          mul_comm Cch]
        exact mul_le_mul_of_nonneg_left (hCch p.1 hp1) (mul_nonneg (hg_nn _) (hg_nn _))
      · rw [hg_supp _ h2, mul_zero, zero_mul, norm_zero, mul_zero]
    · rw [hg_supp _ h1, zero_mul, zero_mul, norm_zero, mul_zero]
  have hlhs_eq :
      (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2),
        P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (α * t)) =
      ∫ t : ℝ, P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (α * t) := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, P12.ParsevalAutoconv.autocorrCont_support_half hg_supp t ht,
        zero_mul]
  rw [hlhs_eq]
  have hstep : (∫ t : ℝ, P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (α * t)) =
      ∫ t : ℝ, ∫ x : ℝ, g x * g (x - t) * Real.cosh (α * t) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [P12.ParsevalAutoconv.autocorrCont_eq, ← integral_mul_const]
  rw [hstep, integral_integral_swap hprod_tx]
  have hsub : (∫ x : ℝ, ∫ t : ℝ, g x * g (x - t) * Real.cosh (α * t)) =
      ∫ x : ℝ, ∫ y : ℝ, g x * g y * Real.cosh (α * (x - y)) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => g x * g (x + u) * Real.cosh (α * (-u))) (-1 : ℝ)
    have h1' : (∫ t : ℝ, g x * g (x - t) * Real.cosh (α * t)) =
        ∫ u : ℝ, g x * g (x + u) * Real.cosh (α * (-u)) := by
      have hrew : (fun t : ℝ => g x * g (x + -1 * t) * Real.cosh (α * -(-1 * t))) =
          fun t : ℝ => g x * g (x - t) * Real.cosh (α * t) := by
        funext t
        have ha : x + -1 * t = x - t := by ring
        have hb : -(-1 * t) = t := by ring
        rw [ha, hb]
      rw [hrew] at h1
      simpa using h1
    have h2 : (∫ y : ℝ, g x * g y * Real.cosh (α * (x - y))) =
        ∫ u : ℝ, g x * g (x + u) * Real.cosh (α * (-u)) := by
      rw [← integral_add_left_eq_self (fun y : ℝ => g x * g y * Real.cosh (α * (x - y))) x]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      have : x - (x + u) = -u := by ring
      rw [this]
    rw [h1', h2]
  rw [hsub]
  have hsplit : (∫ x : ℝ, ∫ y : ℝ, g x * g y * Real.cosh (α * (x - y))) =
      (∫ x : ℝ, g x * Real.cosh (α * x)) ^ 2 - (∫ x : ℝ, g x * Real.sinh (α * x)) ^ 2 := by
    have hexp : ∀ x y : ℝ, g x * g y * Real.cosh (α * (x - y)) =
        (g x * Real.cosh (α * x)) * (g y * Real.cosh (α * y)) -
        (g x * Real.sinh (α * x)) * (g y * Real.sinh (α * y)) := by
      intro x y
      rw [mul_sub, Real.cosh_sub]
      ring
    simp_rw [hexp]
    have h1 : ∀ x : ℝ,
        (∫ y : ℝ, (g x * Real.cosh (α * x)) * (g y * Real.cosh (α * y)) -
          (g x * Real.sinh (α * x)) * (g y * Real.sinh (α * y))) =
        (g x * Real.cosh (α * x)) * (∫ y : ℝ, g y * Real.cosh (α * y)) -
        (g x * Real.sinh (α * x)) * (∫ y : ℝ, g y * Real.sinh (α * y)) := by
      intro x
      rw [integral_sub (hg_ch_int.const_mul _) (hg_sh_int.const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [h1]
    rw [integral_sub (hg_ch_int.mul_const _) (hg_sh_int.mul_const _),
      integral_mul_const, integral_mul_const, sq, sq]
  rw [hsplit]
  nlinarith [sq_nonneg (∫ x : ℝ, g x * Real.sinh (α * x))]

/-- Positividad de Gram para una mezcla finita de tiendas `K = tentMix s w m` con `m_i ≥ 0`. -/
theorem gram_nonneg_tentMix {I : Type*} (s : Finset I) (w m : I → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hm : ∀ i ∈ s, 0 ≤ m i)
    {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_supp : ∀ x, x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4) → g x = 0)
    {N : ℕ} (pts : Fin N → ℝ) (w₁ w₂ : Fin N → ℝ) (a b : ℝ) :
    0 ≤ (∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel (tentMix s w m) x y)
      - 2 * a * (∑ j : Fin N, w₁ j * ∫ x : ℝ, g x * symKernel (tentMix s w m) x (pts j))
      - 2 * b * (∑ j : Fin N, w₂ j * ∫ x : ℝ, g x * symKernel (tentMix s w m) x (pts j))
      + a ^ 2 * (∑ p : Fin N, ∑ q : Fin N,
          w₁ p * w₁ q * symKernel (tentMix s w m) (pts p) (pts q))
      + 2 * a * b * (∑ p : Fin N, ∑ q : Fin N,
          w₁ p * w₂ q * symKernel (tentMix s w m) (pts p) (pts q))
      + b ^ 2 * (∑ p : Fin N, ∑ q : Fin N,
          w₂ p * w₂ q * symKernel (tentMix s w m) (pts p) (pts q)) := by
  have htent_le : ∀ (wi : ℝ) (hwi : 0 < wi) (t : ℝ), tent wi t ≤ 1 / wi := by
    intro wi hwi t
    unfold tent
    have h1 : max 0 (wi - |t|) ≤ wi := max_le hwi.le (by linarith [abs_nonneg t])
    have h2 : max 0 (wi - |t|) / wi ^ 2 ≤ wi / wi ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg wi)
    have h3 : wi / wi ^ 2 = 1 / wi := by field_simp [ne_of_gt hwi]
    linarith
  have hgx_int : ∀ (wi : ℝ) (hwi : 0 < wi) (y : ℝ),
      Integrable (fun x : ℝ => g x * symKernel (tent wi) x y) volume := by
    intro wi hwi y
    refine (hg_int.const_mul (2 / wi)).mono'
      (hg_int.aestronglyMeasurable.mul
        (((tent_continuous wi).comp (continuous_id.sub continuous_const)).add
         ((tent_continuous wi).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ symKernel (tent wi) x y := add_nonneg tent_nonneg tent_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn x) hnn)]
    have hle : symKernel (tent wi) x y ≤ 2 / wi := by
      unfold symKernel
      have h2w : 1 / wi + 1 / wi = 2 / wi := by ring
      linarith [htent_le wi hwi (x - y), htent_le wi hwi (x + y)]
    linarith [mul_le_mul_of_nonneg_left hle (hg_nn x)]
  have h_e_eq : (∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel (tentMix s w m) x y) =
      ∑ i ∈ s, m i * ∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel (tent (w i)) x y := by
    have hinner : ∀ x : ℝ, (∫ y : ℝ, g x * g y * symKernel (tentMix s w m) x y) =
        ∑ i ∈ s, m i * ∫ y : ℝ, g x * g y * symKernel (tent (w i)) x y := by
      intro x
      have hrew : (fun y : ℝ => g x * g y * symKernel (tentMix s w m) x y) =
          fun y => ∑ i ∈ s, m i * (g x * g y * symKernel (tent (w i)) x y) := by
        funext y
        unfold symKernel tentMix
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrew, integral_finset_sum' s _ (fun i hi => by
        have h1 : Integrable (fun y : ℝ => g y * symKernel (tent (w i)) y x) volume :=
          hgx_int (w i) (hw i hi) x
        have h2 : (fun y : ℝ => g x * g y * symKernel (tent (w i)) x y) =
            fun y => g x * (g y * symKernel (tent (w i)) y x) := by
          funext y
          unfold symKernel
          rw [show x - y = -(y - x) by ring, tent_even, add_comm x y]
          ring
        have h3 : Integrable (fun y : ℝ => g x * g y * symKernel (tent (w i)) x y) volume := by
          rw [h2]; exact h1.const_mul (g x)
        exact h3.const_mul (m i))]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    simp_rw [hinner]
    rw [integral_finset_sum' s _ (fun i hi => by
      have hbase_i : Integrable (fun x : ℝ => ∫ y : ℝ, g x * g y * symKernel (tent (w i)) x y)
          volume := by
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × ℝ => g p.1 * g p.2 * symKernel (tent (w i)) p.1 p.2)
            (volume.prod volume) :=
          ((hg_int.aestronglyMeasurable.comp_fst).mul (hg_int.aestronglyMeasurable.comp_snd)).mul
            (((tent_continuous (w i)).comp (continuous_fst.sub continuous_snd)).add
              ((tent_continuous (w i)).comp
                (continuous_fst.add continuous_snd))).aestronglyMeasurable
        have hp_int : Integrable
            (fun p : ℝ × ℝ => g p.1 * g p.2 * symKernel (tent (w i)) p.1 p.2)
            (volume.prod volume) := by
          refine ((hg_int.mul_prod hg_int).const_mul (2 / w i)).mono' hmeas
            (ae_of_all _ fun p => ?_)
          have hnn : 0 ≤ symKernel (tent (w i)) p.1 p.2 := add_nonneg tent_nonneg tent_nonneg
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg_nn _) (hg_nn _)) hnn)]
          have hle : symKernel (tent (w i)) p.1 p.2 ≤ 2 / w i := by
            unfold symKernel
            have h2w : 1 / w i + 1 / w i = 2 / w i := by ring
            linarith [htent_le (w i) (hw i hi) (p.1 - p.2),
              htent_le (w i) (hw i hi) (p.1 + p.2)]
          linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (hg_nn p.1) (hg_nn p.2))]
        exact hp_int.integral_prod_left
      exact hbase_i.const_mul (m i))]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have h_u_eq : ∀ c : Fin N → ℝ,
      (∑ j : Fin N, c j * ∫ x : ℝ, g x * symKernel (tentMix s w m) x (pts j)) =
      ∑ i ∈ s, m i * ∑ j : Fin N, c j * ∫ x : ℝ, g x * symKernel (tent (w i)) x (pts j) := by
    intro c
    have h1 : ∀ j : Fin N, (∫ x : ℝ, g x * symKernel (tentMix s w m) x (pts j)) =
        ∑ i ∈ s, m i * ∫ x : ℝ, g x * symKernel (tent (w i)) x (pts j) := by
      intro j
      have hrew : (fun x : ℝ => g x * symKernel (tentMix s w m) x (pts j)) =
          fun x => ∑ i ∈ s, m i * (g x * symKernel (tent (w i)) x (pts j)) := by
        funext x; unfold symKernel tentMix
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hrew, integral_finset_sum' s _
        (fun i hi => (hgx_int (w i) (hw i hi) (pts j)).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_q_eq : ∀ c d : Fin N → ℝ,
      (∑ p : Fin N, ∑ q : Fin N, c p * d q * symKernel (tentMix s w m) (pts p) (pts q)) =
      ∑ i ∈ s, m i * ∑ p : Fin N, ∑ q : Fin N,
        c p * d q * symKernel (tent (w i)) (pts p) (pts q) := by
    intro c d
    have hrew : ∀ p q : Fin N, c p * d q * symKernel (tentMix s w m) (pts p) (pts q) =
        ∑ i ∈ s, m i * (c p * d q * symKernel (tent (w i)) (pts p) (pts q)) := by
      intro p q; unfold symKernel tentMix
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    simp_rw [hrew]
    trans ∑ p : Fin N, ∑ i ∈ s, ∑ q : Fin N,
        m i * (c p * d q * symKernel (tent (w i)) (pts p) (pts q))
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [h_e_eq, h_u_eq w₁, h_u_eq w₂, h_q_eq w₁ w₁, h_q_eq w₁ w₂, h_q_eq w₂ w₂]
  have hcomb_lin : ∀ (E U₁ U₂ Q₁₁ Q₁₂ Q₂₂ : I → ℝ),
      (∑ i ∈ s, m i * E i) - 2 * a * (∑ i ∈ s, m i * U₁ i) - 2 * b * (∑ i ∈ s, m i * U₂ i)
        + a ^ 2 * (∑ i ∈ s, m i * Q₁₁ i) + 2 * a * b * (∑ i ∈ s, m i * Q₁₂ i)
        + b ^ 2 * (∑ i ∈ s, m i * Q₂₂ i) =
      ∑ i ∈ s, m i * (E i - 2 * a * U₁ i - 2 * b * U₂ i
        + a ^ 2 * Q₁₁ i + 2 * a * b * Q₁₂ i + b ^ 2 * Q₂₂ i) := by
    intro E U₁ U₂ Q₁₁ Q₁₂ Q₂₂
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcomb_lin]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi)
    (gram_nonneg_single_tent (hw i hi) hg_int hg_nn hg_supp pts w₁ w₂ a b)

/-- Emparejamiento simetrizado: `∫∫ g(x) g(y) (K(x-y) + K(x+y)) = ⟨g ⋆ g, K⟩ + ⟨g * g, K⟩`. -/
theorem pairing_symKernel_eq {K g : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_supp : ∀ t, t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → K t = 0)
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) :
    (∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel K x y) =
      (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P12.ParsevalAutoconv.autocorrCont g t * K t) +
      (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P09.Continuo.convCont g g t * K t) := by
  have hK_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖K t‖ ≤ C := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_bound_of_continuousOn
        hK_cont.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · exact (hC t ht).trans (le_max_right _ _)
    · rw [hK_supp t ht, norm_zero]; exact le_max_left _ _
  obtain ⟨CK, hCK_nn, hCK⟩ := hK_bdd
  have hg_neg_int : Integrable (fun y : ℝ => g (-y)) volume := by
    simpa using hg_int.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
  have hconv_base : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1 - p.2)) (volume.prod volume) := by
    have hc := hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_int
    simpa using hc
  have hcorr_base : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1)) (volume.prod volume) := by
    have hc := hg_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_neg_int
    have hEq : (fun p : ℝ × ℝ => ((ContinuousLinearMap.mul ℝ ℝ) (g p.2)) (g (-(p.1 - p.2)))) =
        fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1) := by
      funext p; simp [neg_sub]
    rwa [hEq] at hc
  have hprod_corr : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.2 - p.1) * K p.1)
      (volume.prod volume) := by
    refine (hcorr_base.const_mul CK).mono'
      (hcorr_base.aestronglyMeasurable.mul (hK_cont.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK p.1) (mul_nonneg (hg_nn _) (hg_nn _))
  have hprod_conv : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1 - p.2) * K p.1)
      (volume.prod volume) := by
    refine (hconv_base.const_mul CK).mono'
      (hconv_base.aestronglyMeasurable.mul (hK_cont.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK p.1) (mul_nonneg (hg_nn _) (hg_nn _))
  have h1 : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P12.ParsevalAutoconv.autocorrCont g t * K t) =
      ∫ x : ℝ, ∫ y : ℝ, g x * g y * K (x - y) := by
    have hfull : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2),
        P12.ParsevalAutoconv.autocorrCont g t * K t) =
        ∫ t : ℝ, P12.ParsevalAutoconv.autocorrCont g t * K t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hK_supp t ht, mul_zero]
    rw [hfull]
    have hstep : (∫ t : ℝ, P12.ParsevalAutoconv.autocorrCont g t * K t) =
        ∫ t : ℝ, ∫ x : ℝ, g x * g (x - t) * K t := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only; rw [P12.ParsevalAutoconv.autocorrCont_eq, ← integral_mul_const]
    rw [hstep, integral_integral_swap hprod_corr]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have ha := Measure.integral_comp_mul_left (fun u : ℝ => g x * g (x + u) * K (-u)) (-1 : ℝ)
    have ha' : (∫ t : ℝ, g x * g (x - t) * K t) = ∫ u : ℝ, g x * g (x + u) * K (-u) := by
      have hrew : (fun t : ℝ => g x * g (x + -1 * t) * K (-(-1 * t))) =
          fun t : ℝ => g x * g (x - t) * K t := by
        funext t; rw [show x + -1 * t = x - t by ring, show -(-1 * t) = t by ring]
      rw [hrew] at ha; simpa using ha
    have hb : (∫ y : ℝ, g x * g y * K (x - y)) = ∫ u : ℝ, g x * g (x + u) * K (-u) := by
      rw [← integral_add_left_eq_self (fun y : ℝ => g x * g y * K (x - y)) x]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; rw [show x - (x + u) = -u by ring]
    rw [ha', hb]
  have h2 : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P09.Continuo.convCont g g t * K t) =
      ∫ x : ℝ, ∫ y : ℝ, g x * g y * K (x + y) := by
    have hfull : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P09.Continuo.convCont g g t * K t) =
        ∫ t : ℝ, P09.Continuo.convCont g g t * K t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hK_supp t ht, mul_zero]
    rw [hfull]
    have hstep : (∫ t : ℝ, P09.Continuo.convCont g g t * K t) =
        ∫ t : ℝ, ∫ x : ℝ, g x * g (t - x) * K t := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only; unfold P09.Continuo.convCont; rw [← integral_mul_const]
    rw [hstep, integral_integral_swap hprod_conv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← integral_add_left_eq_self (fun t : ℝ => g x * g (t - x) * K t) x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only; rw [show x + y - x = y by ring]
  rw [h1, h2]
  have hint_xy_sub : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2 * K (p.1 - p.2))
      (volume.prod volume) := by
    refine ((hg_int.mul_prod hg_int).const_mul CK).mono'
      (((hg_int.aestronglyMeasurable.comp_fst).mul (hg_int.aestronglyMeasurable.comp_snd)).mul
        (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK _) (mul_nonneg (hg_nn _) (hg_nn _))
  have hint_xy_add : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2 * K (p.1 + p.2))
      (volume.prod volume) := by
    refine ((hg_int.mul_prod hg_int).const_mul CK).mono'
      (((hg_int.aestronglyMeasurable.comp_fst).mul (hg_int.aestronglyMeasurable.comp_snd)).mul
        (hK_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK _) (mul_nonneg (hg_nn _) (hg_nn _))
  rw [← integral_add' hint_xy_sub.integral_prod_left hint_xy_add.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hsub_y : Integrable (fun y : ℝ => g x * g y * K (x - y)) volume := by
    refine ((hg_int.const_mul (g x)).const_mul CK).mono'
      (((hg_int.const_mul (g x)).aestronglyMeasurable).mul
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn x) (hg_nn y)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK _) (mul_nonneg (hg_nn x) (hg_nn y))
  have hadd_y : Integrable (fun y : ℝ => g x * g y * K (x + y)) volume := by
    refine ((hg_int.const_mul (g x)).const_mul CK).mono'
      (((hg_int.const_mul (g x)).aestronglyMeasurable).mul
        (hK_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hg_nn x) (hg_nn y)), mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK _) (mul_nonneg (hg_nn x) (hg_nn y))
  rw [← integral_add' hsub_y hadd_y]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only; unfold symKernel; ring

/-- Si `K ≥ 0` es continuo en `[-1/2, 1/2]` con `∫_{[-1/2,1/2]} K = 1` y `g * g ≤ᵐ M`,
entonces `∫_{[-1/2, 1/2]} (g * g)(t) K(t) dt ≤ M`. -/
theorem pairing_autoconv_le {K g : ℝ → ℝ} {M : ℝ} (hK_cont : Continuous K)
    (hK_nn : ∀ t, 0 ≤ K t) (hK_mass : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), K t) = 1)
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x)
    (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont g g t ≤ M) :
    (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P09.Continuo.convCont g g t * K t) ≤ M := by
  have hK_int : IntegrableOn K (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    hK_cont.continuousOn.integrableOn_Icc
  have hconv_int : IntegrableOn (P09.Continuo.convCont g g) (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    (P11.integrable_convCont hg_int hg_int).integrableOn
  obtain ⟨CK, hCK⟩ :=
    (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_bound_of_continuousOn
      hK_cont.continuousOn
  have hprod_int : IntegrableOn (fun t => P09.Continuo.convCont g g t * K t)
      (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
    refine (hconv_int.const_mul (max 0 CK)).mono'
      (hconv_int.aestronglyMeasurable.mul hK_int.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    rw [norm_mul, Real.norm_of_nonneg (P11.convCont_nonneg hg_nn hg_nn t), mul_comm (max 0 CK)]
    exact mul_le_mul_of_nonneg_left ((hCK t ht).trans (le_max_right _ _))
      (P11.convCont_nonneg hg_nn hg_nn t)
  have hle : (∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), P09.Continuo.convCont g g t * K t) ≤
      ∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), M * K t := by
    refine setIntegral_mono_ae_restrict hprod_int (hK_int.const_mul M) ?_
    filter_upwards [ae_restrict_of_ae hM] with t ht
    exact mul_le_mul_of_nonneg_right ht (hK_nn t)
  rw [integral_const_mul, hK_mass, mul_one] at hle
  exact hle

private theorem ramp_interp (j : ℤ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    max 0 ((j : ℝ) + t) = (1 - t) * max 0 (j : ℝ) + t * max 0 ((j : ℝ) + 1) := by
  by_cases hj : 0 ≤ j
  · have h : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [max_eq_right (by linarith : 0 ≤ (j : ℝ) + t), max_eq_right h,
      max_eq_right (by linarith : 0 ≤ (j : ℝ) + 1)]
    ring
  · have hi : j ≤ -1 := by omega
    have h : (j : ℝ) ≤ -1 := by exact_mod_cast hi
    rw [max_eq_left (by linarith : (j : ℝ) + t ≤ 0),
      max_eq_left (by linarith : (j : ℝ) ≤ 0),
      max_eq_left (by linarith : (j : ℝ) + 1 ≤ 0)]
    ring

private theorem tent_ramps {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    max 0 (k - |x|) = max 0 (x + k) - 2 * max 0 x + max 0 (x - k) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_right (by linarith : 0 ≤ x + k), max_eq_right hx]
    by_cases h : x ≤ k
    · rw [max_eq_right (by linarith : 0 ≤ k - x), max_eq_left (by linarith : x - k ≤ 0)]; ring
    · rw [max_eq_left (by linarith : k - x ≤ 0), max_eq_right (by linarith : 0 ≤ x - k)]; ring
  · rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_left (by linarith : x ≤ 0),
      max_eq_left (by linarith : x - k ≤ 0)]
    simp only [mul_zero, sub_zero, add_zero, sub_neg_eq_add, add_comm k x]

/-- Un sombrero con quiebres en nudos enteros es afín entre nudos consecutivos. -/
theorem tent_interp (k j : ℤ) (hk : 0 ≤ k) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    max 0 ((k : ℝ) - |(j : ℝ) + t|) =
      (1 - t) * max 0 ((k : ℝ) - |(j : ℝ)|) +
        t * max 0 ((k : ℝ) - |(j : ℝ) + 1|) := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [tent_ramps hk']
  have hp := ramp_interp (j + k) ht₀ ht₁
  have hm := ramp_interp (j - k) ht₀ ht₁
  have hz := ramp_interp j ht₀ ht₁
  push_cast at hp hm
  rw [show (j : ℝ) + t + k = (j : ℝ) + k + t by ring,
    show (j : ℝ) + t - k = (j : ℝ) - k + t by ring, hp, hm, hz,
    show (j : ℝ) + 1 + k = (j : ℝ) + k + 1 by ring,
    show (j : ℝ) + 1 - k = (j : ℝ) - k + 1 by ring]
  ring

/-- La cuerda entre los nudos domina a `cosh` en todo el segmento. -/
theorem cosh_le_secant (x y : ℝ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.cosh ((1 - t) * x + t * y) ≤ (1 - t) * Real.cosh x + t * Real.cosh y := by
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hsum : 1 - t + t = 1 := by ring
  have h₁ := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ht ht₀ hsum
  have h₂ := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ht ht₀ hsum
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1 - t) * -x + t * -y = -((1 - t) * x + t * y) by ring] at h₂
  simp only [Real.cosh_eq]
  linarith [add_le_add h₁ h₂]

/-- Interpolación afín del potencial `∑_j w_j K_sym(x, j/(4P))` en `[k/(4P), (k+1)/(4P)]`. -/
theorem potential_interp_grid {I : Type*} (s : Finset I) (wn : I → ℕ) (m : I → ℝ)
    (P : ℕ) (hP : 0 < P) (w : Fin (P + 1) → ℝ)
    (k : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let grid : ℝ := 4 * (P : ℝ)
    let K := tentMix s (fun i => (wn i : ℝ) / grid) m
    let xk : ℝ := (k : ℝ) / grid
    let xk1 : ℝ := ((k + 1 : ℕ) : ℝ) / grid
    let xt : ℝ := ((k : ℝ) + t) / grid
    (∑ j : Fin (P + 1), w j * symKernel K xt ((j.val : ℝ) / grid)) =
      (1 - t) * (∑ j : Fin (P + 1), w j * symKernel K xk ((j.val : ℝ) / grid)) +
      t * (∑ j : Fin (P + 1), w j * symKernel K xk1 ((j.val : ℝ) / grid)) := by
  intro grid K xk xk1 xt
  have hg_pos : (0 : ℝ) < grid := by positivity
  have htent_seg : ∀ (d : ℕ) (j : ℤ),
      tent ((d : ℝ) / grid) (((j : ℝ) + t) / grid) =
        (1 - t) * tent ((d : ℝ) / grid) ((j : ℝ) / grid) +
        t * tent ((d : ℝ) / grid) (((j : ℝ) + 1) / grid) := by
    intro d j
    unfold tent
    have habs_div : ∀ a : ℝ, |a / grid| = |a| / grid := fun a => by
      rw [abs_div, abs_of_pos hg_pos]
    have hmax_div : ∀ a : ℝ, max 0 ((d : ℝ) / grid - |a| / grid) =
        max 0 ((d : ℝ) - |a|) / grid := fun a => by
      rw [← sub_div]
      by_cases h : 0 ≤ (d : ℝ) - |a|
      · rw [max_eq_right (div_nonneg h hg_pos.le), max_eq_right h]
      · have hle : (d : ℝ) - |a| ≤ 0 := le_of_not_ge h
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hg_pos.le), max_eq_left hle, zero_div]
    simp only [habs_div, hmax_div]
    have hi := tent_interp (d : ℤ) j (Int.natCast_nonneg d) ht₀ ht₁
    simp only [Int.cast_natCast] at hi
    rw [hi]
    ring
  have hsym_seg : ∀ (d : ℕ) (j : ℕ),
      symKernel (tent ((d : ℝ) / grid)) xt ((j : ℝ) / grid) =
        (1 - t) * symKernel (tent ((d : ℝ) / grid)) xk ((j : ℝ) / grid) +
        t * symKernel (tent ((d : ℝ) / grid)) xk1 ((j : ℝ) / grid) := by
    intro d j
    unfold symKernel
    have h1 : xt - (j : ℝ) / grid = (((k : ℤ) - (j : ℤ) : ℤ) + t) / grid := by
      dsimp only [xt]; push_cast; ring
    have h2 : xt + (j : ℝ) / grid = (((k : ℤ) + (j : ℤ) : ℤ) + t) / grid := by
      dsimp only [xt]; push_cast; ring
    have h1a : xk - (j : ℝ) / grid = (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) / grid := by
      dsimp only [xk]; push_cast; ring
    have h1b : xk1 - (j : ℝ) / grid = ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) + 1) / grid := by
      dsimp only [xk1]; push_cast; ring
    have h2a : xk + (j : ℝ) / grid = (((k : ℤ) + (j : ℤ) : ℤ) : ℝ) / grid := by
      dsimp only [xk]; push_cast; ring
    have h2b : xk1 + (j : ℝ) / grid = ((((k : ℤ) + (j : ℤ) : ℤ) : ℝ) + 1) / grid := by
      dsimp only [xk1]; push_cast; ring
    rw [h1, h2, htent_seg d ((k : ℤ) - (j : ℤ)), htent_seg d ((k : ℤ) + (j : ℤ)),
      ← h1a, ← h1b, ← h2a, ← h2b]
    ring
  have hK_seg : ∀ j : ℕ,
      symKernel K xt ((j : ℝ) / grid) =
        (1 - t) * symKernel K xk ((j : ℝ) / grid) +
        t * symKernel K xk1 ((j : ℝ) / grid) := by
    intro j
    have hrew : ∀ x : ℝ, symKernel K x ((j : ℝ) / grid) =
        ∑ i ∈ s, m i * symKernel (tent ((wn i : ℝ) / grid)) x ((j : ℝ) / grid) := by
      intro x; unfold symKernel K tentMix
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hrew xt, hrew xk, hrew xk1]
    simp_rw [hsym_seg]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  simp_rw [hK_seg]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

/-- Dominación en todo `[-1/4, 1/4]` de un potencial de tiendas a partir de sus valores en los
`P + 1` nudos `k / (4P)`, tanto para una constante `m₁` como para `cosh (α x)`. -/
theorem potential_dom_on_quarter {I : Type*} (s : Finset I) (wn : I → ℕ) (m : I → ℝ)
    (P : ℕ) (hP : 0 < P) (w : Fin (P + 1) → ℝ)
    (φ : ℝ → ℝ) (hφ_even : ∀ x, φ (-x) = φ x)
    (hφ_conv : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y)
    (hgrid : ∀ k : Fin (P + 1),
      φ ((k.val : ℝ) / (4 * (P : ℝ))) ≤
        ∑ j : Fin (P + 1), w j * symKernel (tentMix s (fun i => (wn i : ℝ) / (4 * (P : ℝ))) m)
          ((k.val : ℝ) / (4 * (P : ℝ))) ((j.val : ℝ) / (4 * (P : ℝ))))
    {x : ℝ} (hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    φ x ≤ ∑ j : Fin (P + 1), w j * symKernel (tentMix s (fun i => (wn i : ℝ) / (4 * (P : ℝ))) m)
      x ((j.val : ℝ) / (4 * (P : ℝ))) := by
  set grid : ℝ := 4 * (P : ℝ)
  set K := tentMix s (fun i => (wn i : ℝ) / grid) m
  have hg_pos : (0 : ℝ) < grid := by positivity
  -- Reducir a u = |x| ∈ [0, 1/4] usando paridad de φ y de symKernel K
  have hsym_even : ∀ y : ℝ, symKernel K (-x) y = symKernel K x y := by
    intro y; unfold symKernel
    dsimp only [K]
    rw [show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring,
      tentMix_even, tentMix_even, add_comm]
  have hred : ∀ u : ℝ, u ∈ Icc (0 : ℝ) (1 / 4) →
      φ u ≤ ∑ j : Fin (P + 1), w j * symKernel K u ((j.val : ℝ) / grid) := by
    intro u hu
    by_cases htop : u = 1 / 4
    · have hPeq : (P : ℝ) / grid = 1 / 4 := by
        dsimp only [grid]; field_simp [show (P : ℝ) ≠ 0 by positivity]
      rw [htop, ← hPeq]
      exact hgrid ⟨P, Nat.lt_succ_self P⟩
    · have hu_lt : u < 1 / 4 := lt_of_le_of_ne hu.2 htop
      set z : ℝ := grid * u
      have hz0 : 0 ≤ z := mul_nonneg hg_pos.le hu.1
      have hzP : z < (P : ℝ) := by
        dsimp only [z, grid]
        nlinarith [show (0 : ℝ) < (P : ℝ) by positivity]
      set k : ℕ := Nat.floor z
      have hk_lt : k < P := (Nat.floor_lt hz0).2 hzP
      set t : ℝ := z - (k : ℝ)
      have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz0)
      have ht1 : t ≤ 1 := by linarith [Nat.lt_floor_add_one z]
      have hu_eq : u = ((k : ℝ) + t) / grid := by
        dsimp only [t, z]; field_simp [ne_of_gt hg_pos]; ring
      have hconv_arg : ((k : ℝ) + t) / grid =
          (1 - t) * ((k : ℝ) / grid) + t * (((k + 1 : ℕ) : ℝ) / grid) := by
        push_cast; ring
      rw [hu_eq, potential_interp_grid s wn m P hP w k ht0 ht1]
      rw [hconv_arg]
      refine (hφ_conv ((k : ℝ) / grid) (((k + 1 : ℕ) : ℝ) / grid) t ht0 ht1).trans ?_
      have h1 := hgrid ⟨k, Nat.lt_succ_of_lt hk_lt⟩
      have h2 := hgrid ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h2 ht0)
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hred x ⟨hx0, hx.2⟩
  · have hnx : -x ∈ Icc (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith [hx.1]⟩
    have h := hred (-x) hnx
    rw [hφ_even] at h
    have hrhs : (∑ j : Fin (P + 1), w j * symKernel K (-x) ((j.val : ℝ) / grid)) =
        ∑ j : Fin (P + 1), w j * symKernel K x ((j.val : ℝ) / grid) :=
      Finset.sum_congr rfl fun j _ => by rw [hsym_even]
    rwa [hrhs] at h

end P12.NucleoTiendas

end

