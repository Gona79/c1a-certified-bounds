/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P09.Autoconvolucion

/-!
# P09 — Interfaz común de pesos racionales y funciones escalonadas para P10 (`T04`)

Provee las definiciones y lemas consumidos por **P10**:
- `ratWeight`, `ratWeight_isPMF`: pesos racionales `b_i / D` en el símplex.
- `intAutoconv`, `autoconv_ratWeight_eq`: reducción exacta a convolución entera.
- `peak_bound_of_int_cert`: certificado entero `q * N * intAutoconv b k ≤ p * D^2`
  implica cota `N * autoconv ≤ p / q` para todo `k`.
- `stepFn`, `stepFn_nonneg`, `stepFn_eq_zero_of_lt_zero`, `stepFn_eq_zero_of_one_le`,
  `integral_stepFn`: función escalonada $f_N$ en $[0, 1)$ y su masa integral exacta.
-/

@[expose] public section

namespace P09.InterfazP10

/-- Pesos racionales normalizados `a_i = b_i / D` a partir de numeradores naturales. -/
def ratWeight {N : ℕ} (b : Fin N → ℕ) (D : ℕ) (i : Fin N) : ℚ :=
  (b i : ℚ) / (D : ℚ)

/-- Autoconvolución entera exacta de numeradores `b : Fin N → ℕ`. -/
def intAutoconv {N : ℕ} (b : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    (if hj : j < N then b ⟨j, hj⟩ else 0) *
    (if hkj : k - j < N then b ⟨k - j, hkj⟩ else 0)

/-- Si `D > 0` y `∑ b_i = D`, entonces `ratWeight b D` es una PMF válida (`IsPMF`). -/
theorem ratWeight_isPMF {N : ℕ} (b : Fin N → ℕ) (D : ℕ)
    (hD : 0 < D) (hsum : ∑ i : Fin N, b i = D) :
    P05.IsPMF (ratWeight b D) := by
  constructor
  · intro i
    unfold ratWeight
    positivity
  · unfold P05.mass ratWeight
    rw [← Finset.sum_div]
    have hcast : (∑ i : Fin N, (b i : ℚ)) = (D : ℚ) := by
      exact_mod_cast hsum
    have hDne : (D : ℚ) ≠ 0 := by positivity
    rw [hcast, div_self hDne]

/-- Identidad de escalado entero:
`autoconv (extZero (ratWeight b D)) k = (intAutoconv b k : ℚ) / (D : ℚ)^2`. -/
theorem autoconv_ratWeight_eq {N : ℕ} (b : Fin N → ℕ) (D : ℕ) (k : ℕ) :
    P09.autoconv (P05.extZero (ratWeight b D)) k =
      (intAutoconv b k : ℚ) / ((D : ℚ) ^ 2) := by
  unfold P09.autoconv P04.conv P05.extZero ratWeight intAutoconv
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- **Puente de certificación entera hacia P10:** si `q * N * intAutoconv b k ≤ p * D^2`
para todo `k < 2N - 1` (`N ≥ 1`, `D > 0`, `q > 0`), entonces
`N * autoconv (extZero (ratWeight b D)) k ≤ p / q` para todo `k : ℕ`. -/
theorem peak_bound_of_int_cert {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → ℕ) (D p q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hcert : ∀ k, k < 2 * N - 1 → q * N * intAutoconv b k ≤ p * D ^ 2) (k : ℕ) :
    (N : ℚ) * P09.autoconv (P05.extZero (ratWeight b D)) k ≤ (p : ℚ) / (q : ℚ) := by
  by_cases hk : k < 2 * N - 1
  · rw [autoconv_ratWeight_eq]
    have hD2 : (0 : ℚ) < (D : ℚ) ^ 2 := by positivity
    have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
    have hq_nat : ((q * N * intAutoconv b k : ℕ) : ℚ) ≤ ((p * D ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hcert k hk
    push_cast at hq_nat
    rw [mul_div_assoc', div_le_div_iff₀ hD2 hqpos]
    linarith
  · have hzero : P09.autoconv (P05.extZero (ratWeight b D)) k = 0 :=
      P09.autoconv_eq_zero_of_support (P05.extZero (ratWeight b D))
        (fun _ hj => P05.extZero_eq_zero _ hj) hN k (by omega)
    rw [hzero, mul_zero]
    positivity

/-- Caso control de P10 (`b = [1, 2]`, `D = 3`, `N = 2`): el pico discreto reescalado
queda certificado por `8 / 9` en todos los índices. -/
theorem control_peak_1_2_D3 (k : ℕ) :
    let b : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 2
    (2 : ℚ) * P09.autoconv (P05.extZero (ratWeight b 3)) k ≤ 8 / 9 := by
  dsimp only
  have hcert :
      ∀ j, j < 2 * 2 - 1 →
        9 * 2 * intAutoconv (fun i : Fin 2 => if i.val = 0 then 1 else 2) j ≤ 8 * 3 ^ 2 := by
    intro j hj
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl <;>
      simp [intAutoconv, Finset.sum_range_succ]
  simpa using peak_bound_of_int_cert (N := 2) (by decide)
    (fun i : Fin 2 => if i.val = 0 then 1 else 2) 3 8 9 (by decide) (by decide) hcert k

/-- Función escalonada asociada a pesos `a : Fin N → ℝ` sobre `[0, 1)`:
`f_N(x) = ∑ i, N * a_i * 1_{[i/N, (i+1)/N)}(x)`. -/
noncomputable def stepFn {N : ℕ} (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N,
    ((N : ℝ) * a i) *
      Set.indicator (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
        (fun _ => (1 : ℝ)) x

/-- No negatividad puntual de `stepFn` para pesos no negativos. -/
theorem stepFn_nonneg {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (x : ℝ) :
    0 ≤ stepFn a x := by
  unfold stepFn
  apply Finset.sum_nonneg
  intro i _
  have h1 : 0 ≤ (N : ℝ) * a i := mul_nonneg (Nat.cast_nonneg N) (ha i)
  have h2 :
      0 ≤ Set.indicator
        (Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)))
        (fun _ => (1 : ℝ)) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  exact mul_nonneg h1 h2

/-- `stepFn` se anula para todo `x < 0`. -/
theorem stepFn_eq_zero_of_lt_zero {N : ℕ} (a : Fin N → ℝ) {x : ℝ} (hx : x < 0) :
    stepFn a x = 0 := by
  unfold stepFn
  apply Finset.sum_eq_zero
  intro i _
  have hnot : x ∉ Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)) := by
    intro hmem
    have h0 : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
    linarith [hmem.1]
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- `stepFn` se anula para todo `x ≥ 1` (cuando `N ≥ 1`). -/
theorem stepFn_eq_zero_of_one_le {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ)
    {x : ℝ} (hx : 1 ≤ x) :
    stepFn a x = 0 := by
  unfold stepFn
  apply Finset.sum_eq_zero
  intro i _
  have hnot : x ∉ Set.Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ)) := by
    intro hmem
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hle : ((i.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith [hmem.2]
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma intervalIntegrable_indicator_Ico (u v a b : ℝ) :
    IntervalIntegrable
      (Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ))) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff] at hc ⊢
  exact hc.indicator measurableSet_Ico

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (a b : ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, F i x) MeasureTheory.volume a b ∧
    ∫ x in a..b, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x in a..b, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, by simp [intervalIntegral.integral_zero]⟩
  | @insert k s hks ih =>
    have hk : IntervalIntegrable (F k) MeasureTheory.volume a b :=
      hF k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume a b :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ⟨hsum_int, hsum_eq⟩ := ih hs
    have hrew :
        (fun x => ∑ i ∈ insert k s, F i x) = fun x => F k x + ∑ i ∈ s, F i x := by
      funext x
      exact Finset.sum_insert hks
    refine ⟨?_, ?_⟩
    · rw [hrew]
      exact hk.add hsum_int
    · rw [hrew, intervalIntegral.integral_add hk hsum_int, hsum_eq, Finset.sum_insert hks]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (a b : ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x in a..b, F i x :=
  (intervalIntegral_finset_sum_aux s F a b hF).2

private lemma intervalIntegral_indicator_Ico_sub {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x = v - u := by
  have h12 :
      (∫ x in (0 : ℝ)..u, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x) +
      (∫ x in u..v, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x) =
      ∫ x in (0 : ℝ)..v, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_indicator_Ico u v 0 u)
      (intervalIntegrable_indicator_Ico u v u v)
  have h123 :
      (∫ x in (0 : ℝ)..v, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x) +
      (∫ x in v..1, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x) =
      ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_indicator_Ico u v 0 v)
      (intervalIntegrable_indicator_Ico u v v 1)
  have hleft :
      ∫ x in (0 : ℝ)..u, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x = 0 := by
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ u := by
      rw [MeasureTheory.ae_iff]; simp
    have hcongr :
        ∫ x in (0 : ℝ)..u, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x =
          ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hne] with x hxne hx
      rw [Set.uIoc_of_le hu] at hx
      have hnot : x ∉ Set.Ico u v := by
        intro hm; exact lt_irrefl u (lt_of_le_of_lt hm.1 (lt_of_le_of_ne hx.2 hxne))
      simp [hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid :
      ∫ x in u..v, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x = v - u := by
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ≠ v := by
      rw [MeasureTheory.ae_iff]; simp
    have hcongr :
        ∫ x in u..v, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x =
          ∫ _ in u..v, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hne] with x hxne hx
      rw [Set.uIoc_of_le huv] at hx
      have hmem : x ∈ Set.Ico u v := ⟨le_of_lt hx.1, lt_of_le_of_ne hx.2 hxne⟩
      simp [hmem]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hright :
      ∫ x in v..1, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x = 0 := by
    have hcongr :
        ∫ x in v..1, Set.indicator (Set.Ico u v) (fun _ => (1 : ℝ)) x =
          ∫ _ in v..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le hv] at hx
      have hnot : x ∉ Set.Ico u v := by
        intro hm; exact lt_irrefl v (lt_trans hx.1 hm.2)
      simp [hnot]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [← h123, ← h12, hleft, hmid, hright]
  ring

/-- **Puente continuo hacia P10 (`T04`):** Para `N ≥ 1`, la integral en `[0, 1]`
de la función escalonada `stepFn a` es exactamente `∑ i, a i`. -/
theorem integral_stepFn {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) :
    ∫ x in (0 : ℝ)..1, stepFn a x = ∑ i : Fin N, a i := by
  unfold stepFn
  rw [intervalIntegral_finset_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hu : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
    have huv : (i.val : ℝ) / (N : ℝ) ≤ ((i.val : ℝ) + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      linarith
    have hv : ((i.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    rw [intervalIntegral_indicator_Ico_sub hu huv hv]
    field_simp [hNne]
    ring
  · intro i _
    exact (intervalIntegrable_indicator_Ico _ _ 0 1).const_mul ((N : ℝ) * a i)

end P09.InterfazP10

end
