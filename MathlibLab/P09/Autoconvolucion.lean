/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibLab.P04.ConvolucionDiscreta
public import MathlibLab.P05.ProbabilidadDiscreta

/-!
# P09 — Autoconvolución discreta, simetría y separación de autocorrelación (F01–F04)

Reutiliza `P04.conv` y `P05.extZero`/`P05.IsPMF` sin duplicar pruebas:
- **F01–F03:** identidad cuadrática, escalado, identidad `impulse`, entrada cero,
  positividad y suma de coeficientes igual al cuadrado de la suma.
- **F04:** soporte en suma de soportes, simetría respecto de la suma de centros
  (`conv_symm`, `autoconv_symm`) y simetría universal de `autocorrFin`.
- Controles exactos: `[1/3, 2/3]` (`autoconv ≠ autocorr`) y pesos con signo `[1, -1]`.
-/

@[expose] public section

namespace P09

/-- Autoconvolución discreta causal de una sucesión racional sobre `ℕ`. -/
def autoconv (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  P04.conv f f k

/-- Inversión de índices en un vector finito `Fin N → ℚ`. -/
def revFin {N : ℕ} (a : Fin N → ℚ) (i : Fin N) : ℚ :=
  a ⟨N - 1 - i.val, by omega⟩

/-- Autocorrelación lineal finita `a * rev(a)` en índices `0..2N-2`. -/
def autocorrFin {N : ℕ} (a : Fin N → ℚ) (k : ℕ) : ℚ :=
  P04.conv (P05.extZero a) (P05.extZero (revFin a)) k

/-- Soporte `< m` y simetría respecto del centro `(m - 1) / 2`. -/
def IsSymmetric (m : ℕ) (f : ℕ → ℚ) : Prop :=
  (∀ j, m ≤ j → f j = 0) ∧ ∀ i, i < m → f (m - 1 - i) = f i

/-- **P09-F01:** Homogeneidad cuadrática `autoconv (c • f) = c² • autoconv f`. -/
theorem autoconv_smul (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    autoconv (fun j => c * f j) k = c ^ 2 * autoconv f k := by
  unfold autoconv
  rw [P04.conv_smul_left, P04.conv_smul_right]
  ring

/-- **P09-F01:** Identidad cuadrática para la suma de dos sucesiones. -/
theorem autoconv_add (f g : ℕ → ℚ) (k : ℕ) :
    autoconv (fun j => f j + g j) k =
      autoconv f k + 2 * P04.conv f g k + autoconv g k := by
  unfold autoconv
  rw [P04.conv_add_left, P04.conv_add_right, P04.conv_add_right, P04.conv_comm g f]
  ring

/-- **P09-F02:** Autoconvolución del impulso unitario. -/
theorem autoconv_impulse (k : ℕ) :
    autoconv P04.impulse k = P04.impulse k :=
  P04.conv_impulse_left P04.impulse k

/-- **P09-F02 (control):** La autoconvolución de la sucesión nula es idénticamente nula. -/
theorem autoconv_zero (k : ℕ) :
    autoconv (fun _ => 0) k = 0 := by
  unfold autoconv P04.conv
  simp

/-- **P09-F02:** Positividad de la autoconvolución para entradas no negativas. -/
theorem autoconv_nonneg (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j) (k : ℕ) :
    0 ≤ autoconv f k :=
  P04.conv_nonneg f f hf hf k

/-- **P09-F04 (soporte):** Para soporte `< m` (`m ≥ 1`), `autoconv f k = 0` si `2m - 1 ≤ k`. -/
theorem autoconv_eq_zero_of_support {m : ℕ} (f : ℕ → ℚ)
    (hf : ∀ j, m ≤ j → f j = 0) (hm : 1 ≤ m) (k : ℕ) (hk : 2 * m - 1 ≤ k) :
    autoconv f k = 0 := by
  have hk' : m + m - 1 ≤ k := by omega
  exact P04.conv_eq_zero_of_support f f hf hf k hk' hm hm

/-- **P09-F03:** La suma total de la autoconvolución iguala el cuadrado de la suma. -/
theorem autoconv_sum_eq_sq {m : ℕ} (f : ℕ → ℚ)
    (hf : ∀ j, m ≤ j → f j = 0) :
    ∑ k ∈ Finset.range (2 * m), autoconv f k = (∑ i ∈ Finset.range m, f i) ^ 2 := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m, sq]
  exact P04.conv_sum_eq_mul_sum f f hf hf

/-- **P09-F03 (soporte exacto `2N - 1`):** Para una PMF sobre `Fin N` (`N ≥ 1`),
la suma sobre los `2N - 1` índices de soporte vale `1`. -/
theorem autoconv_pmf_sum_one {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℚ)
    (ha : P05.IsPMF a) :
    ∑ k ∈ Finset.range (2 * N - 1), autoconv (P05.extZero a) k = 1 := by
  have hsplit : 2 * N = (2 * N - 1) + 1 := by omega
  have hfull := autoconv_sum_eq_sq (P05.extZero a) (fun _ hj => P05.extZero_eq_zero a hj)
  rw [P05.sum_extZero_range, ha.2, one_pow, hsplit, Finset.sum_range_succ] at hfull
  have hlast : autoconv (P05.extZero a) (2 * N - 1) = 0 :=
    autoconv_eq_zero_of_support (P05.extZero a)
      (fun _ hj => P05.extZero_eq_zero a hj) hN (2 * N - 1) le_rfl
  rw [hlast, add_zero] at hfull
  exact hfull

private lemma conv_eq_sum_filter {m n : ℕ} (f g : ℕ → ℚ)
    (hf : ∀ j, m ≤ j → f j = 0) (hg : ∀ j, n ≤ j → g j = 0) (k : ℕ) :
    P04.conv f g k =
      ∑ i ∈ (Finset.range m).filter (fun i => i ≤ k ∧ k - i < n), f i * g (k - i) := by
  unfold P04.conv
  have h1 :
      (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i < m ∧ k - i < n),
          f i * g (k - i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    simp only [Finset.mem_filter, hi, true_and, not_and_or, not_lt] at hnot
    rcases hnot with him | hkin
    · rw [hf i him, zero_mul]
    · rw [hg (k - i) hkin, mul_zero]
  rw [h1]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **P09-F04 (simetría de convolución):** Si `f` es simétrica en `[0, m-1]` y `g` en `[0, n-1]`,
entonces `f * g` es simétrica respecto de la suma de centros `(m + n - 2) / 2`. -/
theorem conv_symm {m n : ℕ} (f g : ℕ → ℚ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : IsSymmetric m f) (hg : IsSymmetric n g) :
    IsSymmetric (m + n - 1) (P04.conv f g) := by
  refine ⟨fun k hk => P04.conv_eq_zero_of_support f g hf.1 hg.1 k hk hm hn, ?_⟩
  intro k hk
  have hk' : m + n - 1 - 1 - k = m + n - 2 - k := by omega
  rw [hk', conv_eq_sum_filter f g hf.1 hg.1 (m + n - 2 - k),
      conv_eq_sum_filter f g hf.1 hg.1 k]
  refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i1 hi1 i2 hi2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨m - 1 - j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hidx : m + n - 2 - k - i = n - 1 - (k - (m - 1 - i)) := by omega
    have hlt2 : k - (m - 1 - i) < n := by omega
    rw [hidx, hf.2 i hi.1, hg.2 (k - (m - 1 - i)) hlt2]

/-- **P09-F04 (simetría de autoconvolución):** Una entrada simétrica en `[0, m-1]`
produce una autoconvolución simétrica en `[0, 2m-2]`. -/
theorem autoconv_symm {m : ℕ} (f : ℕ → ℚ) (hm : 1 ≤ m) (hf : IsSymmetric m f) :
    IsSymmetric (2 * m - 1) (autoconv f) := by
  have h2m : 2 * m - 1 = m + m - 1 := by omega
  rw [h2m]
  exact conv_symm f f hm hm hf hf

/-- **P09-F04 (simetría universal de la autocorrelación):** Para cualquier `a : Fin N → ℚ`
(`N ≥ 1`), `autocorrFin a` es siempre simétrica en `[0, 2N-2]`. -/
theorem autocorrFin_symm {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℚ) :
    IsSymmetric (2 * N - 1) (autocorrFin a) := by
  have hfa : ∀ j, N ≤ j → P05.extZero a j = 0 := fun _ hj => P05.extZero_eq_zero a hj
  have hfb : ∀ j, N ≤ j → P05.extZero (revFin a) j = 0 :=
    fun _ hj => P05.extZero_eq_zero (revFin a) hj
  refine ⟨fun k hk => P04.conv_eq_zero_of_support _ _ hfa hfb k (by omega) hN hN, ?_⟩
  intro k hk
  have hk' : 2 * N - 1 - 1 - k = 2 * N - 2 - k := by omega
  unfold autocorrFin
  rw [hk', conv_eq_sum_filter _ _ hfa hfb (2 * N - 2 - k),
      conv_eq_sum_filter _ _ hfa hfb k]
  refine Finset.sum_bij (fun i _ => N - 1 - (2 * N - 2 - k - i)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i1 hi1 i2 hi2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨N - 1 - (k - j), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hiN : i < N := hi.1
    have h1 : 2 * N - 2 - k - i < N := hi.2.2
    have h2 : N - 1 - (2 * N - 2 - k - i) < N := by omega
    have h3 : k - (N - 1 - (2 * N - 2 - k - i)) < N := by omega
    unfold P05.extZero revFin
    simp only [hiN, h1, h2, h3, dite_true]
    have heq1 : N - 1 - (k - (N - 1 - (2 * N - 2 - k - i))) = i := by omega
    have hfin : (⟨N - 1 - (k - (N - 1 - (2 * N - 2 - k - i))), by omega⟩ : Fin N) =
        ⟨i, hiN⟩ := Fin.ext heq1
    rw [hfin, mul_comm]

/-- Caso control del protocolo: `a = [1/3, 2/3]`. -/
def seq13_23 : Fin 2 → ℚ :=
  fun i => if i.val = 0 then 1 / 3 else 2 / 3

/-- **Control exacto:** `[1/3, 2/3] * [1/3, 2/3] = [1/9, 4/9, 4/9]` (y `0` en `k = 3`). -/
theorem control_13_23_autoconv :
    autoconv (P05.extZero seq13_23) 0 = 1 / 9 ∧
    autoconv (P05.extZero seq13_23) 1 = 4 / 9 ∧
    autoconv (P05.extZero seq13_23) 2 = 4 / 9 ∧
    autoconv (P05.extZero seq13_23) 3 = 0 := by
  unfold autoconv P04.conv P05.extZero seq13_23
  norm_num [Finset.sum_range_succ]

/-- **Control exacto:** la autocorrelación de `[1/3, 2/3]` es `[2/9, 5/9, 2/9]`. -/
theorem control_13_23_autocorr :
    autocorrFin seq13_23 0 = 2 / 9 ∧
    autocorrFin seq13_23 1 = 5 / 9 ∧
    autocorrFin seq13_23 2 = 2 / 9 ∧
    autocorrFin seq13_23 3 = 0 := by
  unfold autocorrFin P04.conv P05.extZero revFin seq13_23
  norm_num [Finset.sum_range_succ]

/-- **Control negativo:** autoconvolución y autocorrelación no son la misma operación. -/
theorem autoconv_ne_autocorr :
    autoconv (P05.extZero seq13_23) 0 ≠ autocorrFin seq13_23 0 := by
  rw [control_13_23_autoconv.1, control_13_23_autocorr.1]
  norm_num

/-- Sucesión con signo `[1, -1]` extendida por cero. -/
def seqSigned : ℕ → ℚ
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- **Control negativo:** sin hipótesis de no negatividad, la autoconvolución puede ser
negativa (`([1, -1] * [1, -1])[1] = -2 < 0`). -/
theorem signed_weights_not_nonneg :
    autoconv seqSigned 1 = -2 ∧ autoconv seqSigned 1 < 0 := by
  have h : autoconv seqSigned 1 = -2 := by
    unfold autoconv P04.conv
    norm_num [Finset.sum_range_succ, seqSigned]
  exact ⟨h, by rw [h]; norm_num⟩

end P09

end
