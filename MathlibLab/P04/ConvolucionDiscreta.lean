/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# P04 — Estructura algebraica de la convolución discreta finita (F01–F09)

Biblioteca base reutilizable (cero `sorry`) para **P05**, **P06**, **P10** y **P13**:
- `P04.conv`, `P04.impulse`
- `conv_zero_index` (**F01**), `conv_nonneg` (**F02**)
- `conv_impulse_left` / `conv_impulse_right` (**F03**)
- `conv_add_left`, `conv_add_right`, `conv_smul_left`, `conv_smul_right` (**F04**)
- `conv_comm` (**F05**), `conv_eq_zero_of_support` (**F06**)
- `conv_sum_eq_mul_sum` (**F07**), `conv_assoc` (**F08**), `abs_conv_le` (**F09**)
- Control negativo `not_conv_impulse_zero` (§9).
-/

@[expose] public section

namespace P04

/-- Convolución discreta causal de secuencias racionales sobre `ℕ`. -/
def conv (f g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), f j * g (k - j)

/-- Impulso unitario discreto `δ[0] = 1`, `δ[k] = 0` para `k ≠ 0`. -/
def impulse (k : ℕ) : ℚ :=
  if k = 0 then 1 else 0

/-- **P04-F01:** Muestra en índice cero: `conv f g 0 = f 0 * g 0`. -/
theorem conv_zero_index (f g : ℕ → ℚ) :
    conv f g 0 = f 0 * g 0 := by
  simp [conv]

/-- **P04-F02:** No negatividad de la convolución de secuencias no negativas. -/
theorem conv_nonneg (f g : ℕ → ℚ)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (k : ℕ) :
    0 ≤ conv f g k := by
  unfold conv
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (hg (k - j))

/-- **P04-F05:** Conmutatividad de la convolución causal discreta. -/
theorem conv_comm (f g : ℕ → ℚ) (k : ℕ) :
    conv f g k = conv g f k := by
  unfold conv
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 h
    simp only [Finset.mem_range] at hj1 hj2
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    have h1 : k - (k - j) = j := by omega
    rw [h1, mul_comm]

/-- **P04-F03 (izquierda):** `impulse` es identidad izquierda de `conv`. -/
theorem conv_impulse_left (f : ℕ → ℚ) (k : ℕ) :
    conv impulse f k = f k := by
  unfold conv impulse
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [hj0]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))

/-- **P04-F03 (derecha):** `impulse` es identidad derecha de `conv`. -/
theorem conv_impulse_right (f : ℕ → ℚ) (k : ℕ) :
    conv f impulse k = f k := by
  rw [conv_comm, conv_impulse_left]

/-- **P04-F04:** Aditividad izquierda. -/
theorem conv_add_left (f1 f2 g : ℕ → ℚ) (k : ℕ) :
    conv (fun j => f1 j + f2 j) g k = conv f1 g k + conv f2 g k := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **P04-F04:** Aditividad derecha. -/
theorem conv_add_right (f g1 g2 : ℕ → ℚ) (k : ℕ) :
    conv f (fun j => g1 j + g2 j) k = conv f g1 k + conv f g2 k := by
  rw [conv_comm, conv_add_left, conv_comm, conv_comm g2 f]

/-- **P04-F04:** Homogeneidad escalar izquierda. -/
theorem conv_smul_left (c : ℚ) (f g : ℕ → ℚ) (k : ℕ) :
    conv (fun j => c * f j) g k = c * conv f g k := by
  unfold conv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **P04-F04:** Homogeneidad escalar derecha. -/
theorem conv_smul_right (c : ℚ) (f g : ℕ → ℚ) (k : ℕ) :
    conv f (fun j => c * g j) k = c * conv f g k := by
  rw [conv_comm, conv_smul_left, conv_comm]

/-- **P04-F06:** Soporte acotado: si `f` se anula desde `m` y `g` desde `n`,
entonces `conv f g k = 0` para todo `k ≥ m + n` (y para `m, n ≥ 1`, si `k ≥ m + n - 1`). -/
theorem conv_eq_zero_of_support {m n : ℕ} (f g : ℕ → ℚ)
    (hf : ∀ j, m ≤ j → f j = 0) (hg : ∀ j, n ≤ j → g j = 0)
    (k : ℕ) (hk : m + n - 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    conv f g k = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : m ≤ j
  · rw [hf j hj, zero_mul]
  · have hkj : n ≤ k - j := by omega
    rw [hg (k - j) hkj, mul_zero]

private lemma sum_range_le_ite (F : ℕ → ℚ) {m k : ℕ} (h : m ≤ k) :
    ∑ j ∈ Finset.range (m + 1), F j =
      ∑ j ∈ Finset.range (k + 1), if j ≤ m then F j else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma sum_ite_ge_shift (F : ℕ → ℚ) {a k : ℕ} (ha : a ≤ k) :
    (∑ i ∈ Finset.range (k + 1), if a ≤ i then F i else 0) =
      ∑ b ∈ Finset.range (k - a + 1), F (a + b) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun b _ => a + b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    omega
  · intro b1 _ b2 _ h
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i - a, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro _ _
    rfl

private lemma sum_range_trunc (F : ℕ → ℚ) {m N : ℕ} (hm : m ≤ N)
    (hzero : ∀ j, m ≤ j → F j = 0) :
    ∑ j ∈ Finset.range N, F j = ∑ j ∈ Finset.range m, F j := by
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro j hj hjnot
  have hge : m ≤ j := by
    simp only [Finset.mem_range] at hjnot
    omega
  exact hzero j hge

/-- **P04-F08:** Asociatividad de la convolución discreta causal. -/
theorem conv_assoc (f g h : ℕ → ℚ) (k : ℕ) :
    conv (conv f g) h k = conv f (conv g h) k := by
  have hlhs :
      conv (conv f g) h k =
        ∑ i ∈ Finset.range (k + 1),
          ∑ a ∈ Finset.range (k + 1),
            if a ≤ i then f a * g (i - a) * h (k - i) else 0 := by
    unfold conv
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.sum_mul, sum_range_le_ite (fun a => f a * g (i - a) * h (k - i)) hik]
  rw [hlhs, Finset.sum_comm]
  unfold conv
  apply Finset.sum_congr rfl
  intro a ha
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [sum_ite_ge_shift (fun i => f a * g (i - a) * h (k - i)) hak, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h1 : a + b - a = b := by omega
  have h2 : k - (a + b) = k - a - b := by omega
  rw [h1, h2]
  ring

/-- **P04-F07:** Producto de sumas finitas: para soportes acotados `< m` y `< n`,
`∑ k ∈ range (m + n), conv f g k = (∑ i ∈ range m, f i) * (∑ j ∈ range n, g j)`. -/
theorem conv_sum_eq_mul_sum {m n : ℕ} (f g : ℕ → ℚ)
    (hf : ∀ j, m ≤ j → f j = 0) (hg : ∀ j, n ≤ j → g j = 0) :
    ∑ k ∈ Finset.range (m + n), conv f g k =
      (∑ i ∈ Finset.range m, f i) * (∑ j ∈ Finset.range n, g j) := by
  cases hmn : m + n with
  | zero =>
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm0; subst hn0; simp
  | succ N =>
    have hlhs :
        ∑ k ∈ Finset.range (N + 1), conv f g k =
          ∑ k ∈ Finset.range (N + 1),
            ∑ i ∈ Finset.range (N + 1),
              if i ≤ k then f i * g (k - i) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact sum_range_le_ite (fun i => f i * g (k - i)) hkN
    rw [hlhs, Finset.sum_comm]
    have htrunc_outer :
        (∑ i ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range (N + 1), if i ≤ k then f i * g (k - i) else 0) =
          ∑ i ∈ Finset.range m,
            ∑ k ∈ Finset.range (N + 1), if i ≤ k then f i * g (k - i) else 0 := by
      apply sum_range_trunc _ (by omega)
      intro i hi
      apply Finset.sum_eq_zero
      intro k _
      split_ifs <;> simp [hf i hi]
    rw [htrunc_outer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hiN : i ≤ N := by omega
    rw [sum_ite_ge_shift (fun k => f i * g (k - i)) hiN]
    have hsub :
        (∑ b ∈ Finset.range (N - i + 1), f i * g (i + b - i)) =
          ∑ b ∈ Finset.range (N - i + 1), f i * g b := by
      apply Finset.sum_congr rfl
      intro b _
      have hb : i + b - i = b := by omega
      rw [hb]
    rw [hsub]
    have htrunc_inner :
        (∑ b ∈ Finset.range (N - i + 1), f i * g b) =
          ∑ b ∈ Finset.range n, f i * g b := by
      apply sum_range_trunc _ (by omega)
      intro b hb
      simp [hg b hb]
    rw [htrunc_inner, ← Finset.mul_sum]

/-- **P04-F09:** Cota de amplitud en términos de la norma de entrada `M` y la
suma absoluta del núcleo: `|conv h u k| ≤ M * ∑ j ∈ range (k + 1), |h j|`. -/
theorem abs_conv_le (h u : ℕ → ℚ) (M : ℚ) (k : ℕ)
    (hu : ∀ j, j ≤ k → |u j| ≤ M) :
    |conv h u k| ≤ M * ∑ j ∈ Finset.range (k + 1), |h j| := by
  unfold conv
  calc
    |∑ j ∈ Finset.range (k + 1), h j * u (k - j)|
      ≤ ∑ j ∈ Finset.range (k + 1), |h j * u (k - j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (k + 1), |h j| * |u (k - j)| := by
          apply Finset.sum_congr rfl
          intro j _
          exact abs_mul _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), |h j| * M := by
          apply Finset.sum_le_sum
          intro j hj
          have hkj : k - j ≤ k := Nat.sub_le k j
          exact mul_le_mul_of_nonneg_left (hu (k - j) hkj) (abs_nonneg _)
    _ = M * ∑ j ∈ Finset.range (k + 1), |h j| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- **Control negativo formalizado (§9):** el enunciado falso `∀ f k, conv f impulse k = 0`
queda refutado con `f = impulse` y `k = 0`. -/
theorem not_conv_impulse_zero : ¬ (∀ f : ℕ → ℚ, ∀ k : ℕ, conv f impulse k = 0) := by
  intro h
  have h0 := h impulse 0
  rw [conv_impulse_right] at h0
  norm_num [impulse] at h0

end P04

end
