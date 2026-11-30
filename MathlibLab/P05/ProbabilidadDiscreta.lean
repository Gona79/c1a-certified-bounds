/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibLab.P04.ConvolucionDiscreta

/-!
# P05 — Masas de probabilidad discretas y momentos bajo convolución (F01–F06)

Reutiliza `P04.conv`, `P04.conv_nonneg` y `P04.conv_sum_eq_mul_sum` sin duplicar pruebas:
- `joint_mass` (**F01**), `joint_nonneg` (**F02**)
- `convPMF_eq_diag_sum`, `sum_convPMF_mul` (**F03**)
- `convPMF_isPMF` (**F04**)
- `expect_conv` (**F05**)
- `secondMoment_conv`, `variance_conv` (**F06**)
-/

@[expose] public section

namespace P05

/-- Masa total de una función de soporte finito `Fin n → ℚ`. -/
def mass {n : ℕ} (p : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, p i

/-- Predicado de función de masa de probabilidad (PMF) racional finita. -/
def IsPMF {n : ℕ} (p : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ mass p = 1

/-- Extensión por cero de una PMF finita a `ℕ → ℚ` para interoperar con `P04.conv`. -/
def extZero {n : ℕ} (p : Fin n → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then p ⟨k, h⟩ else 0

/-- Convolución de dos funciones finitas vista sobre `Fin (m + n)` vía `P04.conv`. -/
def convPMF {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) (k : Fin (m + n)) : ℚ :=
  P04.conv (extZero p) (extZero q) k.val

/-- Esperanza de una distribución discreta sobre `{0, …, n - 1}`. -/
def expect {n : ℕ} (p : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (i.val : ℚ) * p i

/-- Segundo momento de una distribución discreta sobre `{0, …, n - 1}`. -/
def secondMoment {n : ℕ} (p : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ((i.val : ℚ) ^ 2) * p i

/-- Varianza `E[X²] - E[X]²` de una distribución discreta finita. -/
def variance {n : ℕ} (p : Fin n → ℚ) : ℚ :=
  secondMoment p - (expect p) ^ 2

/-- **P05-F01:** La masa conjunta del producto independiente `p i * q j` vale `1`. -/
theorem joint_mass {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) :
    (∑ i : Fin m, ∑ j : Fin n, p i * q j) = 1 := by
  have hfac :
      (∑ i : Fin m, ∑ j : Fin n, p i * q j) = mass p * mass q := by
    unfold mass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
  rw [hfac, hp.2, hq.2, mul_one]

/-- **P05-F02:** No negatividad de la masa conjunta `p i * q j`. -/
theorem joint_nonneg {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) (i : Fin m) (j : Fin n) :
    0 ≤ p i * q j :=
  mul_nonneg (hp.1 i) (hq.1 j)

theorem extZero_nonneg {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    0 ≤ extZero p k := by
  unfold extZero
  split_ifs with h
  · exact hp ⟨k, h⟩
  · exact le_rfl

theorem extZero_eq_zero {n : ℕ} (p : Fin n → ℚ) {k : ℕ} (hk : n ≤ k) :
    extZero p k = 0 := by
  unfold extZero
  have hnot : ¬ k < n := by omega
  simp [hnot]

theorem sum_extZero_range {n : ℕ} (p : Fin n → ℚ) :
    ∑ k ∈ Finset.range n, extZero p k = mass p := by
  unfold mass
  symm
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr i.isLt
  · intro i1 _ i2 _ h
    exact Fin.ext h
  · intro k hk
    have hlt : k < n := Finset.mem_range.mp hk
    exact ⟨⟨k, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    simp [extZero, i.isLt]

/-- **P05-F04:** La convolución de dos PMFs finitas es una PMF finita
(reutiliza directamente `P04.conv_nonneg` y `P04.conv_sum_eq_mul_sum`). -/
theorem convPMF_isPMF {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) :
    IsPMF (convPMF p q) := by
  constructor
  · intro k
    exact P04.conv_nonneg (extZero p) (extZero q)
      (extZero_nonneg p hp.1) (extZero_nonneg q hq.1) k.val
  · unfold mass convPMF
    have hfin :
        (∑ k : Fin (m + n), P04.conv (extZero p) (extZero q) k.val) =
          ∑ k ∈ Finset.range (m + n), P04.conv (extZero p) (extZero q) k := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_range.mpr k.isLt
      · intro k1 _ k2 _ h
        exact Fin.ext h
      · intro k hk
        exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    rw [hfin]
    rw [P04.conv_sum_eq_mul_sum (extZero p) (extZero q)
      (fun _ hk => extZero_eq_zero p hk) (fun _ hk => extZero_eq_zero q hk)]
    rw [sum_extZero_range, sum_extZero_range, hp.2, hq.2, mul_one]

/-- **P05-F03 (parte 1):** Cada muestra `convPMF p q k` coincide con la suma
sobre la diagonal `i.val + j.val = k.val`. -/
theorem convPMF_eq_diag_sum {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (k : Fin (m + n)) :
    convPMF p q k =
      ∑ i : Fin m, ∑ j : Fin n, if i.val + j.val = k.val then p i * q j else 0 := by
  unfold convPMF P04.conv
  have hinner : ∀ i : Fin m,
      (∑ j : Fin n, if i.val + j.val = k.val then p i * q j else 0) =
        if i.val ≤ k.val then p i * extZero q (k.val - i.val) else 0 := by
    intro i
    by_cases hle : i.val ≤ k.val
    · simp only [hle, ite_true]
      by_cases hlt : k.val - i.val < n
      · rw [Finset.sum_eq_single ⟨k.val - i.val, hlt⟩]
        · have heq : i.val + (k.val - i.val) = k.val := by omega
          simp [heq, extZero, hlt]
        · intro j _ hj
          have hne : i.val + j.val ≠ k.val := by
            intro heq
            apply hj
            apply Fin.ext
            dsimp
            omega
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · have hzero : extZero q (k.val - i.val) = 0 := by
          simp [extZero, hlt]
        rw [hzero, mul_zero]
        apply Finset.sum_eq_zero
        intro j _
        have hne : i.val + j.val ≠ k.val := by omega
        simp [hne]
    · simp only [hle, ite_false]
      apply Finset.sum_eq_zero
      intro j _
      have hne : i.val + j.val ≠ k.val := by omega
      simp [hne]
  simp_rw [hinner]
  have hrhs :
      (∑ i : Fin m, if i.val ≤ k.val then p i * extZero q (k.val - i.val) else 0) =
        ∑ a ∈ Finset.range m,
          if a ≤ k.val then extZero p a * extZero q (k.val - a) else 0 := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_range.mpr i.isLt
    · intro i1 _ i2 _ h
      exact Fin.ext h
    · intro a ha
      exact ⟨⟨a, Finset.mem_range.mp ha⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp [extZero, i.isLt]
  rw [hrhs]
  have hfilt1 :
      (∑ a ∈ Finset.range (k.val + 1), extZero p a * extZero q (k.val - a)) =
        ∑ a ∈ (Finset.range (k.val + 1)).filter (fun a => a < m),
          extZero p a * extZero q (k.val - a) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    have hge : m ≤ a := by
      simp only [Finset.mem_filter, ha, true_and, not_lt] at hnot
      exact hnot
    rw [extZero_eq_zero p hge, zero_mul]
  rw [hfilt1, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **P05-F03 (parte 2):** Reagrupación ponderada por diagonales: para cualquier peso
`w : ℕ → ℚ`, la suma de `w k * convPMF p q k` iguala la doble suma `w (i + j) * p i * q j`. -/
theorem sum_convPMF_mul {m n : ℕ} (w : ℕ → ℚ) (p : Fin m → ℚ) (q : Fin n → ℚ) :
    (∑ k : Fin (m + n), w k.val * convPMF p q k) =
      ∑ i : Fin m, ∑ j : Fin n, w (i.val + j.val) * (p i * q j) := by
  have h1 :
      (∑ k : Fin (m + n), w k.val * convPMF p q k) =
        ∑ k : Fin (m + n), ∑ i : Fin m, ∑ j : Fin n,
          if i.val + j.val = k.val then w k.val * (p i * q j) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [convPMF_eq_diag_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hlt : i.val + j.val < m + n := Nat.add_lt_add i.isLt j.isLt
  rw [Finset.sum_eq_single ⟨i.val + j.val, hlt⟩]
  · simp
  · intro k _ hk
    have hne : i.val + j.val ≠ k.val := by
      intro heq
      apply hk
      exact Fin.ext heq.symm
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- **P05-F05:** Aditividad de la esperanza para la convolución de dos PMFs finitas. -/
theorem expect_conv {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) :
    expect (convPMF p q) = expect p + expect q := by
  unfold expect
  rw [sum_convPMF_mul (fun t => (t : ℚ)) p q]
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin n, ((i.val + j.val : ℕ) : ℚ) * (p i * q j)) =
        (∑ i : Fin m, ((i.val : ℚ) * p i) * mass q) +
        (∑ i : Fin m, p i * (∑ j : Fin n, (j.val : ℚ) * q j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hsplit, hq.2]
  have hleft :
      (∑ i : Fin m, (i.val : ℚ) * p i * 1) = ∑ i : Fin m, (i.val : ℚ) * p i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright :
      (∑ i : Fin m, p i * ∑ j : Fin n, (j.val : ℚ) * q j) =
        mass p * ∑ j : Fin n, (j.val : ℚ) * q j := by
    unfold mass
    rw [Finset.sum_mul]
  rw [hleft, hright, hp.2, one_mul]

/-- **P05-F06 (parte 1):** Segundo momento de la suma independiente. -/
theorem secondMoment_conv {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) :
    secondMoment (convPMF p q) =
      secondMoment p + 2 * expect p * expect q + secondMoment q := by
  unfold secondMoment
  rw [sum_convPMF_mul (fun t => ((t : ℚ) ^ 2)) p q]
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin n, (((i.val + j.val : ℕ) : ℚ) ^ 2) * (p i * q j)) =
        (∑ i : Fin m, (((i.val : ℚ) ^ 2) * p i) * mass q) +
        (∑ i : Fin m, (2 * ((i.val : ℚ) * p i)) * expect q) +
        (∑ i : Fin m, p i * secondMoment q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold mass expect secondMoment
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hsplit, hq.2]
  have h1 :
      (∑ i : Fin m, ((i.val : ℚ) ^ 2) * p i * 1) =
        ∑ i : Fin m, ((i.val : ℚ) ^ 2) * p i := by
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 :
      (∑ i : Fin m, 2 * ((i.val : ℚ) * p i) * expect q) =
        2 * expect p * expect q := by
    unfold expect
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h3 :
      (∑ i : Fin m, p i * secondMoment q) = mass p * secondMoment q := by
    unfold mass
    rw [Finset.sum_mul]
  rw [h1, h2, h3, hp.2, one_mul]
  rfl

/-- **P05-F06 (parte 2):** Aditividad de la varianza bajo convolución (producto independiente). -/
theorem variance_conv {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ)
    (hp : IsPMF p) (hq : IsPMF q) :
    variance (convPMF p q) = variance p + variance q := by
  unfold variance
  rw [secondMoment_conv p q hp hq, expect_conv p q hp hq]
  ring

end P05

end
