/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MathlibLab.P09.InterfazP10
public import MathlibLab.P10.PuenteEscalonado
public import MathlibLab.P11.CotaNoTrivial
public import MathlibLab.P11.DesigualdadesBasicas

/-!
# P12 — Verificador reflexivo rápido de cotas superiores sobre `List ℕ`

Construye un multiplicador polinómico puro sobre `List ℕ` (`polyMul`) y demuestra su
equivalencia exacta con `P09.InterfazP10.intAutoconv`, permitiendo certificar cotas
superiores continuas `∃ f ∈ 𝒜, ∀ t : ℝ, (f * f)(t) ≤ p / q` en el kernel de Lean 4
(axiomas estándar únicamente, sin `native_decide`) para discretizaciones grandes `N`.
-/

@[expose] public section

namespace P12.VerificadorRapido

/-- Suma término a término de dos listas de naturales (extendidas implícitamente con `0`). -/
def addList : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

/-- Multiplicación escalar de una lista de naturales por `c : ℕ`. -/
def scaleList (c : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (fun y => c * y)

/-- Convolución polinómica pura sobre `List ℕ`. -/
def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => addList (scaleList x ys) (0 :: polyMul xs ys)

/-- Acceso seguro a una lista de naturales extendida con ceros. -/
def getZero (xs : List ℕ) (k : ℕ) : ℕ :=
  if hk : k < xs.length then xs[k] else 0

/-- Verificador booleano computable para un certificado de cota superior `p / q`
asociado a pesos enteros `xs : List ℕ` de suma `D`. -/
def checkUpperCert (xs : List ℕ) (D p q : ℕ) : Bool :=
  decide (0 < xs.length) && decide (0 < D) && decide (0 < q) &&
  decide (xs.sum = D) &&
  (polyMul xs xs).all (fun v => decide (q * xs.length * v ≤ p * D ^ 2))

private lemma getZero_nil (k : ℕ) : getZero [] k = 0 := by
  unfold getZero
  simp

private lemma getZero_cons_zero (x : ℕ) (xs : List ℕ) : getZero (x :: xs) 0 = x := by
  unfold getZero
  simp

private lemma getZero_cons_succ (x : ℕ) (xs : List ℕ) (k : ℕ) :
    getZero (x :: xs) (k + 1) = getZero xs k := by
  unfold getZero
  by_cases hk : k < xs.length
  · simp [hk]
  · simp [hk]

private lemma getZero_addList (xs ys : List ℕ) (k : ℕ) :
    getZero (addList xs ys) k = getZero xs k + getZero ys k := by
  induction xs generalizing ys k with
  | nil =>
    simp [addList, getZero_nil]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [addList, getZero_nil]
    | cons y ys =>
      cases k with
      | zero =>
        simp [addList, getZero_cons_zero]
      | succ k =>
        simp [addList, getZero_cons_succ, ih]

private lemma getZero_scaleList (c : ℕ) (xs : List ℕ) (k : ℕ) :
    getZero (scaleList c xs) k = c * getZero xs k := by
  unfold scaleList getZero
  by_cases hk : k < xs.length
  · simp [hk]
  · simp [hk]

/-- Identidad exacta entre `polyMul` y la suma discreta causal en `Finset.range (k + 1)`. -/
theorem getZero_polyMul (xs ys : List ℕ) (k : ℕ) :
    getZero (polyMul xs ys) k =
      ∑ i ∈ Finset.range (k + 1), getZero xs i * getZero ys (k - i) := by
  induction xs generalizing k with
  | nil =>
    simp [polyMul, getZero_nil]
  | cons x xs ih =>
    unfold polyMul
    rw [getZero_addList, getZero_scaleList]
    cases k with
    | zero =>
      simp [getZero_cons_zero]
    | succ k =>
      rw [getZero_cons_succ, ih k]
      symm
      rw [Finset.sum_range_succ', getZero_cons_zero, Nat.sub_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [getZero_cons_succ, Nat.succ_sub_succ_eq_sub]

/-- Función `Fin xs.length → ℕ` asociada a una lista `xs`. -/
def vecOfList (xs : List ℕ) : Fin xs.length → ℕ :=
  fun i => xs[i]

/-- Equivalencia exacta entre `getZero (polyMul xs xs) k` y `P09.InterfazP10.intAutoconv`. -/
theorem getZero_polyMul_eq_intAutoconv (xs : List ℕ) (k : ℕ) :
    getZero (polyMul xs xs) k = P09.InterfazP10.intAutoconv (vecOfList xs) k := by
  rw [getZero_polyMul]
  rfl

/-- Suma de `vecOfList xs` igual a `xs.sum`. -/
theorem sum_vecOfList_eq_list_sum (xs : List ℕ) :
    ∑ i : Fin xs.length, vecOfList xs i = xs.sum := by
  induction xs with
  | nil =>
    simp [vecOfList]
  | cons x xs ih =>
    change ∑ i : Fin (xs.length + 1), (x :: xs)[i] = x + xs.sum
    rw [Fin.sum_univ_succ]
    change x + ∑ i : Fin xs.length, vecOfList xs i = x + xs.sum
    rw [ih]

private lemma mul_getZero_le_of_all {ls : List ℕ} {C B : ℕ}
    (hall : ls.all (fun v => decide (C * v ≤ B)) = true) (k : ℕ) :
    C * getZero ls k ≤ B := by
  unfold getZero
  by_cases hk : k < ls.length
  · simp only [hk, dite_true]
    have hmem : ls[k] ∈ ls := List.getElem_mem hk
    exact of_decide_eq_true (List.all_eq_true.mp hall ls[k] hmem)
  · simp only [hk, dite_false, mul_zero]
    exact Nat.zero_le B

/-- **Teorema de soundness continua del verificador reflexivo sobre `List ℕ`:**
Si `checkUpperCert xs D p q = true`, entonces **existe** `f ∈ P11.IsAdmissible` tal que
`(f * f)(t) ≤ (p : ℝ) / (q : ℝ)` para todo `t : ℝ`. -/
theorem checkUpperCert_sound (xs : List ℕ) (D p q : ℕ)
    (hcheck : checkUpperCert xs D p q = true) :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤ (p : ℝ) / (q : ℝ) := by
  unfold checkUpperCert at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hN, hD⟩, hq⟩, hsum_list⟩, hall⟩
  have hN1 : 1 ≤ xs.length := hN
  have hsum : ∑ i : Fin xs.length, vecOfList xs i = D := by
    rw [sum_vecOfList_eq_list_sum, hsum_list]
  have hcert : ∀ k : Fin (2 * xs.length - 1),
      q * xs.length * P09.InterfazP10.intAutoconv (vecOfList xs) k.val ≤ p * D ^ 2 := by
    intro k
    rw [← getZero_polyMul_eq_intAutoconv]
    exact mul_getZero_le_of_all hall k.val
  have hsound := P10.continuous_peak_cert_sound hN1 (vecOfList xs) D p q hD hq hsum hcert
  dsimp only at hsound
  let aQ := P09.InterfazP10.ratWeight (vecOfList xs) D
  let aR : Fin xs.length → ℝ := fun i => (aQ i : ℝ)
  have hpmf : P05.IsPMF aQ := P09.InterfazP10.ratWeight_isPMF (vecOfList xs) D hD hsum
  have ha_nn : ∀ i : Fin xs.length, 0 ≤ aR i := by
    intro i
    change (0 : ℝ) ≤ (aQ i : ℝ)
    exact_mod_cast hpmf.1 i
  have ha_sum : ∑ i : Fin xs.length, aR i = 1 := by
    change ∑ i : Fin xs.length, (aQ i : ℝ) = 1
    have hm : ∑ i : Fin xs.length, aQ i = 1 := hpmf.2
    exact_mod_cast hm
  exact ⟨P09.InterfazP10.stepFn aR,
    P11.CotaNoTrivial.stepFn_admissible_of_pmf hN1 aR ha_nn ha_sum,
    hsound.2.2.2.2⟩

end P12.VerificadorRapido

end
