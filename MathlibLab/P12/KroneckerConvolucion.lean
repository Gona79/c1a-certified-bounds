/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P12.IntegralesHiperbolicas

/-!
# P12 — Convolución entera por Kronecker (`packFast`/`unpackTree`) y cotas enteras de `cosh`

Proporciona las primitivas computables `O(P log P)` para el verificador de cota inferior en el
kernel de Lean 4 (`decide +kernel`, sin `native_decide`):
- `packFast` y `unpackTree`: empaquetado/desempaquetado en base `B` por divide y vencerás.
- `kronecker_conv_eq`: equivalencia exacta entre `unpackTree (packFast a * packFast b)` y la
  convolución discreta cuando no hay acarreos.
- `buildKn`: evaluación exacta del núcleo de tiendas en `O(P)` por suma prefija inversa.
- `coshPolyNum`: cota superior puramente entera (sin `ℚ` ni `gcd`) de `cosh(k / M)` para `k ≤ 4M`.
-/

@[expose] public section

namespace P12.KroneckerConvolucion

/-- Evaluación polinómica de Horner en base `B` para especificación y pruebas. -/
def evalPoly (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * evalPoly B xs

theorem evalPoly_append (B : ℕ) (l₁ l₂ : List ℕ) :
    evalPoly B (l₁ ++ l₂) = evalPoly B l₁ + B ^ l₁.length * evalPoly B l₂ := by
  induction l₁ with
  | nil => simp [evalPoly]
  | cons x xs ih =>
      simp only [List.cons_append, evalPoly, List.length_cons, ih, pow_succ']
      ring

theorem evalPoly_lt_pow {B : ℕ} (hB : 0 < B) :
    ∀ l : List ℕ, (∀ x ∈ l, x < B) → evalPoly B l < B ^ l.length
  | [], _ => by simp [evalPoly]
  | x :: xs, h => by
      have hx : x < B := h x (List.mem_cons_self ..)
      have hxs : evalPoly B xs < B ^ xs.length :=
        evalPoly_lt_pow hB xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [evalPoly, List.length_cons, pow_succ']
      have h1 : B * evalPoly B xs + B ≤ B * B ^ xs.length := by
        have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hxs)
        simpa [Nat.mul_succ] using this
      omega

/-- Paso de empaquetado por pares: agrupa `(x, y) ↦ x + B * y` y eleva la base a `B²`. -/
def packStep (B : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + B * y) :: packStep B rest

private theorem evalPoly_packStep (B : ℕ) :
    ∀ xs : List ℕ, evalPoly (B * B) (packStep B xs) = evalPoly B xs
  | [] => by simp [packStep, evalPoly]
  | [x] => by simp [packStep, evalPoly]
  | x :: y :: rest => by
      simp only [packStep, evalPoly]
      rw [evalPoly_packStep B rest]
      ring

/-- Empaquetado bottom-up por pares con combustible estructural (sin `take`/`drop`/`length`). -/
def packFastFuel : ℕ → ℕ → List ℕ → ℕ
  | 0, B, xs => evalPoly B xs
  | _ + 1, _, [] => 0
  | _ + 1, _, [x] => x
  | fuel + 1, B, x :: y :: rest =>
      packFastFuel fuel (B * B) ((x + B * y) :: packStep B rest)

/-- Empaquetado en base `B` bottom-up (`O(n log n)` en GMP, cero copias de sublistas). -/
def packFast (B : ℕ) (xs : List ℕ) : ℕ :=
  packFastFuel 20 B xs

private theorem packFastFuel_eq_evalPoly :
    ∀ (fuel B : ℕ) (xs : List ℕ), packFastFuel fuel B xs = evalPoly B xs := by
  intro fuel
  induction fuel with
  | zero => intro B xs; rfl
  | succ fuel ih =>
      intro B xs
      match xs with
      | [] => simp [packFastFuel, evalPoly]
      | [x] => simp [packFastFuel, evalPoly]
      | x :: y :: rest =>
          change packFastFuel fuel (B * B) (packStep B (x :: y :: rest)) =
            evalPoly B (x :: y :: rest)
          rw [ih, evalPoly_packStep]

theorem packFast_eq_evalPoly (B : ℕ) (xs : List ℕ) :
    packFast B xs = evalPoly B xs :=
  packFastFuel_eq_evalPoly 20 B xs

/-- Desempaquetado lineal de respaldo para `fuel = 0` (nunca alcanzado para `n < 2^20`). -/
def unpackSlow (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x % B) :: unpackSlow B n (x / B)

private theorem unpackSlow_evalPoly {B : ℕ} (hB : 0 < B) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < B) → unpackSlow B l.length (evalPoly B l) = l := by
  intro l
  induction l with
  | nil => intro _; simp [unpackSlow]
  | cons x xs ih =>
      intro hlt
      have hx : x < B := hlt x (List.mem_cons_self ..)
      have hxs : ∀ z ∈ xs, z < B := fun z hz => hlt z (List.mem_cons_of_mem x hz)
      simp only [List.length_cons, unpackSlow, evalPoly]
      have hmod : (x + B * evalPoly B xs) % B = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : (x + B * evalPoly B xs) / B = evalPoly B xs := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, zero_add]
      rw [hmod, hdiv, ih hxs]

/-- Desempaquetado auxiliar en árbol binario con combustible estructural. -/
def unpackTreeFuel (B : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, x => unpackSlow B n x
  | _ + 1, 0, _ => []
  | _ + 1, 1, x => [x]
  | fuel + 1, n + 2, x =>
      let m := (n + 2) / 2
      let Bm := B ^ m
      unpackTreeFuel B fuel m (x % Bm) ++ unpackTreeFuel B fuel (n + 2 - m) (x / Bm)

/-- Desempaquetado en base `B` por árbol binario (`O(n log n)` en GMP, recursión estructural). -/
def unpackTree (B : ℕ) (n x : ℕ) : List ℕ :=
  unpackTreeFuel B 20 n x

private theorem unpackTreeFuel_evalPoly {B : ℕ} (hB : 0 < B) :
    ∀ (fuel : ℕ) (l : List ℕ), (∀ x ∈ l, x < B) →
      unpackTreeFuel B fuel l.length (evalPoly B l) = l := by
  intro fuel
  induction fuel with
  | zero => intro l hlt; exact unpackSlow_evalPoly hB l hlt
  | succ fuel ih =>
      intro l hlt
      match l with
      | [] => simp [unpackTreeFuel]
      | [x] => simp [unpackTreeFuel, evalPoly]
      | x :: y :: rest =>
          set xs := x :: y :: rest
          have hlen : xs.length = rest.length + 2 := by simp [xs]
          set m := (rest.length + 2) / 2
          have hlt1 : ∀ z ∈ xs.take m, z < B := fun z hz => hlt z (List.mem_of_mem_take hz)
          have hlt2 : ∀ z ∈ xs.drop m, z < B := fun z hz => hlt z (List.mem_of_mem_drop hz)
          have hm_eq : (xs.take m).length = m := by simp [xs, m]; omega
          have hd_eq : (xs.drop m).length = rest.length + 2 - m := by simp [xs, m]
          have he1 : evalPoly B (xs.take m) < B ^ m := by
            simpa [hm_eq] using evalPoly_lt_pow hB (xs.take m) hlt1
          have hsplit : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
          have heval : evalPoly B xs = evalPoly B (xs.take m) + B ^ m * evalPoly B (xs.drop m) := by
            conv_lhs => rw [hsplit]
            rw [evalPoly_append, hm_eq]
          have hmod : evalPoly B xs % B ^ m = evalPoly B (xs.take m) := by
            rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he1]
          have hdiv : evalPoly B xs / B ^ m = evalPoly B (xs.drop m) := by
            rw [heval, Nat.add_mul_div_left _ _ (pow_pos hB m), Nat.div_eq_of_lt he1, zero_add]
          have ih1 := ih (xs.take m) hlt1
          have ih2 := ih (xs.drop m) hlt2
          rw [hm_eq] at ih1
          rw [hd_eq] at ih2
          rw [hlen]
          change unpackTreeFuel B fuel m (evalPoly B xs % B ^ m) ++
            unpackTreeFuel B fuel (rest.length + 2 - m) (evalPoly B xs / B ^ m) = xs
          rw [hmod, hdiv, ih1, ih2, ← hsplit]

theorem unpackTree_evalPoly {B : ℕ} (hB : 0 < B) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < B) → unpackTree B l.length (evalPoly B l) = l :=
  unpackTreeFuel_evalPoly hB 20

/-- Convolución discreta de dos listas de naturales (especificación matemática). -/
def convCoeff (a b : List ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range a.length,
    if i ≤ k ∧ k - i < b.length then a.getD i 0 * b.getD (k - i) 0 else 0

/-- Lista de coeficientes de la convolución discreta de longitud `a.length + b.length - 1`. -/
def listConv (a b : List ℕ) : List ℕ :=
  List.ofFn (fun k : Fin (a.length + b.length - 1) => convCoeff a b k.val)

theorem evalPoly_eq_sum (B : ℕ) (l : List ℕ) :
    evalPoly B l = ∑ i ∈ Finset.range l.length, l.getD i 0 * B ^ i := by
  induction l with
  | nil => simp [evalPoly]
  | cons x xs ih =>
      simp only [evalPoly, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
        List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring

theorem evalPoly_mul_eq_listConv (B : ℕ) (a b : List ℕ) (ha : 0 < a.length) (hb : 0 < b.length) :
    evalPoly B a * evalPoly B b = evalPoly B (listConv a b) := by
  rw [evalPoly_eq_sum B a, evalPoly_eq_sum B b, evalPoly_eq_sum B (listConv a b)]
  simp only [listConv, List.length_ofFn]
  have hget : ∀ k ∈ Finset.range (a.length + b.length - 1),
      (List.ofFn (fun m : Fin (a.length + b.length - 1) => convCoeff a b m.val)).getD k 0 =
        convCoeff a b k := by
    intro k hk
    have hk' : k < a.length + b.length - 1 := Finset.mem_range.mp hk
    simp [List.getD_eq_getElem?_getD, hk']
  conv_rhs => rw [Finset.sum_congr rfl fun k hk => by rw [hget k hk]]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Agrupar pares (i, j) por k = i + j ∈ range (a.length + b.length - 1)
  have hrhs :
      (∑ k ∈ Finset.range (a.length + b.length - 1), convCoeff a b k * B ^ k) =
      ∑ i ∈ Finset.range a.length, ∑ k ∈ Finset.range (a.length + b.length - 1),
        (if i ≤ k ∧ k - i < b.length then a.getD i 0 * b.getD (k - i) 0 else 0) * B ^ k := by
    simp only [convCoeff, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < a.length := Finset.mem_range.mp hi
  -- Biyección j ↦ i + j entre range b.length y los k con i ≤ k ∧ k - i < b.length
  symm
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun k => i ≤ k ∧ k - i < b.length)]
  refine Finset.sum_nbij (fun k => k - i) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact hk.2.2
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    dsimp only at heq
    omega
  · intro j hj
    have hj' : j < b.length := Finset.mem_range.mp hj
    refine ⟨i + j, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_filter] at hk
    have hpow : B ^ k = B ^ i * B ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hk.2.1]
    rw [hpow]
    ring

/-- Teorema maestro de Kronecker: si toda entrada de la convolución es `< B`,
`unpackTree B (a.length + b.length - 1) (packFast B a * packFast B b) = listConv a b`. -/
theorem kronecker_conv_eq {B : ℕ} (hB : 0 < B) (a b : List ℕ)
    (ha : 0 < a.length) (hb : 0 < b.length)
    (hbound : ∀ k < a.length + b.length - 1, convCoeff a b k < B) :
    unpackTree B (a.length + b.length - 1) (packFast B a * packFast B b) = listConv a b := by
  rw [packFast_eq_evalPoly, packFast_eq_evalPoly, evalPoly_mul_eq_listConv B a b ha hb]
  have hlt : ∀ x ∈ listConv a b, x < B := by
    intro x hx
    simp only [listConv, List.mem_ofFn] at hx
    rcases hx with ⟨k, rfl⟩
    exact hbound k.val k.isLt
  have hlen : (listConv a b).length = a.length + b.length - 1 := by simp [listConv]
  rw [← hlen]
  exact unpackTree_evalPoly hB (listConv a b) hlt

/-- Versión recortada de Kronecker: extrae directamente el bloque `(listConv a b).drop s |>.take m`
sin desempaquetar los coeficientes exteriores (`3×` más rápido en el kernel). -/
theorem kronecker_conv_slice_eq {B : ℕ} (hB : 0 < B) (a b : List ℕ) (s m : ℕ)
    (ha : 0 < a.length) (hb : 0 < b.length)
    (hsm : s + m ≤ a.length + b.length - 1)
    (hbound : ∀ k < a.length + b.length - 1, convCoeff a b k < B) :
    unpackTree B m (((packFast B a * packFast B b) / B ^ s) % B ^ m) =
      ((listConv a b).drop s).take m := by
  rw [packFast_eq_evalPoly, packFast_eq_evalPoly, evalPoly_mul_eq_listConv B a b ha hb]
  set lc := listConv a b
  have hlen : lc.length = a.length + b.length - 1 := by simp [lc, listConv]
  have hlt : ∀ x ∈ lc, x < B := by
    intro x hx
    simp only [lc, listConv, List.mem_ofFn] at hx
    rcases hx with ⟨k, rfl⟩
    exact hbound k.val k.isLt
  have hsplit1 : lc = lc.take s ++ lc.drop s := (List.take_append_drop s lc).symm
  have ht1_len : (lc.take s).length = s := by simp [hlen]; omega
  have ht1_lt : evalPoly B (lc.take s) < B ^ s := by
    simpa [ht1_len] using evalPoly_lt_pow hB (lc.take s) fun x hx => hlt x (List.mem_of_mem_take hx)
  have hdiv : evalPoly B lc / B ^ s = evalPoly B (lc.drop s) := by
    conv_lhs => rw [hsplit1]
    rw [evalPoly_append, ht1_len, Nat.add_mul_div_left _ _ (pow_pos hB s),
      Nat.div_eq_of_lt ht1_lt, zero_add]
  set d := lc.drop s
  have hd_len : d.length = lc.length - s := by simp [d]
  have hsplit2 : d = d.take m ++ d.drop m := (List.take_append_drop m d).symm
  have ht2_len : (d.take m).length = m := by simp [hd_len, hlen]; omega
  have ht2_hlt : ∀ x ∈ d.take m, x < B := fun x hx =>
    hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have ht2_lt : evalPoly B (d.take m) < B ^ m := by
    simpa [ht2_len] using evalPoly_lt_pow hB (d.take m) ht2_hlt
  have hmod : evalPoly B d % B ^ m = evalPoly B (d.take m) := by
    conv_lhs => rw [hsplit2]
    rw [evalPoly_append, ht2_len, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht2_lt]
  rw [hdiv, hmod]
  simpa [ht2_len] using unpackTree_evalPoly hB (d.take m) ht2_hlt

/-- Máximo de una lista de naturales (`0` si es vacía). -/
def maxList : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem getD_le_maxList (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ maxList l := by
  induction l generalizing i with
  | nil => simp [maxList]
  | cons x xs ih =>
      cases i with
      | zero => simp [maxList]
      | succ i =>
          simp only [List.getD_cons_succ, maxList]
          exact (ih i).trans (le_max_right _ _)

theorem convCoeff_le_mul_max (a b : List ℕ) (k : ℕ) :
    convCoeff a b k ≤ a.length * (maxList a * maxList b) := by
  unfold convCoeff
  calc
    _ ≤ ∑ _i ∈ Finset.range a.length, (maxList a * maxList b) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact Nat.mul_le_mul (getD_le_maxList a i) (getD_le_maxList b (k - i))
          · exact Nat.zero_le _
    _ = a.length * (maxList a * maxList b) := by simp

/-- Construcción `O(P)` del núcleo `kn[t] = ∑_{(w,c)} c * (w - t)` para `t = 0..P`,
asumiendo que la lista `wc` está ordenada estrictamente decreciente con `w ≤ P`. -/
def buildKnAux : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → List ℕ
  | 0, knCur, _, _, acc => knCur :: acc
  | t + 1, knCur, slope, (w, c) :: rest, acc =>
      if w = t + 1 then
        buildKnAux t (knCur + (slope + c)) (slope + c) rest (knCur :: acc)
      else
        buildKnAux t (knCur + slope) slope ((w, c) :: rest) (knCur :: acc)
  | t + 1, knCur, slope, [], acc =>
      buildKnAux t (knCur + slope) slope [] (knCur :: acc)

/-- Evalúa el núcleo entero `kn` de longitud `P + 1` en tiempo `O(P)`. -/
def buildKn (P : ℕ) (wc : List (ℕ × ℕ)) : List ℕ :=
  buildKnAux P 0 0 wc []

/-- Especificación directa del núcleo en el índice `t`. -/
def knSpec (wc : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  (wc.map fun p => p.2 * (p.1 - t)).sum

/-- Predicado de orden estrictamente decreciente con cota superior `bound`. -/
def strictlyDescLe : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | bound, (w, _) :: rest => (w ≤ bound) && (0 < w) && strictlyDescLe (w - 1) rest

theorem strictlyDescLe_all_le {bound : ℕ} {wc : List (ℕ × ℕ)}
    (h : strictlyDescLe bound wc = true) : ∀ p ∈ wc, p.1 ≤ bound := by
  induction wc generalizing bound with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨w, c⟩
      simp only [strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact h.1.1
      · exact (ih h.2 q hmem).trans (by omega)

private theorem knSpec_zero_of_all_le {wc : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ p ∈ wc, p.1 ≤ t) : knSpec wc t = 0 := by
  induction wc with
  | nil => simp [knSpec]
  | cons p rest ih =>
      simp only [knSpec, List.map_cons, List.sum_cons]
      have h1 : p.1 - t = 0 := Nat.sub_eq_zero_of_le (h p (List.mem_cons_self ..))
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
      simp only [knSpec] at h2
      rw [h1, mul_zero, zero_add, h2]

private theorem knSpec_step_done {done : List (ℕ × ℕ)} {t : ℕ}
    (hgt : ∀ p ∈ done, t + 1 ≤ p.1) :
    knSpec done t = knSpec done (t + 1) + (done.map Prod.snd).sum := by
  induction done with
  | nil => simp [knSpec]
  | cons p rest ih =>
      simp only [knSpec, List.map_cons, List.sum_cons]
      have hp : t + 1 ≤ p.1 := hgt p (List.mem_cons_self ..)
      have hsub : p.1 - t = (p.1 - (t + 1)) + 1 := by omega
      have hrec := ih fun q hq => hgt q (List.mem_cons_of_mem p hq)
      simp only [knSpec] at hrec
      rw [hsub, Nat.mul_add, mul_one, hrec]
      ring

private theorem buildKnAux_spec (all done rem : List (ℕ × ℕ)) (t knCur slope : ℕ) (acc : List ℕ)
    (hsplit : all = done ++ rem)
    (hdone_gt : ∀ p ∈ done, t ≤ p.1)
    (hrem_desc : strictlyDescLe t rem = true)
    (hkn : knCur = knSpec done t)
    (hsl : slope = (done.map Prod.snd).sum)
    (hacc : acc = List.ofFn (fun i : Fin acc.length => knSpec all (t + 1 + i.val))) :
    buildKnAux t knCur slope rem acc =
      List.ofFn (fun i : Fin (t + 1 + acc.length) => knSpec all i.val) := by
  induction t generalizing done rem knCur slope acc with
  | zero =>
      have hall_zero : knCur = knSpec all 0 := by
        rw [hkn, hsplit]
        unfold knSpec
        rw [List.map_append, List.sum_append]
        have hrem0 : knSpec rem 0 = 0 := knSpec_zero_of_all_le (strictlyDescLe_all_le hrem_desc)
        simp only [knSpec] at hrem0
        omega
      simp only [buildKnAux, Nat.zero_add]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        cases i with
        | zero => simp [hall_zero]
        | succ i =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            have hi' : i < acc.length := by simpa using hi1
            have hg := congrArg (fun l : List ℕ => l.getD i 0) hacc
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
              List.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some] at hg
            rw [hg]
            simp only [Nat.zero_add, Fin.val_cast, Nat.add_comm]
  | succ t ih =>
      have hcur_all : knCur = knSpec all (t + 1) := by
        rw [hkn, hsplit]
        unfold knSpec
        rw [List.map_append, List.sum_append]
        have hrem0 : knSpec rem (t + 1) = 0 :=
          knSpec_zero_of_all_le (strictlyDescLe_all_le hrem_desc)
        simp only [knSpec] at hrem0
        omega
      have hacc_new : knCur :: acc =
          List.ofFn (fun i : Fin (acc.length + 1) => knSpec all (t + 1 + i.val)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          cases i with
          | zero => simp [hcur_all]
          | succ i =>
              simp only [List.getElem_cons_succ, List.getElem_ofFn]
              have hi' : i < acc.length := by simpa using hi1
              have hg := congrArg (fun l : List ℕ => l.getD i 0) hacc
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
                List.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some] at hg
              rw [hg]
              congr 1; omega
      cases rem with
      | nil =>
          simp only [buildKnAux]
          have hkn' : knCur + slope = knSpec done t := by
            rw [hkn, hsl, knSpec_step_done hdone_gt]
          have hres := ih done [] (knCur + slope) slope (knCur :: acc) hsplit
            (fun p hp => by have := hdone_gt p hp; omega) rfl hkn' hsl (by simpa using hacc_new)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
      | cons hd tl =>
          rcases hd with ⟨w, c⟩
          simp only [strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq] at hrem_desc
          simp only [buildKnAux]
          by_cases hw : w = t + 1
          · simp only [hw, ↓reduceIte]
            set done' := done ++ [(w, c)]
            have hsplit' : all = done' ++ tl := by simp [done', hsplit]
            have hdone'_gt : ∀ p ∈ done', t + 1 ≤ p.1 := by
              intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · exact hdone_gt p h1
              · simp only [List.mem_singleton] at h2; rw [h2]; omega
            have hrem'_desc : strictlyDescLe t tl = true := by
              have h2 := hrem_desc.2
              have : w - 1 = t := by omega
              rwa [this] at h2
            have hsl' : slope + c = (done'.map Prod.snd).sum := by
              simp [done', hsl]
            have hkn' : knCur + (slope + c) = knSpec done' t := by
              rw [knSpec_step_done hdone'_gt, ← hsl']
              have hstep0 : knSpec done' (t + 1) = knSpec done (t + 1) := by
                simp [done', knSpec, hw]
              rw [hstep0, hkn]
            have hres := ih done' tl (knCur + (slope + c)) (slope + c) (knCur :: acc)
              hsplit' (fun p hp => by have := hdone'_gt p hp; omega) hrem'_desc hkn' hsl'
              (by simpa using hacc_new)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
          · simp only [hw, ↓reduceIte]
            have hw_le : w ≤ t := by omega
            have hrem'_desc : strictlyDescLe t ((w, c) :: tl) = true := by
              simp only [strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hw_le, hrem_desc.1.2⟩, hrem_desc.2⟩
            have hkn' : knCur + slope = knSpec done t := by
              rw [hkn, hsl, knSpec_step_done hdone_gt]
            have hres := ih done ((w, c) :: tl) (knCur + slope) slope (knCur :: acc)
              hsplit (fun p hp => by have := hdone_gt p hp; omega) hrem'_desc hkn' hsl
              (by simpa using hacc_new)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/-- Exactitud de `buildKn`: produce la lista `[knSpec wc 0, ..., knSpec wc P]`. -/
theorem buildKn_eq_spec (P : ℕ) (wc : List (ℕ × ℕ)) (hdesc : strictlyDescLe P wc = true) :
    buildKn P wc = List.ofFn (fun i : Fin (P + 1) => knSpec wc i.val) := by
  unfold buildKn
  simpa using buildKnAux_spec wc [] wc P 0 0 [] (by simp) (by simp) hdesc rfl rfl (by simp)

/-- Polinomio entero de grado 12 en `(k², M²)` evaluado por Horner homogéneo
(sin `Finset`, sin `factorial`, sin `ℚ` ni `gcd`) que acota superiormente a
`(317 * 24! * M^24) * cosh(k / M)` para `k ≤ 4 * M`. -/
def coshPolyNum (M k : ℕ) : ℕ :=
  let k2 := k * k
  let M2 := M * M
  let m1 := M2
  let p := 325 * k2 + 174984 * m1
  let m2 := m1 * M2
  let p := p * k2 + 80842608 * m2
  let m3 := m2 * M2
  let p := p * k2 + 30720191040 * m3
  let m4 := m3 * M2
  let p := p * k2 + 9400378458240 * m4
  let m5 := m4 * M2
  let p := p * k2 + 2256090829977600 * m5
  let m6 := m5 * M2
  let p := p * k2 + 410608531055923200 * m6
  let m7 := m6 * M2
  let p := p * k2 + 54200326099381862400 * m7
  let m8 := m7 * M2
  let p := p * k2 + 4878029348944367616000 * m8
  let m9 := m8 * M2
  let p := p * k2 + 273169643540884586496000 * m9
  let m10 := m9 * M2
  let p := p * k2 + 8195089306226537594880000 * m10
  let m11 := m10 * M2
  let p := p * k2 + 98341071674718451138560000 * m11
  let m12 := m11 * M2
  p * k2 + 196682143349436902277120000 * m12

/-- Denominador común entero para `coshPolyNum M k`: `317 * 24! * M^24`. -/
def coshPolyDen (M : ℕ) : ℕ :=
  196682143349436902277120000 * M ^ 24

private theorem coshPolyDen_eq (M : ℕ) :
    coshPolyDen M = 317 * Nat.factorial 24 * M ^ 24 := by
  have hc : (196682143349436902277120000 : ℕ) = 317 * Nat.factorial 24 := by decide
  rw [coshPolyDen, hc]

private theorem coshPolyNum_eq_sum (M k : ℕ) :
    coshPolyNum M k =
      (∑ j ∈ Finset.range 12,
        317 * (Nat.factorial 24 / Nat.factorial (2 * j)) * (k * k) ^ j * (M * M) ^ (12 - j)) +
      325 * (k * k) ^ 12 := by
  unfold coshPolyNum
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 0)) = 196682143349436902277120000 := by
    decide
  have h1 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 1)) = 98341071674718451138560000 := by
    decide
  have h2 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 2)) = 8195089306226537594880000 := by
    decide
  have h3 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 3)) = 273169643540884586496000 := by
    decide
  have h4 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 4)) = 4878029348944367616000 := by
    decide
  have h5 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 5)) = 54200326099381862400 := by
    decide
  have h6 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 6)) = 410608531055923200 := by
    decide
  have h7 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 7)) = 2256090829977600 := by
    decide
  have h8 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 8)) = 9400378458240 := by decide
  have h9 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 9)) = 30720191040 := by decide
  have h10 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 10)) = 80842608 := by decide
  have h11 : 317 * (Nat.factorial 24 / Nat.factorial (2 * 11)) = 174984 := by decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

/-- Corrección de la cota entera `coshPolyNum M k / coshPolyDen M ≥ cosh(k / M)` para `k ≤ 4M`. -/
theorem cosh_le_coshPolyNum {M k : ℕ} (hM : 0 < M) (hk : k ≤ 4 * M) :
    Real.cosh ((k : ℝ) / (M : ℝ)) ≤ (coshPolyNum M k : ℝ) / (coshPolyDen M : ℝ) := by
  set x : ℚ := (k : ℚ) / (M : ℚ)
  have hx0 : (0 : ℚ) ≤ x := by positivity
  have hx4 : x ≤ 4 := by
    dsimp only [x]
    rw [div_le_iff₀ (show (0 : ℚ) < (M : ℚ) by positivity)]
    exact_mod_cast hk
  have hr_le : x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ) ≤ 8 / 325 := by
    have hx2 : x ^ 2 ≤ 16 := by nlinarith
    have hden : (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ) = 650 := by norm_num
    rw [hden]
    linarith
  have hr_lt : x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ) < 1 :=
    lt_of_le_of_lt hr_le (by norm_num)
  have hup := P12.IntegralesHiperbolicas.cosh_le_coshUpperQ hx0 12 hr_lt
  have hxR : (x : ℝ) = (k : ℝ) / (M : ℝ) := by dsimp only [x]; push_cast; rfl
  rw [hxR] at hup
  refine hup.trans ?_
  suffices hq : P12.IntegralesHiperbolicas.coshUpperQ x 12 ≤
      (coshPolyNum M k : ℚ) / (coshPolyDen M : ℚ) by
    have hR : ((P12.IntegralesHiperbolicas.coshUpperQ x 12 : ℚ) : ℝ) ≤
        (((coshPolyNum M k : ℚ) / (coshPolyDen M : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hR
  -- Acotar 1 / (1 - r) ≤ 325 / 317 y multiplicar por coshPolyDen M > 0
  have hinv : (1 - x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ))⁻¹ ≤ 325 / 317 := by
    have h1 : (317 : ℚ) / 325 ≤ 1 - x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ) := by
      linarith
    have hpos : (0 : ℚ) < 317 / 325 := by norm_num
    have hle := inv_anti₀ hpos h1
    simpa [inv_div] using hle
  rw [coshPolyNum_eq_sum, coshPolyDen_eq]
  unfold P12.IntegralesHiperbolicas.coshUpperQ P12.IntegralesHiperbolicas.coshPartialQ
  have hDpos : (0 : ℚ) < ((317 * Nat.factorial 24 * M ^ 24 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ hDpos]
  have hterm :
      (x ^ (2 * 12) / ((2 * 12).factorial : ℚ)) /
        (1 - x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ)) ≤
      (x ^ 24 / ((Nat.factorial 24 : ℕ) : ℚ)) * (325 / 317) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hstep1 :
      ((∑ j ∈ Finset.range 12, x ^ (2 * j) / ((2 * j).factorial : ℚ)) +
        (x ^ (2 * 12) / ((2 * 12).factorial : ℚ)) /
          (1 - x ^ 2 / (((2 * 12 + 1) * (2 * 12 + 2) : ℕ) : ℚ))) *
        ((317 * Nat.factorial 24 * M ^ 24 : ℕ) : ℚ) ≤
      ((∑ j ∈ Finset.range 12, x ^ (2 * j) / ((2 * j).factorial : ℚ)) +
        (x ^ 24 / ((Nat.factorial 24 : ℕ) : ℚ)) * (325 / 317)) *
        ((317 * Nat.factorial 24 * M ^ 24 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hterm) hDpos.le
  refine hstep1.trans (le_of_eq ?_)
  have hMne : (M : ℚ) ≠ 0 := by positivity
  have hf24ne : ((Nat.factorial 24 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 24)
  rw [add_mul, Finset.sum_mul]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 12 := Finset.mem_range.mp hj
    have hdvd : Nat.factorial (2 * j) ∣ Nat.factorial 24 :=
      Nat.factorial_dvd_factorial (by omega)
    have hdiv_cast : ((Nat.factorial 24 / Nat.factorial (2 * j) : ℕ) : ℚ) =
        ((Nat.factorial 24 : ℕ) : ℚ) / ((Nat.factorial (2 * j) : ℕ) : ℚ) :=
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hdiv_cast]
    dsimp only [x]
    have hMsplit : (M : ℚ) ^ 24 = (M : ℚ) ^ (2 * j) * ((M : ℚ) * (M : ℚ)) ^ (12 - j) := by
      have : ((M : ℚ) * (M : ℚ)) ^ (12 - j) = (M : ℚ) ^ (2 * (12 - j)) := by
        rw [← sq, ← pow_mul]
      rw [this, ← pow_add, show 2 * j + 2 * (12 - j) = 24 by omega]
    have hk2 : ((k : ℚ) * (k : ℚ)) ^ j = (k : ℚ) ^ (2 * j) := by rw [← sq, ← pow_mul]
    rw [div_pow, hMsplit, hk2]
    have hfjne : ((Nat.factorial (2 * j) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hMpne : (M : ℚ) ^ (2 * j) ≠ 0 := pow_ne_zero _ hMne
    field_simp [hfjne, hMpne]
  · dsimp only [x]
    have hk24 : ((k : ℚ) * (k : ℚ)) ^ 12 = (k : ℚ) ^ 24 := by rw [← sq, ← pow_mul]
    rw [div_pow, hk24]
    have hM24ne : (M : ℚ) ^ 24 ≠ 0 := pow_ne_zero _ hMne
    field_simp [hf24ne, hM24ne]

end P12.KroneckerConvolucion

end
