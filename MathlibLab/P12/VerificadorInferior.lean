/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathlibLab.P12.CierreEnergia
public import MathlibLab.P12.IntegralesHiperbolicas
public import MathlibLab.P12.KroneckerConvolucion
public import MathlibLab.P12.NucleoTiendas
public import MathlibLab.P12.ParsevalAutoconv
public import MathlibLab.P12.SchurEnergia

/-!
# P12 — Verificador reflexivo Kronecker de cota inferior (de extremo a extremo)

Conecta todos los bloques analíticos (`ParsevalAutoconv`, `NucleoTiendas`,
`IntegralesHiperbolicas`, `SchurEnergia`, `CierreEnergia`, `KroneckerConvolucion`) en un
único teorema general `lower_bound_of_cert`: cualquier certificado `cert : CertInferior`
que pase `checkCert cert = true` en el kernel de Lean (`decide +kernel`) demuestra
`(cert.L : ℝ) / 2 ≤ M` para toda densidad admisible `f ∈ P11.IsAdmissible`.
-/

@[expose] public section

namespace P12.VerificadorInferior

open MeasureTheory Set P12.KroneckerConvolucion P12.NucleoTiendas P12.IntegralesHiperbolicas

/-- Certificado compacto para una cota inferior de `S = 2C` mediante mezcla de tiendas
en la malla `k / (4P)` (`α = 16`). `tents` guarda pares `(w_i, l_i)` con `w_i`
estrictamente decreciente. -/
structure CertInferior where
  P : ℕ
  lamDen : ℕ
  wDen : ℕ
  kd : ℕ
  bits : ℕ
  tents : List (ℕ × ℕ)
  w1 : List ℕ
  w2Pos : List ℕ
  w2Neg : List ℕ
  cNum : ℕ
  cDen : ℕ
  m1Int : ℕ
  q11Int : ℕ
  q12Int : ℤ
  q22Int : ℤ
  L : ℚ

/-- Coeficientes enteros `c_i = kd * (4P) * l_i / (lamDen * w_i^2)` para `buildKn`. -/
def tentCoeffs (P lamDen kd : ℕ) (tents : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  tents.map fun p => (p.1, (kd * (4 * P) * p.2) / (lamDen * p.1 * p.1))

/-- Comprueba divisibilidad exacta de todos los coeficientes del núcleo. -/
def checkDivisible (P lamDen kd : ℕ) (tents : List (ℕ × ℕ)) : Bool :=
  tents.all fun p =>
    (0 < p.2) && ((kd * (4 * P) * p.2) % (lamDen * p.1 * p.1) == 0)

/-- Producto escalar lineal `O(P)` de dos listas de naturales. -/
def dotNat : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotNat as bs

/-- Suma lineal `O(P)` de dos listas de naturales. -/
def addList : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: addList as bs

/-- Comprueba en `O(P)` que `v2p[k] ≥ v2n[k]` y
`coshPolyNum M k * wDenKd ≤ (v2p[k] - v2n[k]) * denPoly`. -/
def checkV2Nodes (M wDenKd denPoly : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | k, vp :: vps, vn :: vns =>
      (vn ≤ vp) &&
      (coshPolyNum M k * wDenKd ≤ (vp - vn) * denPoly) &&
      checkV2Nodes M wDenKd denPoly (k + 1) vps vns
  | _, _, _ => false

/-- Suma `nk = ∑_{i,j} m_i m_j (1 - min(a,b)/(3 max(a,b))) / max(a,b)` en `ℚ`. -/
def nkRational (P lamDen : ℕ) (tents : List (ℕ × ℕ)) : ℚ :=
  let grid : ℚ := (4 * P : ℚ)
  let terms := tents.map fun p =>
    let wi : ℚ := (p.1 : ℚ) / grid
    let mi : ℚ := (p.2 : ℚ) / (lamDen : ℚ)
    (tents.map fun q =>
      let wj : ℚ := (q.1 : ℚ) / grid
      let mj : ℚ := (q.2 : ℚ) / (lamDen : ℚ)
      mi * mj * (1 - min wi wj / (3 * max wi wj)) / max wi wj).sum
  terms.sum

/-- Cota inferior racional `cross_lo ≤ ∑_i m_i * 2 * (cosh(16 w_i) - 1) / (16 w_i)^2`. -/
def crossLoRational (P lamDen : ℕ) (tents : List (ℕ × ℕ)) : ℚ :=
  let grid : ℚ := (4 * P : ℚ)
  (tents.map fun p =>
    let wi : ℚ := (p.1 : ℚ) / grid
    let mi : ℚ := (p.2 : ℚ) / (lamDen : ℚ)
    let x : ℚ := 16 * wi
    mi * (2 * (coshPartialQ x 12 - 1) / (x ^ 2))).sum

/-- Recorrido único sobre `(w1, v1)`: comprueba `m1Int ≤ v1[k]` y acumula `dotNat w1 v1`. -/
def scanV1Aux (m1Int : ℕ) : List ℕ → List ℕ → ℕ → Option ℕ
  | [], [], acc => some acc
  | a :: as, b :: bs, acc =>
      if m1Int ≤ b then scanV1Aux m1Int as bs (acc + a * b) else none
  | _, _, _ => none

/-- Recorrido único sobre `(w1, w2Pos, w2Neg, v2p, v2n)`: comprueba todos los nodos `v2`
y acumula simultáneamente `q12Int` y `q22Int` (evita re-evaluar Kronecker en el kernel). -/
def scanV2Aux (M wDenKd denPoly : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℤ → ℤ → Option (ℤ × ℤ)
  | _, [], [], [], [], [], acc12, acc22 => some (acc12, acc22)
  | k, a1 :: a1s, a2p :: a2ps, a2n :: a2ns, vp :: vps, vn :: vns, acc12, acc22 =>
      if (vn ≤ vp) && (coshPolyNum M k * wDenKd ≤ (vp - vn) * denPoly) then
        let dv : ℤ := (vp : ℤ) - (vn : ℤ)
        let d2 : ℤ := (a2p : ℤ) - (a2n : ℤ)
        scanV2Aux M wDenKd denPoly (k + 1) a1s a2ps a2ns vps vns
          (acc12 + (a1 : ℤ) * dv) (acc22 + d2 * dv)
      else none
  | _, _, _, _, _, _, _, _ => none

/-- Comprobación escalar en `ℚ` del complemento de Schur y cierre por varianza
(evalúa `nk` y `crossLo` una sola vez). -/
def checkScalar (cNum cDen m1Int wDen kd : ℕ)
    (q11Int q12Int q22Int : ℤ) (nk crossLo L : ℚ) : Bool :=
  let qDen : ℚ := ((wDen * wDen * kd : ℕ) : ℚ)
  let q11 : ℚ := (q11Int : ℚ) / qDen
  let q12 : ℚ := (q12Int : ℚ) / qDen
  let q22 : ℚ := (q22Int : ℚ) / qDen
  let c : ℚ := (cNum : ℚ) / (cDen : ℚ)
  let m1 : ℚ := (m1Int : ℚ) / ((wDen * kd : ℕ) : ℚ)
  let det : ℚ := q11 * q22 - q12 ^ 2
  let num : ℚ := 1 - c * q22
  let den : ℚ := q11 - c * det
  if !(0 < det && 0 < num && 0 < den) then false
  else
    let E : ℚ := m1 ^ 2 * num / den
    let sh8Lo : ℚ := sinhPartialQ 8 28
    let sh8Hi : ℚ := sinhUpperQ 8 28
    let sh16Hi : ℚ := sinhUpperQ 16 44
    let muLo : ℚ := 1 - c * sh8Hi / 8
    let muHi : ℚ := 1 - c * sh8Lo / 8
    let normHi : ℚ := nk - 2 * c * crossLo + c ^ 2 * (1 / 2 + sh16Hi / 32)
    let varHi : ℚ := normHi - muLo ^ 2
    (0 < muLo) && (0 < E - L - muHi) &&
    ((L - 1) * varHi < (E - L - muHi) ^ 2)

/-- Multiplicación simétrica exacta `v = M_K w` por Kronecker recortado `O(P log P)`
para `w ≥ 0`. -/
def matvecKronecker (B P : ℕ) (pKs pKrev : ℕ) (w : List ℕ) : List ℕ :=
  let pw := packFast B w
  let bp := B ^ P
  let bp1 := B * bp
  let corr := unpackTree B (P + 1) (((pw * pKs) / bp) % bp1)
  let conv := (unpackTree B (P + 1) (((pw * pKrev) / bp) % bp1)).reverse
  addList corr conv

/-- Verificador booleano completo del certificado `cert` (apto para `decide +kernel`). -/
def checkCert (cert : CertInferior) : Bool :=
  let P := cert.P
  let M := P / 4
  if !(0 < M && 4 * M == P && 0 < cert.lamDen && 0 < cert.wDen && 0 < cert.kd &&
      0 < cert.cNum && 0 < cert.cDen && 0 < cert.m1Int) then false
  else if !(cert.w1.length == P + 1 && cert.w2Pos.length == P + 1 &&
      cert.w2Neg.length == P + 1) then false
  else if !(strictlyDescLe P cert.tents && checkDivisible P cert.lamDen cert.kd cert.tents) then
    false
  else if !((cert.tents.map Prod.snd).sum == cert.lamDen) then false
  else
    let wc := tentCoeffs P cert.lamDen cert.kd cert.tents
    let kn := buildKn P wc
    let maxW := max (maxList cert.w1) (max (maxList cert.w2Pos) (maxList cert.w2Neg))
    let maxK := maxList kn
    let B := 2 ^ cert.bits
    if !((P + 1) * (maxW * maxK) < B) then false
    else
      let ks := kn.tail.reverse ++ kn
      let krev := List.replicate P 0 ++ kn.reverse
      let pKs := packFast B ks
      let pKrev := packFast B krev
      let v1 := matvecKronecker B P pKs pKrev cert.w1
      if !(scanV1Aux cert.m1Int cert.w1 v1 0 == some cert.q11Int) then false
      else
        let v2p := matvecKronecker B P pKs pKrev cert.w2Pos
        let v2n := matvecKronecker B P pKs pKrev cert.w2Neg
        if !(scanV2Aux M (cert.wDen * cert.kd) (coshPolyDen M) 0
            cert.w1 cert.w2Pos cert.w2Neg v2p v2n 0 0 ==
            some (cert.q12Int, cert.q22Int)) then false
        else
          checkScalar cert.cNum cert.cDen cert.m1Int cert.wDen cert.kd
            (cert.q11Int : ℤ) cert.q12Int cert.q22Int
            (nkRational P cert.lamDen cert.tents)
            (crossLoRational P cert.lamDen cert.tents)
            cert.L

/-! ### Lemas de especificación de listas y puentes hacia `ℝ` -/

private theorem checkScalar_spec {cNum cDen m1Int wDen kd : ℕ}
    {q11Int q12Int q22Int : ℤ} {nk crossLo L : ℚ}
    (h : checkScalar cNum cDen m1Int wDen kd q11Int q12Int q22Int nk crossLo L = true) :
    let qDen : ℚ := ((wDen * wDen * kd : ℕ) : ℚ)
    let q11 : ℚ := (q11Int : ℚ) / qDen
    let q12 : ℚ := (q12Int : ℚ) / qDen
    let q22 : ℚ := (q22Int : ℚ) / qDen
    let c : ℚ := (cNum : ℚ) / (cDen : ℚ)
    let m1 : ℚ := (m1Int : ℚ) / ((wDen * kd : ℕ) : ℚ)
    let det : ℚ := q11 * q22 - q12 ^ 2
    let num : ℚ := 1 - c * q22
    let den : ℚ := q11 - c * det
    let E : ℚ := m1 ^ 2 * num / den
    let muLo : ℚ := 1 - c * sinhUpperQ 8 28 / 8
    let muHi : ℚ := 1 - c * sinhPartialQ 8 28 / 8
    let normHi : ℚ := nk - 2 * c * crossLo + c ^ 2 * (1 / 2 + sinhUpperQ 16 44 / 32)
    let varHi : ℚ := normHi - muLo ^ 2
    0 < det ∧ 0 < num ∧ 0 < den ∧ 0 < muLo ∧
      0 < E - L - muHi ∧ (L - 1) * varHi < (E - L - muHi) ^ 2 := by
  unfold checkScalar at h
  dsimp only at h
  split_ifs at h with h0
  simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at h0 h
  exact ⟨h0.1.1, h0.1.2, h0.2, h.1.1, h.1.2, h.2⟩

private theorem scanV1Aux_spec (m1Int : ℕ) :
    ∀ (a b : List ℕ) (acc res : ℕ),
      scanV1Aux m1Int a b acc = some res →
      a.length = b.length ∧ (∀ x ∈ b, m1Int ≤ x) ∧ res = acc + dotNat a b := by
  intro a
  induction a with
  | nil =>
      intro b acc res h
      cases b with
      | nil =>
          simp only [scanV1Aux, Option.some.injEq] at h
          exact ⟨rfl, fun _ hz => (List.not_mem_nil hz).elim, by simp [dotNat, h]⟩
      | cons _ _ => simp [scanV1Aux] at h
  | cons x xs ih =>
      intro b acc res h
      cases b with
      | nil => simp [scanV1Aux] at h
      | cons y ys =>
          simp only [scanV1Aux] at h
          split_ifs at h with hle
          obtain ⟨hlen, hall, hres⟩ := ih ys (acc + x * y) res h
          refine ⟨by simp [hlen], ?_, by simp only [dotNat]; omega⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hle
          · exact hall z hz'

private theorem scanV2Aux_spec (M wDenKd denPoly : ℕ) :
    ∀ (k₀ : ℕ) (a1 a2p a2n vp vn : List ℕ) (acc12 acc22 r12 r22 : ℤ),
      scanV2Aux M wDenKd denPoly k₀ a1 a2p a2n vp vn acc12 acc22 = some (r12, r22) →
      vp.length = vn.length ∧
        (∀ i, i < vp.length →
          vn.getD i 0 ≤ vp.getD i 0 ∧
          coshPolyNum M (k₀ + i) * wDenKd ≤ (vp.getD i 0 - vn.getD i 0) * denPoly) ∧
        r12 = acc12 + ((dotNat a1 vp : ℤ) - (dotNat a1 vn : ℤ)) ∧
        r22 = acc22 + (((dotNat a2p vp : ℤ) - (dotNat a2p vn : ℤ)) -
          ((dotNat a2n vp : ℤ) - (dotNat a2n vn : ℤ))) := by
  intro k₀ a1
  induction a1 generalizing k₀ with
  | nil =>
      intro a2p a2n vp vn acc12 acc22 r12 r22 h
      cases a2p <;> cases a2n <;> cases vp <;> cases vn <;>
        simp only [scanV2Aux, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
        by simp [dotNat, h.1], by simp [dotNat, h.2]⟩
  | cons x1 xs1 ih =>
      intro a2p a2n vp vn acc12 acc22 r12 r22 h
      cases a2p with
      | nil => simp [scanV2Aux] at h
      | cons x2p xs2p =>
          cases a2n with
          | nil => simp [scanV2Aux] at h
          | cons x2n xs2n =>
              cases vp with
              | nil => simp [scanV2Aux] at h
              | cons yp yps =>
                  cases vn with
                  | nil => simp [scanV2Aux] at h
                  | cons yn yns =>
                      simp only [scanV2Aux] at h
                      split_ifs at h with hc
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                      obtain ⟨hlen, hnodes, hr12, hr22⟩ :=
                        ih (k₀ + 1) xs2p xs2n yps yns _ _ r12 r22 h
                      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
                      · intro i hi
                        cases i with
                        | zero => simpa using hc
                        | succ i =>
                            have hi' : i < yps.length := by simp at hi; omega
                            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                              hnodes i hi'
                      · simp only [dotNat, Nat.cast_add, Nat.cast_mul] at hr12 ⊢
                        linarith
                      · simp only [dotNat, Nat.cast_add, Nat.cast_mul] at hr22 ⊢
                        linarith

private theorem integrable_finset_sum' {ι : Type*} (s : Finset ι)
    {μ : Measure ℝ} {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x => ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a t, F i x) =
          (fun x => F a x + ∑ i ∈ t, F i x) := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hF a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {ι : Type*} (s : Finset ι)
    {μ : Measure ℝ} {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (∫ x, (∑ i ∈ s, F i x) ∂μ) = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a t, F i x) =
          (fun x => F a x + ∑ i ∈ t, F i x) := by
        funext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha, integral_add (hF a (Finset.mem_insert_self a t))
        (integrable_finset_sum' t fun i hi => hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private theorem dotNat_eq_sum {a b : List ℕ} (h : a.length = b.length) :
    dotNat a b = ∑ j : Fin a.length, a.getD j.val 0 * b.getD j.val 0 := by
  induction a generalizing b with
  | nil => cases b <;> simp [dotNat] at h ⊢
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp only [dotNat, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
            List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
          rw [ih h]

private theorem dotNat_eq_sum_real {a b : List ℕ} {n : ℕ}
    (ha : a.length = n) (hb : b.length = n) :
    (dotNat a b : ℝ) = ∑ p : Fin n, (a.getD p.val 0 : ℝ) * (b.getD p.val 0 : ℝ) := by
  subst ha
  rw [dotNat_eq_sum hb.symm]
  push_cast
  rfl

private theorem addList_length {a b : List ℕ} (h : a.length = b.length) :
    (addList a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [addList] at h ⊢
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [addList, ih h]

private theorem addList_getD {a b : List ℕ} (h : a.length = b.length) (k : ℕ) (hk : k < a.length) :
    (addList a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp at hk
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          cases k with
          | zero => simp [addList]
          | succ k =>
              simp only [addList, List.getD_cons_succ]
              exact ih h k (by simp at hk; omega)

private theorem checkV2Nodes_spec (M wDenKd denPoly : ℕ) :
    ∀ (k₀ : ℕ) (vp vn : List ℕ),
      checkV2Nodes M wDenKd denPoly k₀ vp vn = true →
      vp.length = vn.length ∧
        ∀ i, i < vp.length →
          vn.getD i 0 ≤ vp.getD i 0 ∧
          coshPolyNum M (k₀ + i) * wDenKd ≤ (vp.getD i 0 - vn.getD i 0) * denPoly := by
  intro k₀ vp vn h
  induction vp generalizing k₀ vn with
  | nil =>
      cases vn with
      | nil => simp
      | cons _ _ => simp [checkV2Nodes] at h
  | cons x xs ih =>
      cases vn with
      | nil => simp [checkV2Nodes] at h
      | cons y ys =>
          simp only [checkV2Nodes, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hlen, hrest⟩ := ih (k₀ + 1) ys h.2
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using h.1
          | succ i =>
              have hi' : i < xs.length := by simp at hi; omega
              have hr := hrest i hi'
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem strictlyDescLe_map_fst {bound : ℕ} {tents : List (ℕ × ℕ)} (f : ℕ × ℕ → ℕ)
    (h : strictlyDescLe bound tents = true) :
    strictlyDescLe bound (tents.map fun p => (p.1, f p)) = true := by
  induction tents generalizing bound with
  | nil => simp [strictlyDescLe]
  | cons p rest ih =>
      rcases p with ⟨w, l⟩
      simp only [List.map_cons, strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem kn_tail_rev_append_getD {P : ℕ} {kn : List ℕ} (hlen : kn.length = P + 1)
    (t : ℕ) :
    (kn.tail.reverse ++ kn).getD t 0 = kn.getD (Int.natAbs ((t : ℤ) - (P : ℤ))) 0 := by
  have htlen : kn.tail.length = P := by simp [hlen]
  have hrlen : kn.tail.reverse.length = P := by simp [htlen]
  by_cases hlt : t < P
  · have hlt_rev : t < kn.tail.reverse.length := by omega
    have h1 : (kn.tail.reverse ++ kn).getD t 0 = kn.tail.reverse.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_rev]
    rw [h1]
    have h2 : kn.tail.reverse.getD t 0 = kn.tail.getD (P - 1 - t) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : t < kn.tail.length),
        htlen]
    rw [h2]
    have h3 : kn.tail.getD (P - 1 - t) 0 = kn.getD (P - t) 0 := by
      cases kn with
      | nil => simp at hlen
      | cons a as =>
          have hsub : P - t = (P - 1 - t) + 1 := by omega
          rw [hsub]
          simp
    rw [h3]
    have habs : Int.natAbs ((t : ℤ) - (P : ℤ)) = P - t := by omega
    rw [habs]
  · have hge : kn.tail.reverse.length ≤ t := by omega
    have h1 : (kn.tail.reverse ++ kn).getD t 0 = kn.getD (t - P) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hrlen]
    rw [h1]
    have habs : Int.natAbs ((t : ℤ) - (P : ℤ)) = t - P := by omega
    rw [habs]

private theorem krev_getD {P : ℕ} {kn : List ℕ} (hlen : kn.length = P + 1)
    (t : ℕ) (ht : t < 2 * P + 1) :
    (List.replicate P 0 ++ kn.reverse).getD t 0 =
      if P ≤ t then kn.getD (2 * P - t) 0 else 0 := by
  have hrepl : (List.replicate P 0).length = P := List.length_replicate
  by_cases hge : P ≤ t
  · simp only [hge, ↓reduceIte]
    have hge_r : (List.replicate P 0).length ≤ t := by omega
    have h1 : (List.replicate P 0 ++ kn.reverse).getD t 0 = kn.reverse.getD (t - P) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge_r, hrepl]
    rw [h1]
    have hlt2 : t - P < kn.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hlt2, hlen]
    congr 2; omega
  · simp only [hge, ↓reduceIte]
    have hlt : t < (List.replicate P 0).length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, show t < P by omega]

private theorem strictlyDescLe_all_le {bound : ℕ} {wc : List (ℕ × ℕ)}
    (h : strictlyDescLe bound wc = true) :
    ∀ p ∈ wc, p.1 ≤ bound := by
  induction wc generalizing bound with
  | nil => intro p hp; simp at hp
  | cons a rest ih =>
      rcases a with ⟨w, c⟩
      simp only [strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1.1
      · exact (ih h.2 p hp').trans (by omega)

private theorem strictlyDescLe_all_pos {bound : ℕ} {wc : List (ℕ × ℕ)}
    (h : strictlyDescLe bound wc = true) :
    ∀ p ∈ wc, 0 < p.1 := by
  induction wc generalizing bound with
  | nil => intro p hp; simp at hp
  | cons a rest ih =>
      rcases a with ⟨w, c⟩
      simp only [strictlyDescLe, Bool.and_eq_true, decide_eq_true_eq] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1.2
      · exact ih h.2 p hp'

private theorem knSpec_zero_of_all_le {wc : List (ℕ × ℕ)} {k : ℕ}
    (h : ∀ p ∈ wc, p.1 ≤ k) : knSpec wc k = 0 := by
  induction wc with
  | nil => simp [knSpec]
  | cons p rest ih =>
      have hp : p.1 ≤ k := h p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 ≤ k := fun q hq => h q (List.mem_cons_of_mem _ hq)
      have h1 : knSpec (p :: rest) k = p.2 * (p.1 - k) + knSpec rest k := rfl
      rw [h1, Nat.sub_eq_zero_of_le hp, mul_zero, zero_add, ih hrest]

private theorem maxList_append (l₁ l₂ : List ℕ) :
    maxList (l₁ ++ l₂) = max (maxList l₁) (maxList l₂) := by
  induction l₁ with
  | nil => simp [maxList]
  | cons x xs ih => simp [maxList, ih, max_assoc]

private theorem maxList_reverse (l : List ℕ) : maxList l.reverse = maxList l := by
  induction l with
  | nil => simp [maxList]
  | cons x xs ih => simp [List.reverse_cons, maxList_append, maxList, ih, max_comm]

private theorem maxList_tail_le (l : List ℕ) : maxList l.tail ≤ maxList l := by
  cases l with
  | nil => simp [maxList]
  | cons x xs => simp [maxList]

private theorem maxList_replicate_zero (n : ℕ) : maxList (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [maxList]
  | succ n ih => simp [List.replicate_succ, maxList, ih]

/-- Exactitud de `matvecKronecker`: produce el vector exacto
`v[k] = ∑_{j=0}^P w[j] * (knSpec wc |k - j| + knSpec wc (k + j))`. -/
private theorem matvecKronecker_spec {B P : ℕ} (hB : 0 < B)
    (wc : List (ℕ × ℕ)) (hdesc : strictlyDescLe P wc = true)
    (w : List ℕ) (hw_len : w.length = P + 1)
    (hbound : (P + 1) * (maxList w * maxList (buildKn P wc)) < B) :
    let kn := buildKn P wc
    let ks := kn.tail.reverse ++ kn
    let krev := List.replicate P 0 ++ kn.reverse
    let v := matvecKronecker B P (packFast B ks) (packFast B krev) w
    v.length = P + 1 ∧
      ∀ k : Fin (P + 1),
        v.getD k.val 0 =
          ∑ j : Fin (P + 1), w.getD j.val 0 *
            (knSpec wc (Int.natAbs ((k.val : ℤ) - (j.val : ℤ))) + knSpec wc (k.val + j.val)) := by
  intro kn ks krev v
  have hkn_spec : kn = List.ofFn (fun i : Fin (P + 1) => knSpec wc i.val) :=
    buildKn_eq_spec P wc hdesc
  have hkn_len : kn.length = P + 1 := by simp [hkn_spec]
  have hks_len : ks.length = 2 * P + 1 := by
    dsimp only [ks]; simp [hkn_len]; omega
  have hkrev_len : krev.length = 2 * P + 1 := by
    dsimp only [krev]; simp [hkn_len]; omega
  have hks_max : maxList ks ≤ maxList kn := by
    dsimp only [ks]
    rw [maxList_append, maxList_reverse]
    exact max_le (maxList_tail_le kn) le_rfl
  have hkrev_max : maxList krev ≤ maxList kn := by
    dsimp only [krev]
    rw [maxList_append, maxList_replicate_zero, maxList_reverse]
    simp
  have hlen_sum1 : w.length + ks.length - 1 = 3 * P + 1 := by omega
  have hlen_sum2 : w.length + krev.length - 1 = 3 * P + 1 := by omega
  have hcorr_eq :
      unpackTree B (P + 1) (((packFast B w * packFast B ks) / B ^ P) % (B * B ^ P)) =
        ((listConv w ks).drop P).take (P + 1) := by
    rw [← pow_succ']
    refine kronecker_conv_slice_eq hB w ks P (P + 1) (by omega) (by omega) (by omega) fun t _ => ?_
    have h1 := convCoeff_le_mul_max w ks t
    have h2 : w.length * (maxList w * maxList ks) ≤ (P + 1) * (maxList w * maxList kn) := by
      rw [hw_len]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hks_max)
    exact lt_of_le_of_lt (h1.trans h2) hbound
  have hconv_eq :
      unpackTree B (P + 1) (((packFast B w * packFast B krev) / B ^ P) % (B * B ^ P)) =
        ((listConv w krev).drop P).take (P + 1) := by
    rw [← pow_succ']
    refine kronecker_conv_slice_eq hB w krev P (P + 1) (by omega) (by omega)
      (by omega) fun t _ => ?_
    have h1 := convCoeff_le_mul_max w krev t
    have h2 : w.length * (maxList w * maxList krev) ≤ (P + 1) * (maxList w * maxList kn) := by
      rw [hw_len]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkrev_max)
    exact lt_of_le_of_lt (h1.trans h2) hbound
  have hlc1_len : (listConv w ks).length = 3 * P + 1 := by simp [listConv, hlen_sum1]
  have hlc2_len : (listConv w krev).length = 3 * P + 1 := by simp [listConv, hlen_sum2]
  set corr := ((listConv w ks).drop P).take (P + 1)
  set conv := (((listConv w krev).drop P).take (P + 1)).reverse
  have hv_eq : v = addList corr conv := by
    dsimp only [v, matvecKronecker]
    rw [hcorr_eq, hconv_eq]
  have hcorr_len : corr.length = P + 1 := by simp [corr, hlc1_len]; omega
  have hconv_len : conv.length = P + 1 := by simp [conv, hlc2_len]; omega
  refine ⟨by rw [hv_eq, addList_length (by omega), hcorr_len], fun k => ?_⟩
  rw [hv_eq, addList_getD (by omega) k.val (by omega)]
  have hkn_get : ∀ t, t ≤ P → kn.getD t 0 = knSpec wc t := by
    intro t ht
    rw [hkn_spec]
    have ht' : t < P + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [ht']
  have hcorr_k : corr.getD k.val 0 =
      ∑ j : Fin (P + 1), w.getD j.val 0 * knSpec wc (Int.natAbs ((k.val : ℤ) - (j.val : ℤ))) := by
    have hk_lt : k.val < P + 1 := k.isLt
    have h1 : corr.getD k.val 0 = (listConv w ks).getD (P + k.val) 0 := by
      dsimp only [corr]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hk_lt]
    rw [h1]
    have hidx : P + k.val < w.length + ks.length - 1 := by omega
    have h2 : (listConv w ks).getD (P + k.val) 0 = convCoeff w ks (P + k.val) := by
      simp [listConv, List.getD_eq_getElem?_getD, hidx]
    rw [h2]
    unfold convCoeff
    rw [hw_len, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcond : j.val ≤ P + k.val ∧ P + k.val - j.val < ks.length := by omega
    simp only [hcond, and_self, ↓reduceIte]
    rw [kn_tail_rev_append_getD hkn_len (P + k.val - j.val)]
    have habs : Int.natAbs (((P + k.val - j.val : ℕ) : ℤ) - (P : ℤ)) =
        Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) := by omega
    rw [habs, hkn_get _ (by omega)]
  have hconv_k : conv.getD k.val 0 =
      ∑ j : Fin (P + 1), w.getD j.val 0 * knSpec wc (k.val + j.val) := by
    have hk_lt : k.val < P + 1 := k.isLt
    set slice := ((listConv w krev).drop P).take (P + 1)
    have hsl_len : slice.length = P + 1 := by simp [slice, hlc2_len]; omega
    have hconv_rev : conv = slice.reverse := rfl
    have h1 : conv.getD k.val 0 = slice.getD (P - k.val) 0 := by
      rw [hconv_rev, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by omega : k.val < slice.length), hsl_len, Nat.add_sub_cancel]
    have h2 : slice.getD (P - k.val) 0 = (listConv w krev).getD (2 * P - k.val) 0 := by
      dsimp only [slice]
      have hltp : P - k.val < P + 1 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hltp, ↓reduceIte,
        List.getElem?_drop]
      congr 2; omega
    rw [h1, h2]
    have hidx : 2 * P - k.val < w.length + krev.length - 1 := by omega
    have h3 : (listConv w krev).getD (2 * P - k.val) 0 = convCoeff w krev (2 * P - k.val) := by
      simp [listConv, List.getD_eq_getElem?_getD, hidx]
    rw [h3]
    unfold convCoeff
    rw [hw_len, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcond : j.val ≤ 2 * P - k.val ∧ 2 * P - k.val - j.val < krev.length := by omega
    simp only [hcond, and_self, ↓reduceIte]
    rw [krev_getD hkn_len (2 * P - k.val - j.val) (by omega)]
    by_cases hsum : k.val + j.val ≤ P
    · have hge : P ≤ 2 * P - k.val - j.val := by omega
      simp only [hge, ↓reduceIte]
      have hsub : 2 * P - (2 * P - k.val - j.val) = k.val + j.val := by omega
      rw [hsub, hkn_get _ hsum]
    · have hlt : ¬ (P ≤ 2 * P - k.val - j.val) := by omega
      simp only [hlt, ↓reduceIte, mul_zero]
      have hzero : knSpec wc (k.val + j.val) = 0 := by
        refine knSpec_zero_of_all_le fun p hp => ?_
        have hple := strictlyDescLe_all_le hdesc p hp
        omega
      rw [hzero, mul_zero]
  rw [hcorr_k, hconv_k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Teorema maestro de certificación de extremo a extremo:
si `checkCert cert = true`, entonces `(cert.L : ℝ) / 2 ≤ M` para toda densidad admisible
`f ∈ P11.IsAdmissible` con `f * f ≤ᵐ M`. -/
theorem lower_bound_of_cert (cert : CertInferior) (hcheck : checkCert cert = true)
    {f : ℝ → ℝ} (hf : P11.IsAdmissible f)
    {M : ℝ} (hM : ∀ᵐ t ∂volume, P09.Continuo.convCont f f t ≤ M) :
    (cert.L : ℝ) / 2 ≤ M := by
  -- Desempaquetar todas las comprobaciones booleanas de `checkCert cert = true`
  set P := cert.P
  set M4 := P / 4
  unfold checkCert at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with h1 h2 h3 h4 h5 h6 h7
  · -- Todas las guardas pasaron; extraer cada hipótesis
    simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_false] at h1 h2 h3 h4 h5 h6 h7
    obtain ⟨⟨⟨⟨⟨⟨⟨hM4_pos, hP4⟩, hlam_pos⟩, hwDen_pos⟩, hkd_pos⟩, hcNum_pos⟩, hcDen_pos⟩,
      hm1_pos⟩ := h1
    obtain ⟨⟨hw1_len, hw2p_len⟩, hw2n_len⟩ := h2
    obtain ⟨hdesc, hdiv⟩ := h3
    change 0 < M4 at hM4_pos
    change 4 * M4 = P at hP4
    change cert.w1.length = P + 1 at hw1_len
    change cert.w2Pos.length = P + 1 at hw2p_len
    change cert.w2Neg.length = P + 1 at hw2n_len
    have hP_pos : 0 < P := by omega
    have hB_pos : 0 < 2 ^ cert.bits := pow_pos (by norm_num) _
    set wc := tentCoeffs P cert.lamDen cert.kd cert.tents
    have hwc_desc : strictlyDescLe P wc = true := strictlyDescLe_map_fst _ hdesc
    set kn := buildKn P wc
    set B := 2 ^ cert.bits
    set ks := kn.tail.reverse ++ kn
    set krev := List.replicate P 0 ++ kn.reverse
    set pKs := packFast B ks
    set pKrev := packFast B krev
    set v1 := matvecKronecker B P pKs pKrev cert.w1
    set v2p := matvecKronecker B P pKs pKrev cert.w2Pos
    set v2n := matvecKronecker B P pKs pKrev cert.w2Neg
    obtain ⟨_, hv1_min, hq11_eq_dot⟩ := scanV1Aux_spec cert.m1Int cert.w1 v1 0 cert.q11Int h6
    simp only [Nat.zero_add] at hq11_eq_dot
    obtain ⟨_, hv2_nodes, hq12_eq_dot, hq22_eq_dot⟩ :=
      scanV2Aux_spec M4 (cert.wDen * cert.kd) (coshPolyDen M4) 0
        cert.w1 cert.w2Pos cert.w2Neg v2p v2n 0 0 cert.q12Int cert.q22Int h7
    simp only [zero_add] at hq12_eq_dot hq22_eq_dot
    set q11Int : ℤ := (cert.q11Int : ℤ)
    set q12Int : ℤ := cert.q12Int
    set q22Int : ℤ := cert.q22Int
    set nkQ : ℚ := nkRational P cert.lamDen cert.tents
    set crossLoQ : ℚ := crossLoRational P cert.lamDen cert.tents
    have hsc : checkScalar cert.cNum cert.cDen cert.m1Int cert.wDen cert.kd
        q11Int q12Int q22Int nkQ crossLoQ cert.L = true := hcheck
    clear hcheck h6 h7
    obtain ⟨hdetQ, hnumQ, hdenQ, hmuLo_pos, hGapQ, hMarginQ⟩ := checkScalar_spec hsc
    clear hsc
    -- Especificación de matvecKronecker para w1, w2Pos, w2Neg
    set maxW := max (maxList cert.w1) (max (maxList cert.w2Pos) (maxList cert.w2Neg))
    have hbw1 : (P + 1) * (maxList cert.w1 * maxList kn) < B := by
      have hle : maxList cert.w1 ≤ maxW := le_max_left _ _
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)) h5
    have hbw2p : (P + 1) * (maxList cert.w2Pos * maxList kn) < B := by
      have hle : maxList cert.w2Pos ≤ maxW := (le_max_left _ _).trans (le_max_right _ _)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)) h5
    have hbw2n : (P + 1) * (maxList cert.w2Neg * maxList kn) < B := by
      have hle : maxList cert.w2Neg ≤ maxW := (le_max_right _ _).trans (le_max_right _ _)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)) h5
    obtain ⟨hv1_len, hv1_spec⟩ :=
      matvecKronecker_spec hB_pos wc hwc_desc cert.w1 hw1_len hbw1
    obtain ⟨hv2p_len, hv2p_spec⟩ :=
      matvecKronecker_spec hB_pos wc hwc_desc cert.w2Pos hw2p_len hbw2p
    obtain ⟨hv2n_len, hv2n_spec⟩ :=
      matvecKronecker_spec hB_pos wc hwc_desc cert.w2Neg hw2n_len hbw2n
    -- Transferir la cota de la clase centrada [-1/4, 1/4] a P11.IsAdmissible vía ParsevalAutoconv
    refine P12.ParsevalAutoconv.lower_bound_admissible_of_centered hf hM ?_
    intro g M' hg_int _hg_Lp hg_nn hg_supp hg_mass hg_M
    -- Definir el núcleo continuo K = tentMix sobre Fin cert.tents.length
    set nT := cert.tents.length
    set grid : ℝ := 4 * (P : ℝ)
    have hgrid_pos : (0 : ℝ) < grid := by positivity
    let wn : Fin nT → ℕ := fun i => (cert.tents.get i).1
    let ln : Fin nT → ℕ := fun i => (cert.tents.get i).2
    let wR : Fin nT → ℝ := fun i => (wn i : ℝ) / grid
    let mR : Fin nT → ℝ := fun i => (ln i : ℝ) / (cert.lamDen : ℝ)
    let K : ℝ → ℝ := tentMix Finset.univ wR mR
    -- Propiedades básicas de las tiendas
    have hwn_bounds : ∀ i : Fin nT, 0 < wn i ∧ wn i ≤ P := fun i => by
      have hmem : cert.tents.get i ∈ cert.tents := List.get_mem _ _
      exact ⟨strictlyDescLe_all_pos hdesc _ hmem, strictlyDescLe_all_le hdesc _ hmem⟩
    have hln_pos : ∀ i : Fin nT, 0 < ln i := by
      intro i
      have hmem : cert.tents.get i ∈ cert.tents := List.get_mem _ _
      have hall := List.all_eq_true.mp hdiv _ hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      exact hall.1
    have hdvd_i : ∀ i : Fin nT,
        cert.lamDen * wn i * wn i ∣ cert.kd * (4 * P) * ln i := by
      intro i
      have hmem : cert.tents.get i ∈ cert.tents := List.get_mem _ _
      have hall := List.all_eq_true.mp hdiv _ hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      exact Nat.dvd_of_mod_eq_zero hall.2
    have hwR_pos : ∀ i : Fin nT, 0 < wR i := fun i =>
      div_pos (Nat.cast_pos.mpr (hwn_bounds i).1) hgrid_pos
    have hwR_le : ∀ i : Fin nT, wR i ≤ 1 / 2 := fun i => by
      dsimp only [wR, grid]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hle : (wn i : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hwn_bounds i).2
      linarith
    have hmR_nn : ∀ i : Fin nT, 0 ≤ mR i := fun i => by dsimp only [mR]; positivity
    have hmR_sum : (∑ i : Fin nT, mR i) = 1 := by
      dsimp only [mR]
      rw [← Finset.sum_div]
      have hsum_nat : (∑ i : Fin nT, ln i) = cert.lamDen := by
        have h1 : (∑ i : Fin nT, ln i) = (cert.tents.map Prod.snd).sum := by
          dsimp only [ln, nT]
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2; simp
        rw [h1, h4]
      have hsum_R : (∑ i : Fin nT, (ln i : ℝ)) = (cert.lamDen : ℝ) := by exact_mod_cast hsum_nat
      rw [hsum_R, div_self (by positivity)]
    -- Identificar K(t / grid) con knSpec wc t / kd
    have hK_grid : ∀ t : ℕ, K ((t : ℝ) / grid) = (knSpec wc t : ℝ) / (cert.kd : ℝ) := by
      intro t
      dsimp only [K, tentMix, wR, mR]
      have hkn_sum : (knSpec wc t : ℝ) =
          ∑ i : Fin nT, (((cert.kd * (4 * P) * ln i) / (cert.lamDen * wn i * wn i) : ℕ) : ℝ) *
            ((wn i - t : ℕ) : ℝ) := by
        have hnat : knSpec wc t =
            ∑ i : Fin nT,
              ((cert.kd * (4 * P) * ln i) / (cert.lamDen * wn i * wn i)) * (wn i - t) := by
          unfold knSpec wc tentCoeffs
          rw [List.map_map, ← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · simp [nT]
          · intro i hi1 hi2; simp [wn, ln]
        exact_mod_cast hnat
      rw [hkn_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd := hdvd_i i
      have hden_ne : ((cert.lamDen * wn i * wn i : ℕ) : ℝ) ≠ 0 := by
        have := (hwn_bounds i).1; positivity
      have hdiv_cast : (((cert.kd * (4 * P) * ln i) / (cert.lamDen * wn i * wn i) : ℕ) : ℝ) =
          ((cert.kd * (4 * P) * ln i : ℕ) : ℝ) / ((cert.lamDen * wn i * wn i : ℕ) : ℝ) :=
        Nat.cast_div hd hden_ne
      rw [hdiv_cast]
      unfold tent
      have habs : |(t : ℝ) / grid| = (t : ℝ) / grid := abs_of_nonneg (by positivity)
      rw [habs]
      by_cases hwt : t ≤ wn i
      · have hmax : max 0 ((wn i : ℝ) / grid - (t : ℝ) / grid) = ((wn i - t : ℕ) : ℝ) / grid := by
          rw [← sub_div, max_eq_right (div_nonneg (by
            have : (t : ℝ) ≤ (wn i : ℝ) := by exact_mod_cast hwt
            linarith) hgrid_pos.le), Nat.cast_sub hwt]
        rw [hmax]
        push_cast
        have hwn_ne : (wn i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hwn_bounds i).1)
        have hkd_ne : (cert.kd : ℝ) ≠ 0 := by positivity
        have hlam_ne : (cert.lamDen : ℝ) ≠ 0 := by positivity
        dsimp only [grid]
        field_simp [hwn_ne, hkd_ne, hlam_ne]
      · have hsub0 : wn i - t = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hwt)
        have hmax : max 0 ((wn i : ℝ) / grid - (t : ℝ) / grid) = 0 := by
          rw [max_eq_left]
          have : (wn i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_of_not_ge hwt)
          rw [← sub_div]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hgrid_pos.le
        rw [hsub0, hmax]
        simp
    -- Identificar symKernel K (k / grid) (j / grid) con (knSpec |k-j| + knSpec (k+j)) / kd
    have hsym_grid : ∀ k j : Fin (P + 1),
        symKernel K ((k.val : ℝ) / grid) ((j.val : ℝ) / grid) =
          ((knSpec wc (Int.natAbs ((k.val : ℤ) - (j.val : ℤ))) +
            knSpec wc (k.val + j.val) : ℕ) : ℝ) / (cert.kd : ℝ) := by
      intro k j
      unfold symKernel
      have hdiff : K ((k.val : ℝ) / grid - (j.val : ℝ) / grid) =
          K ((Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) : ℝ) / grid) := by
        rcases le_total j.val k.val with hjk | hkj
        · have habs : ((Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) =
              (k.val : ℝ) - (j.val : ℝ) := by
            have h1 : Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) = k.val - j.val := by omega
            rw [h1, Nat.cast_sub hjk]
          rw [habs, sub_div]
        · have habs : ((Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) =
              (j.val : ℝ) - (k.val : ℝ) := by
            have h1 : Int.natAbs ((k.val : ℤ) - (j.val : ℤ)) = j.val - k.val := by omega
            rw [h1, Nat.cast_sub hkj]
          rw [habs, sub_div]
          dsimp only [K]
          rw [← tentMix_even, neg_sub]
      have hsum : (k.val : ℝ) / grid + (j.val : ℝ) / grid = ((k.val + j.val : ℕ) : ℝ) / grid := by
        push_cast; rw [add_div]
      rw [hdiff, hsum, hK_grid, hK_grid]
      push_cast; rw [add_div]
    -- Pesos reales w₁R, w₂R en los nudos pts j = j / grid
    let pts : Fin (P + 1) → ℝ := fun j => (j.val : ℝ) / grid
    let w₁R : Fin (P + 1) → ℝ := fun j => (cert.w1.getD j.val 0 : ℝ) / (cert.wDen : ℝ)
    let w₂R : Fin (P + 1) → ℝ := fun j =>
      ((cert.w2Pos.getD j.val 0 : ℝ) - (cert.w2Neg.getD j.val 0 : ℝ)) / (cert.wDen : ℝ)
    -- Valores de potenciales en nudos k = v1[k] / (wDen * kd) y (v2p[k] - v2n[k]) / (wDen * kd)
    have hpot1_grid : ∀ k : Fin (P + 1),
        (∑ j : Fin (P + 1), w₁R j * symKernel K (pts k) (pts j)) =
          (v1.getD k.val 0 : ℝ) / ((cert.wDen * cert.kd : ℕ) : ℝ) := by
      intro k
      rw [hv1_spec k]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w₁R, pts]
      rw [hsym_grid k j]
      push_cast; ring
    have hpot2_grid : ∀ k : Fin (P + 1),
        (∑ j : Fin (P + 1), w₂R j * symKernel K (pts k) (pts j)) =
          ((v2p.getD k.val 0 : ℝ) - (v2n.getD k.val 0 : ℝ)) / ((cert.wDen * cert.kd : ℕ) : ℝ) := by
      intro k
      rw [hv2p_spec k, hv2n_spec k]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w₂R, pts]
      rw [hsym_grid k j]
      push_cast; ring
    -- Dominación de potenciales en todo [-1/4, 1/4]!
    set m1R : ℝ := (cert.m1Int : ℝ) / ((cert.wDen * cert.kd : ℕ) : ℝ)
    have hm1_nn : 0 ≤ m1R := by dsimp only [m1R]; positivity
    have hdom1 : ∀ x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        m1R ≤ ∑ j : Fin (P + 1), w₁R j * symKernel K x (pts j) := by
      intro x hx
      refine potential_dom_on_quarter Finset.univ wn mR P hP_pos w₁R (fun _ => m1R)
        (fun _ => rfl) (fun _ _ t _ _ => by linarith) ?_ hx
      intro k
      have hk_eq := hpot1_grid k
      change m1R ≤ ∑ j : Fin (P + 1), w₁R j * symKernel K (pts k) (pts j)
      rw [hk_eq]
      dsimp only [m1R]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hmem : v1.getD k.val 0 ∈ v1 := by
        have hklt : k.val < v1.length := by rw [hv1_len]; exact k.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
        exact List.getElem_mem hklt
      exact_mod_cast hv1_min _ hmem
    have hdom2 : ∀ x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        Real.cosh (16 * x) ≤ ∑ j : Fin (P + 1), w₂R j * symKernel K x (pts j) := by
      intro x hx
      refine potential_dom_on_quarter Finset.univ wn mR P hP_pos w₂R (fun y => Real.cosh (16 * y))
        (fun y => by rw [mul_neg, Real.cosh_neg])
        (fun a b t ht0 ht1 => by
          rw [show 16 * ((1 - t) * a + t * b) = (1 - t) * (16 * a) + t * (16 * b) by ring]
          exact cosh_le_secant (16 * a) (16 * b) ht0 ht1)
        ?_ hx
      intro k
      have hk_eq := hpot2_grid k
      change Real.cosh (16 * pts k) ≤ ∑ j : Fin (P + 1), w₂R j * symKernel K (pts k) (pts j)
      rw [hk_eq]
      have harg : 16 * pts k = (k.val : ℝ) / (M4 : ℝ) := by
        dsimp only [pts, grid]
        have hP4R : (P : ℝ) = 4 * (M4 : ℝ) := by exact_mod_cast hP4.symm
        rw [hP4R]
        have hM4ne : (M4 : ℝ) ≠ 0 := by positivity
        field_simp [hM4ne]
        ring
      rw [harg]
      have hpoly := cosh_le_coshPolyNum hM4_pos (show k.val ≤ 4 * M4 by omega)
      refine hpoly.trans ?_
      have hk_spec := hv2_nodes k.val (by rw [hv2p_len]; exact k.isLt)
      simp only [Nat.zero_add] at hk_spec
      have hden1 : (0 : ℝ) < (coshPolyDen M4 : ℝ) := by
        unfold coshPolyDen; positivity
      have hden2 : (0 : ℝ) < ((cert.wDen * cert.kd : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hnat_le : (coshPolyNum M4 k.val * (cert.wDen * cert.kd) : ℝ) ≤
          ((v2p.getD k.val 0 - v2n.getD k.val 0 : ℕ) : ℝ) * (coshPolyDen M4 : ℝ) := by
        exact_mod_cast hk_spec.2
      rw [Nat.cast_sub hk_spec.1] at hnat_le
      simpa using hnat_le
    -- Integrar las cotas de potencial contra g ≥ 0 de masa 1 para obtener u₁ ≥ m1R y u₂ ≥ y
    let eR : ℝ := ∫ x : ℝ, ∫ y : ℝ, g x * g y * symKernel K x y
    let u₁R : ℝ := ∑ j : Fin (P + 1), w₁R j * ∫ x : ℝ, g x * symKernel K x (pts j)
    let u₂R : ℝ := ∑ j : Fin (P + 1), w₂R j * ∫ x : ℝ, g x * symKernel K x (pts j)
    let q₁₁R : ℝ :=
      ∑ p : Fin (P + 1), ∑ q : Fin (P + 1), w₁R p * w₁R q * symKernel K (pts p) (pts q)
    let q₁₂R : ℝ :=
      ∑ p : Fin (P + 1), ∑ q : Fin (P + 1), w₁R p * w₂R q * symKernel K (pts p) (pts q)
    let q₂₂R : ℝ :=
      ∑ p : Fin (P + 1), ∑ q : Fin (P + 1), w₂R p * w₂R q * symKernel K (pts p) (pts q)
    let yR : ℝ := ∫ x : ℝ, g x * Real.cosh (16 * x)
    let cR : ℝ := (cert.cNum : ℝ) / (cert.cDen : ℝ)
    -- Integrabilidad auxiliar de g x * symKernel K x y
    have hK_cont : Continuous K := tentMix_continuous Finset.univ wR mR
    have hK_supp : ∀ t, t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → K t = 0 :=
      tentMix_support_half (fun i _ => hwR_le i)
    have hK_bdd : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ t : ℝ, ‖K t‖ ≤ CK := by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_bound_of_continuousOn
          hK_cont.continuousOn
      refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      · exact (hC t ht).trans (le_max_right _ _)
      · rw [hK_supp t ht, norm_zero]; exact le_max_left _ _
    obtain ⟨CK, hCK_nn, hCK⟩ := hK_bdd
    have hgxK_int : ∀ y : ℝ, Integrable (fun x : ℝ => g x * symKernel K x y) volume := by
      intro y
      refine (hg_int.const_mul (2 * CK)).mono'
        (hg_int.aestronglyMeasurable.mul
          ((hK_cont.comp (continuous_id.sub continuous_const)).add
           (hK_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hg_nn x), mul_comm (2 * CK)]
      refine mul_le_mul_of_nonneg_left ?_ (hg_nn x)
      unfold symKernel
      calc
        ‖K (x - y) + K (x + y)‖ ≤ ‖K (x - y)‖ + ‖K (x + y)‖ := norm_add_le _ _
        _ ≤ CK + CK := add_le_add (hCK _) (hCK _)
        _ = 2 * CK := by ring
    have hu_int_eq : ∀ w : Fin (P + 1) → ℝ,
        (∑ j : Fin (P + 1), w j * ∫ x : ℝ, g x * symKernel K x (pts j)) =
          ∫ x : ℝ, g x * ∑ j : Fin (P + 1), w j * symKernel K x (pts j) := by
      intro w
      have h1 : ∀ j : Fin (P + 1),
          w j * (∫ x : ℝ, g x * symKernel K x (pts j)) =
            ∫ x : ℝ, w j * (g x * symKernel K x (pts j)) := fun j => (integral_const_mul _ _).symm
      simp_rw [h1]
      have hsum_int : (∑ j : Fin (P + 1), ∫ x : ℝ, w j * (g x * symKernel K x (pts j))) =
          ∫ x : ℝ, ∑ j : Fin (P + 1), w j * (g x * symKernel K x (pts j)) := by
        symm
        exact integral_finset_sum' Finset.univ
          (fun j _ => (hgxK_int (pts j)).const_mul (w j))
      rw [hsum_int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hu1_ge : m1R ≤ u₁R := by
      dsimp only [u₁R]
      rw [hu_int_eq w₁R]
      have h1 : m1R = ∫ x : ℝ, g x * m1R := by rw [integral_mul_const, hg_mass, one_mul]
      rw [h1]
      refine integral_mono (hg_int.mul_const m1R) ?_ fun x => ?_
      · have hEq : (fun x : ℝ => g x * ∑ j : Fin (P + 1), w₁R j * symKernel K x (pts j)) =
            fun x => ∑ j : Fin (P + 1), w₁R j * (g x * symKernel K x (pts j)) := by
          funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hEq]
        exact integrable_finset_sum' Finset.univ
          (fun j _ => (hgxK_int (pts j)).const_mul (w₁R j))
      · by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
        · exact mul_le_mul_of_nonneg_left (hdom1 x hx) (hg_nn x)
        · rw [hg_supp x hx, zero_mul, zero_mul]
    have hy_nn : 0 ≤ yR := integral_nonneg fun x => mul_nonneg (hg_nn x) (Real.cosh_pos _).le
    have hy_le_u2 : yR ≤ u₂R := by
      dsimp only [yR, u₂R]
      rw [hu_int_eq w₂R]
      have hch_int : Integrable (fun x : ℝ => g x * Real.cosh (16 * x)) volume := by
        refine (hg_int.const_mul (Real.exp 4)).mono'
          (hg_int.aestronglyMeasurable.mul
            (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
        · rw [norm_mul, Real.norm_of_nonneg (hg_nn x),
            Real.norm_of_nonneg (Real.cosh_pos _).le, mul_comm (Real.exp 4)]
          refine mul_le_mul_of_nonneg_left ?_ (hg_nn x)
          rw [Real.cosh_eq]
          have h1 : Real.exp (16 * x) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith [hx.2])
          have h2 : Real.exp (-(16 * x)) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith [hx.1])
          linarith
        · rw [hg_supp x hx, zero_mul, norm_zero, mul_zero]
      refine integral_mono hch_int ?_ fun x => ?_
      · have hEq : (fun x : ℝ => g x * ∑ j : Fin (P + 1), w₂R j * symKernel K x (pts j)) =
            fun x => ∑ j : Fin (P + 1), w₂R j * (g x * symKernel K x (pts j)) := by
          funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hEq]
        exact integrable_finset_sum' Finset.univ
          (fun j _ => (hgxK_int (pts j)).const_mul (w₂R j))
      · by_cases hx : x ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)
        · exact mul_le_mul_of_nonneg_left (hdom2 x hx) (hg_nn x)
        · rw [hg_supp x hx, zero_mul, zero_mul]
    -- Identificar q₁₁R, q₁₂R, q₂₂R con sus valores racionales exactos del verificador!
    let qDenQ : ℚ := ((cert.wDen * cert.wDen * cert.kd : ℕ) : ℚ)
    let q11Q : ℚ := (q11Int : ℚ) / qDenQ
    let q12Q : ℚ := (q12Int : ℚ) / qDenQ
    let q22Q : ℚ := (q22Int : ℚ) / qDenQ
    have hq11_eq : q₁₁R = (q11Q : ℝ) := by
      dsimp only [q₁₁R, q11Q, qDenQ, q11Int]
      rw [hq11_eq_dot]
      push_cast
      rw [dotNat_eq_sum_real hw1_len hv1_len, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp_sum : (∑ q : Fin (P + 1), w₁R p * w₁R q * symKernel K (pts p) (pts q)) =
          w₁R p * ∑ q : Fin (P + 1), w₁R q * symKernel K (pts p) (pts q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hp_sum, hpot1_grid p]
      dsimp only [w₁R]
      push_cast; ring
    have hq12_eq : q₁₂R = (q12Q : ℝ) := by
      dsimp only [q₁₂R, q12Q, qDenQ]
      rw [hq12_eq_dot]
      push_cast
      rw [dotNat_eq_sum_real hw1_len hv2p_len, dotNat_eq_sum_real hw1_len hv2n_len,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp_sum : (∑ q : Fin (P + 1), w₁R p * w₂R q * symKernel K (pts p) (pts q)) =
          w₁R p * ∑ q : Fin (P + 1), w₂R q * symKernel K (pts p) (pts q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hp_sum, hpot2_grid p]
      dsimp only [w₁R]
      push_cast; ring
    have hq22_eq : q₂₂R = (q22Q : ℝ) := by
      dsimp only [q₂₂R, q22Q, qDenQ]
      rw [hq22_eq_dot]
      push_cast
      rw [dotNat_eq_sum_real hw2p_len hv2p_len, dotNat_eq_sum_real hw2p_len hv2n_len,
        dotNat_eq_sum_real hw2n_len hv2p_len, dotNat_eq_sum_real hw2n_len hv2n_len,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp_sum : (∑ q : Fin (P + 1), w₂R p * w₂R q * symKernel K (pts p) (pts q)) =
          w₂R p * ∑ q : Fin (P + 1), w₂R q * symKernel K (pts p) (pts q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hp_sum, hpot2_grid p]
      dsimp only [w₂R]
      push_cast; ring
    -- Aplicar P12.SchurEnergia.energy_lower_of_gram!
    let cQ : ℚ := (cert.cNum : ℚ) / (cert.cDen : ℚ)
    let m1Q : ℚ := (cert.m1Int : ℚ) / ((cert.wDen * cert.kd : ℕ) : ℚ)
    let detQ : ℚ := q11Q * q22Q - q12Q ^ 2
    let numQ : ℚ := 1 - cQ * q22Q
    let denQ : ℚ := q11Q - cQ * detQ
    let EQ : ℚ := m1Q ^ 2 * numQ / denQ
    have hSchur : (EQ : ℝ) ≤ eR - cR * yR ^ 2 := by
      have hEQ_R : (EQ : ℝ) =
          m1R ^ 2 * (1 - cR * q₂₂R) / (q₁₁R - cR * (q₁₁R * q₂₂R - q₁₂R ^ 2)) := by
        rw [hq11_eq, hq12_eq, hq22_eq]
        dsimp only [EQ, m1Q, numQ, denQ, detQ, m1R, cQ, cR]
        push_cast; rfl
      have hdetR : 0 < q₁₁R * q₂₂R - q₁₂R ^ 2 := by
        rw [hq11_eq, hq12_eq, hq22_eq]
        have h : ((0 : ℚ) : ℝ) < (detQ : ℝ) := Rat.cast_lt.mpr hdetQ
        simpa [detQ] using h
      have hnumR : 0 ≤ 1 - cR * q₂₂R := by
        rw [hq22_eq]
        have h : ((0 : ℚ) : ℝ) ≤ (numQ : ℝ) := Rat.cast_le.mpr hnumQ.le
        simpa [numQ, cQ, cR] using h
      have hdenR : 0 < q₁₁R - cR * (q₁₁R * q₂₂R - q₁₂R ^ 2) := by
        rw [hq11_eq, hq12_eq, hq22_eq]
        have h : ((0 : ℚ) : ℝ) < (denQ : ℝ) := Rat.cast_lt.mpr hdenQ
        simpa [denQ, detQ, cQ, cR] using h
      rw [hEQ_R]
      refine P12.SchurEnergia.energy_lower_of_gram hm1_nn hu1_ge hy_nn hy_le_u2
        (by dsimp only [cR]; positivity) hdetR hnumR hdenR
        (fun a b => gram_nonneg_tentMix Finset.univ wR mR (fun i _ => hwR_pos i)
          (fun i _ => hmR_nn i) hg_int hg_nn hg_supp pts w₁R w₂R a b)
    -- Integrales de K, ψ(t) = K(t) - cR * cosh(16 t) en [-1/2, 1/2]
    set S : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
    have hK_mass : (∫ t in S, K t) = 1 := by
      dsimp only [K, tentMix]
      have hterm_m : ∀ i : Fin nT, IntegrableOn (fun t => mR i * tent (wR i) t) S volume :=
        fun i => ((tent_continuous (wR i)).continuousOn.integrableOn_Icc).const_mul (mR i)
      rw [integral_finset_sum' Finset.univ (fun i _ => hterm_m i)]
      have hterm : ∀ i : Fin nT, (∫ t in S, mR i * tent (wR i) t) = mR i := fun i => by
        rw [integral_const_mul, integral_tent_eq_one (hwR_pos i) (hwR_le i), mul_one]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      exact hmR_sum
    have hK_sq : (∫ t in S, K t ^ 2) = (nkQ : ℝ) := by
      have hexp : ∀ t : ℝ, K t ^ 2 =
          ∑ i : Fin nT, ∑ j : Fin nT, (mR i * mR j) * (tent (wR i) t * tent (wR j) t) := by
        intro t; dsimp only [K, tentMix]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      have hterm_int : ∀ i j : Fin nT,
          IntegrableOn (fun t => (mR i * mR j) * (tent (wR i) t * tent (wR j) t)) S volume :=
        fun i j =>
          (((tent_continuous (wR i)).mul
            (tent_continuous (wR j))).continuousOn.integrableOn_Icc).const_mul _
      rw [integral_finset_sum' Finset.univ (fun i _ =>
        integrable_finset_sum' Finset.univ (fun j _ => hterm_int i j))]
      have hinner : ∀ i : Fin nT,
          (∫ t in S, ∑ j : Fin nT, (mR i * mR j) * (tent (wR i) t * tent (wR j) t)) =
            ∑ j : Fin nT, mR i * mR j * (1 - min (wR i) (wR j) / (3 * max (wR i) (wR j))) /
              max (wR i) (wR j) := by
        intro i
        rw [integral_finset_sum' Finset.univ (fun j _ => hterm_int i j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul,
          integral_tent_mul_tent (hwR_pos i) (hwR_pos j) (hwR_le i) (hwR_le j)]
        ring
      simp_rw [hinner]
      dsimp only [nkQ]
      unfold nkRational
      have hlist_eq : ∀ (f : ℕ × ℕ → ℚ),
          ((cert.tents.map f).sum : ℝ) = ∑ i : Fin nT, (f (cert.tents.get i) : ℝ) := by
        intro f
        have h1 : (cert.tents.map f).sum = ∑ i : Fin nT, f (cert.tents.get i) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem
          · simp [nT]
          · intro i hi1 hi2; simp
        rw [h1]; push_cast; rfl
      rw [hlist_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlist_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [wR, mR, wn, ln, grid]
      push_cast
      rfl
    have hK_cosh_ge : (crossLoQ : ℝ) ≤
        ∫ t in S, K t * Real.cosh (16 * t) := by
      have hexp : ∀ t : ℝ, K t * Real.cosh (16 * t) =
          ∑ i : Fin nT, mR i * (tent (wR i) t * Real.cosh (16 * t)) := by
        intro t; dsimp only [K, tentMix]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hexp]
      have hch_cont : Continuous (fun t : ℝ => Real.cosh (16 * t)) :=
        Real.continuous_cosh.comp (continuous_const.mul continuous_id)
      have hterm_ch : ∀ i : Fin nT,
          IntegrableOn (fun t => mR i * (tent (wR i) t * Real.cosh (16 * t))) S volume :=
        fun i => (((tent_continuous (wR i)).mul hch_cont).continuousOn.integrableOn_Icc).const_mul _
      rw [integral_finset_sum' Finset.univ (fun i _ => hterm_ch i)]
      dsimp only [crossLoQ]
      unfold crossLoRational
      have hlist_eq : ∀ (f : ℕ × ℕ → ℚ),
          ((cert.tents.map f).sum : ℝ) = ∑ i : Fin nT, (f (cert.tents.get i) : ℝ) := by
        intro f
        have h1 : (cert.tents.map f).sum = ∑ i : Fin nT, f (cert.tents.get i) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem
          · simp [nT]
          · intro i hi1 hi2; simp
        rw [h1]; push_cast; rfl
      rw [hlist_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul, integral_tent_mul_cosh_16 (hwR_pos i) (hwR_le i)]
      dsimp only [mR, wR, wn, ln, grid]
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hch := coshPartialQ_le_cosh
        (x := 16 * ((cert.tents.get i).1 : ℚ) / (4 * (P : ℚ))) (by positivity) 12
      have hcast_x : ((16 * ((cert.tents.get i).1 : ℚ) / (4 * (P : ℚ)) : ℚ) : ℝ) =
          16 * (((cert.tents.get i).1 : ℝ) / (4 * (P : ℝ))) := by push_cast; ring
      rw [hcast_x] at hch
      have hch' : (coshPartialQ (16 * (((cert.tents.get i).1 : ℚ) / (4 * (P : ℚ)))) 12 : ℝ) ≤
          Real.cosh (16 * (((cert.tents.get i).1 : ℝ) / (4 * (P : ℝ)))) := by
        simpa [mul_div_assoc] using hch
      linarith
    -- Definir ψ(t) = K(t) - cR * cosh(16 t) en S = [-1/2, 1/2] y cerrar con CierreEnergia!
    let ψ : ℝ → ℝ := fun t => K t - cR * Real.cosh (16 * t)
    have hch16_cont : Continuous (fun t : ℝ => Real.cosh (16 * t)) :=
      Real.continuous_cosh.comp (continuous_const.mul continuous_id)
    have hψ_cont : Continuous ψ := hK_cont.sub (continuous_const.mul hch16_cont)
    have hψ_Lp : MemLp ψ 2 (volume.restrict S) := by
      obtain ⟨Cψ, hCψ⟩ :=
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_bound_of_continuousOn
          hψ_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S, Real.volume_Icc]⟩
      exact MemLp.of_bound hψ_cont.aestronglyMeasurable Cψ
        ((ae_restrict_mem measurableSet_Icc).mono hCψ)
    set A : ℝ := ∫ t in S, P12.ParsevalAutoconv.autocorrCont g t * ψ t
    set μ : ℝ := ∫ t in S, ψ t
    set W : ℝ := (∫ t in S, ψ t ^ 2) - μ ^ 2
    -- Cotas racionales de μ y W
    let sh8LoQ : ℚ := sinhPartialQ 8 28
    let sh8HiQ : ℚ := sinhUpperQ 8 28
    let sh16HiQ : ℚ := sinhUpperQ 16 44
    let muLoQ : ℚ := 1 - cQ * sh8HiQ / 8
    let muHiQ : ℚ := 1 - cQ * sh8LoQ / 8
    let normHiQ : ℚ := nkQ - 2 * cQ * crossLoQ + cQ ^ 2 * (1 / 2 + sh16HiQ / 32)
    let varHiQ : ℚ := normHiQ - muLoQ ^ 2
    have hsh8_lo : (sh8LoQ : ℝ) ≤ Real.sinh 8 := by
      simpa [sh8LoQ] using sinhPartialQ_le_sinh (x := (8 : ℚ)) (by norm_num) 28
    have hsh8_hi : Real.sinh 8 ≤ (sh8HiQ : ℝ) := by
      simpa [sh8HiQ] using sinh_le_sinhUpperQ (x := (8 : ℚ)) (by norm_num) 28 (by norm_num)
    have hsh16_hi : Real.sinh 16 ≤ (sh16HiQ : ℝ) := by
      simpa [sh16HiQ] using sinh_le_sinhUpperQ (x := (16 : ℚ)) (by norm_num) 44 (by norm_num)
    have hμ_eq : μ = 1 - cR * (Real.sinh 8 / 8) := by
      dsimp only [μ, ψ]
      have hiK : IntegrableOn K S volume := hK_cont.continuousOn.integrableOn_Icc
      have hiCh : IntegrableOn (fun t : ℝ => cR * Real.cosh (16 * t)) S volume :=
        (continuous_const.mul hch16_cont).continuousOn.integrableOn_Icc
      rw [integral_sub hiK hiCh, hK_mass, integral_const_mul, integral_cosh_16]
    have hμ_ge : (muLoQ : ℝ) ≤ μ := by
      rw [hμ_eq]
      dsimp only [muLoQ, cQ, cR]
      push_cast
      have hc_nn : (0 : ℝ) ≤ (cert.cNum : ℝ) / (cert.cDen : ℝ) := by positivity
      nlinarith only [hc_nn, hsh8_hi]
    have hμ_le : μ ≤ (muHiQ : ℝ) := by
      rw [hμ_eq]
      dsimp only [muHiQ, cQ, cR]
      push_cast
      have hc_nn : (0 : ℝ) ≤ (cert.cNum : ℝ) / (cert.cDen : ℝ) := by positivity
      nlinarith only [hc_nn, hsh8_lo]
    have hψ_sq_le : (∫ t in S, ψ t ^ 2) ≤ (normHiQ : ℝ) := by
      have hexp : ∀ t : ℝ, ψ t ^ 2 =
          (K t ^ 2 - (2 * cR) * (K t * Real.cosh (16 * t))) + cR ^ 2 * Real.cosh (16 * t) ^ 2 := by
        intro t; dsimp only [ψ]; ring
      simp_rw [hexp]
      have hi1 : IntegrableOn (fun t => K t ^ 2) S volume :=
        (hK_cont.pow 2).continuousOn.integrableOn_Icc
      have hi2 : IntegrableOn (fun t => (2 * cR) * (K t * Real.cosh (16 * t))) S volume :=
        ((hK_cont.mul hch16_cont).continuousOn.integrableOn_Icc).const_mul _
      have hi12 : IntegrableOn
          (fun t => K t ^ 2 - (2 * cR) * (K t * Real.cosh (16 * t))) S volume := hi1.sub hi2
      have hi3 : IntegrableOn (fun t => cR ^ 2 * Real.cosh (16 * t) ^ 2) S volume :=
        ((hch16_cont.pow 2).continuousOn.integrableOn_Icc).const_mul _
      rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
        integral_const_mul, hK_sq, integral_cosh_16_sq]
      dsimp only [normHiQ, cQ, cR]
      push_cast
      have hc_nn : (0 : ℝ) ≤ (cert.cNum : ℝ) / (cert.cDen : ℝ) := by positivity
      have hc2_nn : (0 : ℝ) ≤ ((cert.cNum : ℝ) / (cert.cDen : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hc_nn, hc2_nn, hK_cosh_ge, hsh16_hi]
    have hWV : W ≤ (varHiQ : ℝ) := by
      dsimp only [W, varHiQ]
      push_cast
      have hmuLo_R : (0 : ℝ) < (muLoQ : ℝ) := by
        have h : ((0 : ℚ) : ℝ) < (muLoQ : ℝ) := Rat.cast_lt.mpr hmuLo_pos
        simpa using h
      have hsq : (muLoQ : ℝ) ^ 2 ≤ μ ^ 2 := by nlinarith only [hmuLo_R, hμ_ge]
      linarith only [hψ_sq_le, hsq]
    -- Relación E - M' ≤ A
    have hA_ge : (EQ : ℝ) - M' ≤ A := by
      have he_eq : eR =
          (∫ t in S, P12.ParsevalAutoconv.autocorrCont g t * K t) +
          (∫ t in S, P09.Continuo.convCont g g t * K t) :=
        pairing_symKernel_eq hK_cont hK_supp hg_int hg_nn
      have hconv_le : (∫ t in S, P09.Continuo.convCont g g t * K t) ≤ M' :=
        pairing_autoconv_le hK_cont (tentMix_nonneg (fun i _ => hmR_nn i)) hK_mass hg_int hg_nn hg_M
      have hcosh_le :
          (∫ t in S, P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (16 * t)) ≤ yR ^ 2 :=
        pairing_autocorr_cosh_le hg_int hg_nn hg_supp 16
      have hA_eq : A = (∫ t in S, P12.ParsevalAutoconv.autocorrCont g t * K t) -
          cR * (∫ t in S, P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (16 * t)) := by
        dsimp only [A, ψ]
        have hexp : ∀ t : ℝ,
            P12.ParsevalAutoconv.autocorrCont g t * (K t - cR * Real.cosh (16 * t)) =
            P12.ParsevalAutoconv.autocorrCont g t * K t -
            cR * (P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (16 * t)) := fun t => by ring
        simp_rw [hexp]
        have hu_int : IntegrableOn (P12.ParsevalAutoconv.autocorrCont g) S volume :=
          (P12.ParsevalAutoconv.integrable_autocorrCont hg_int).integrableOn
        have huK :
            IntegrableOn (fun t => P12.ParsevalAutoconv.autocorrCont g t * K t) S volume := by
          refine (hu_int.const_mul CK).mono'
            (hu_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Icc).mono fun t _ => ?_)
          rw [norm_mul, Real.norm_of_nonneg (P12.ParsevalAutoconv.autocorrCont_nonneg hg_nn t),
            mul_comm CK]
          exact mul_le_mul_of_nonneg_left (hCK t)
            (P12.ParsevalAutoconv.autocorrCont_nonneg hg_nn t)
        have huCh : IntegrableOn
            (fun t => P12.ParsevalAutoconv.autocorrCont g t * Real.cosh (16 * t)) S volume := by
          refine (hu_int.const_mul (Real.exp 8)).mono'
            (hu_int.aestronglyMeasurable.mul hch16_cont.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
          rw [norm_mul, Real.norm_of_nonneg (P12.ParsevalAutoconv.autocorrCont_nonneg hg_nn t),
            Real.norm_of_nonneg (Real.cosh_pos _).le, mul_comm (Real.exp 8)]
          refine mul_le_mul_of_nonneg_left ?_ (P12.ParsevalAutoconv.autocorrCont_nonneg hg_nn t)
          rw [Real.cosh_eq]
          have h1 : Real.exp (16 * t) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by linarith [ht.2])
          have h2 : Real.exp (-(16 * t)) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by linarith [ht.1])
          linarith
        rw [integral_sub huK (huCh.const_mul cR), integral_const_mul]
      have hc_nn : 0 ≤ cR := by dsimp only [cR]; positivity
      nlinarith only [he_eq, hconv_le, hcosh_le, hA_eq, hSchur, hc_nn]
    -- Cota trivial 1 ≤ M' a partir de ∫_{[-1/2, 1/2]} (g * g) = 1 y medida(S) = 1
    have hM'_ge_one : 1 ≤ M' := by
      have hconv_mass : (∫ t in S, P09.Continuo.convCont g g t) = 1 := by
        have hfull : (∫ t in S, P09.Continuo.convCont g g t) =
            ∫ t : ℝ, P09.Continuo.convCont g g t := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1; funext t
          by_cases ht : t ∈ S
          · rw [indicator_of_mem ht]
          · rw [indicator_of_notMem ht, P12.ParsevalAutoconv.autoconvCont_support_half hg_supp t ht]
        rw [hfull, P11.integral_convCont hg_int hg_int, hg_mass, mul_one]
      have hle : (∫ t in S, P09.Continuo.convCont g g t) ≤ ∫ _t in S, M' :=
        setIntegral_mono_ae_restrict (P11.integrable_convCont hg_int hg_int).integrableOn
          (integrableOn_const (hs := by simp [S, Real.volume_Icc])) (ae_restrict_of_ae hg_M)
      rw [hconv_mass, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc] at hle
      have hvol : (ENNReal.ofReal ((1 / 2 : ℝ) - -(1 / 2 : ℝ))).toReal = 1 := by
        rw [show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num, ENNReal.toReal_ofReal (by norm_num)]
      rw [hvol, one_mul] at hle
      exact hle
    -- Cierre final con P12.CierreEnergia.lower_bound_of_energy!
    have hVar := P12.ParsevalAutoconv.autocorr_pairing_variance_le
      hg_int hg_nn hg_supp hg_mass hg_M hψ_Lp
    have hW_nn : 0 ≤ W := by
      have hvolS : (volume.real S) = 1 := by
        rw [measureReal_def, show S = Icc (-(1 / 2 : ℝ)) (1 / 2) from rfl, Real.volume_Icc,
          show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num, ENNReal.toReal_ofReal (by norm_num)]
      have hexp : ∀ t : ℝ, (ψ t - μ) ^ 2 = (ψ t ^ 2 - (2 * μ) * ψ t) + μ ^ 2 := fun t => by ring
      have hsq_nn : 0 ≤ ∫ t in S, (ψ t - μ) ^ 2 := integral_nonneg fun t => sq_nonneg _
      have hi1 : IntegrableOn (fun t => ψ t ^ 2) S volume :=
        (hψ_cont.pow 2).continuousOn.integrableOn_Icc
      have hi2 : IntegrableOn (fun t => (2 * μ) * ψ t) S volume :=
        (hψ_cont.continuousOn.integrableOn_Icc).const_mul (2 * μ)
      have hi12 : IntegrableOn (fun t => ψ t ^ 2 - (2 * μ) * ψ t) S volume := hi1.sub hi2
      have hi3 : IntegrableOn (fun _ : ℝ => μ ^ 2) S volume :=
        integrableOn_const (hs := by simp [S, Real.volume_Icc])
      simp_rw [hexp] at hsq_nn
      rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
        setIntegral_const, smul_eq_mul, hvolS, one_mul] at hsq_nn
      dsimp only [W]
      linarith only [hsq_nn]
    have hvarHiR : (0 : ℝ) ≤ (varHiQ : ℝ) := hW_nn.trans hWV
    have hGapR : (0 : ℝ) < (EQ : ℝ) - (cert.L : ℝ) - (muHiQ : ℝ) := by
      have h : ((0 : ℚ) : ℝ) < ((EQ - cert.L - muHiQ : ℚ) : ℝ) := Rat.cast_lt.mpr hGapQ
      simpa using h
    have hMarginR : ((cert.L : ℝ) - 1) * (varHiQ : ℝ) <
        ((EQ : ℝ) - (cert.L : ℝ) - (muHiQ : ℝ)) ^ 2 := by
      have h : (((cert.L - 1) * varHiQ : ℚ) : ℝ) < (((EQ - cert.L - muHiQ) ^ 2 : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hMarginQ
      simpa using h
    exact P12.CierreEnergia.lower_bound_of_energy hM'_ge_one
      hvarHiR hWV hμ_le hA_ge hVar hGapR hMarginR

/-- Versión en `L^∞` (`ℝ≥0∞`, cubriendo también el caso `⊤`) del teorema maestro
`lower_bound_of_cert`. -/
theorem eLpNorm_lower_bound_of_cert (cert : CertInferior) (hcheck : checkCert cert = true)
    {f : ℝ → ℝ} (hf : P11.IsAdmissible f) :
    ENNReal.ofReal ((cert.L : ℝ) / 2) ≤
      eLpNorm (P09.Continuo.convCont f f) ⊤ volume := by
  by_cases htop : eLpNorm (P09.Continuo.convCont f f) ⊤ volume = ⊤
  · rw [htop]; exact le_top
  · have hff_int := P11.integrable_convCont hf.1 hf.1
    have hff_nn := P11.convCont_nonneg hf.2.1 hf.2.1
    have hae := ae_le_eLpNormEssSup (f := P09.Continuo.convCont f f) (μ := volume)
    have hbound : ∀ᵐ t ∂volume,
        P09.Continuo.convCont f f t ≤
          (eLpNorm (P09.Continuo.convCont f f) ⊤ volume).toReal := by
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
    have hlow := lower_bound_of_cert cert hcheck hf hbound
    calc
      ENNReal.ofReal ((cert.L : ℝ) / 2)
        ≤ ENNReal.ofReal ((eLpNorm (P09.Continuo.convCont f f) ⊤ volume).toReal) :=
          ENNReal.ofReal_le_ofReal hlow
      _ = eLpNorm (P09.Continuo.convCont f f) ⊤ volume := ENNReal.ofReal_toReal htop

end P12.VerificadorInferior

end
