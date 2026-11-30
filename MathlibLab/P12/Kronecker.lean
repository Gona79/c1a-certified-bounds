/-
Copyright (c) 2026 Will Kirschenman and Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Will Kirschenman, Gona79
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import MathlibLab.P12.VerificadorRapido

@[expose] public section

/-!
# Certificado discreto por sustitución de Kronecker

Adaptado de `Kron.lean` de Will Kirschenman en la revisión
`c1ead4cfdde623a57d3a60f8b8abe56337095927` de `willk30/optimization-certificates`.
La licencia MIT y el aviso de autoría se conservan.

Pure `ℕ` lemmas. A vector `a` is stored as the base-`B` digits of one number `A`.
One multiplication `A * A` then encodes every autoconvolution value, and
a divide-and-conquer digit check bounds all of them.
-/

namespace P12.Kronecker

open Finset

/-- Discrete autoconvolution of `a` restricted to indices `< N`. -/
def conv (N : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * a j else 0

/-- The `i`-th base-`B` digit of `Y`. -/
def digit (B Y i : ℕ) : ℕ := Y / B ^ i % B

/-- Divide-and-conquer check that the lowest `n` base-`B` digits of `Y` are all `≤ T`. -/
def chk (B T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, Y, n =>
    if n ≤ 1 then (n == 0 || Nat.ble (Y % B) T)
    else chk B T fuel (Y % B ^ (n / 2)) (n / 2) && chk B T fuel (Y / B ^ (n / 2)) (n - n / 2)

/-- Divide-and-conquer sum of the lowest `n` base-`B` digits of `Y` (a lower bound if fuel runs
out). -/
def dsum (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, Y, n =>
    if n ≤ 1 then (if n = 0 then 0 else Y % B)
    else dsum B fuel (Y % B ^ (n / 2)) (n / 2) + dsum B fuel (Y / B ^ (n / 2)) (n - n / 2)

lemma digit_mod {B Y h m : ℕ} (hm : m < h) : digit B (Y % B ^ h) m = digit B Y m := by
  unfold digit
  have hh : B ^ h = B ^ m * B ^ (h - m) := by rw [← pow_add]; congr 1; omega
  rw [hh, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self B (by omega)

lemma digit_div {B Y h m : ℕ} : digit B (Y / B ^ h) m = digit B Y (h + m) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add]

lemma digit_zero {B Y : ℕ} : digit B Y 0 = Y % B := by simp [digit]

theorem chk_sound (B T : ℕ) : ∀ (fuel Y n : ℕ), chk B T fuel Y n = true →
    ∀ m < n, digit B Y m ≤ T := by
  intro fuel
  induction fuel with
  | zero => intro Y n h; simp [chk] at h
  | succ fuel ih =>
    intro Y n h m hm
    simp only [chk] at h
    split_ifs at h with hn
    · have hm0 : m = 0 := by omega
      subst hm0
      have hn1 : n ≠ 0 := by omega
      rw [digit_zero]
      simpa [hn1] using h
    · rw [Bool.and_eq_true] at h
      by_cases hmh : m < n / 2
      · rw [← digit_mod hmh]; exact ih _ _ h.1 m hmh
      · have := ih _ _ h.2 (m - n / 2) (by omega)
        rw [digit_div] at this
        rwa [show n / 2 + (m - n / 2) = m by omega] at this

theorem dsum_le (B : ℕ) : ∀ (fuel Y n : ℕ), dsum B fuel Y n ≤ ∑ m ∈ range n, digit B Y m := by
  intro fuel
  induction fuel with
  | zero => intro Y n; simp [dsum]
  | succ fuel ih =>
    intro Y n
    simp only [dsum]
    split_ifs with hn hn0
    · simp
    · have : n = 1 := by omega
      subst this; simp [digit_zero]
    · have hsplit : n = n / 2 + (n - n / 2) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      gcongr
      · calc dsum B fuel (Y % B ^ (n / 2)) (n / 2)
            ≤ ∑ m ∈ range (n / 2), digit B (Y % B ^ (n / 2)) m := ih _ _
          _ = ∑ m ∈ range (n / 2), digit B Y m := by
            apply Finset.sum_congr rfl
            intro m hm; exact digit_mod (Finset.mem_range.mp hm)
      · calc dsum B fuel (Y / B ^ (n / 2)) (n - n / 2)
            ≤ ∑ m ∈ range (n - n / 2), digit B (Y / B ^ (n / 2)) m := ih _ _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro m _; exact digit_div

theorem sum_digit_pow (B Y : ℕ) : ∀ n, ∑ i ∈ range n, digit B Y i * B ^ i = Y % B ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, digit]; ring

theorem digit_of_sum (B : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ m < n, d m < B) →
    ∀ k < n, digit B (∑ m ∈ range n, d m * B ^ m) k = d k := by
  intro n
  induction n with
  | zero => intro d _ k hk; omega
  | succ n ih =>
    intro d hd k hk
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0 (by omega))
    have hrepr : ∑ m ∈ range (n + 1), d m * B ^ m
        = d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      rw [add_comm]; congr 1
      · simp
      · apply Finset.sum_congr rfl; intro m _; ring
    rw [hrepr]
    have hd0 := hd 0 (by omega)
    rcases k with _ | k
    · rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    · have : digit B (d 0 + B * ∑ m ∈ range n, d (m + 1) * B ^ m) (k + 1)
          = digit B (∑ m ∈ range n, d (m + 1) * B ^ m) k := by
        unfold digit
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hd0, zero_add]
      rw [this]
      exact ih (fun m => d (m + 1)) (fun m hm => hd (m + 1) (by omega)) k (by omega)

theorem sq_pack (B N : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ range N, a i * B ^ i) * (∑ i ∈ range N, a i * B ^ i)
      = ∑ m ∈ range (2 * N), conv N a m * B ^ m := by
  rw [Finset.sum_mul_sum]
  have h1 : ∀ i ∈ range N, ∀ j ∈ range N, a i * B ^ i * (a j * B ^ j)
      = ∑ m ∈ range (2 * N), if i + j = m then a i * a j * B ^ m else 0 := by
    intro i hi j hj
    rw [Finset.sum_ite_eq]
    rw [ite_eq_left (by simp at hi hj ⊢; omega), pow_add]; ring
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm, conv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> first | omega | ring

theorem conv_le (N : ℕ) (a : ℕ → ℕ) (amax : ℕ) (ha : ∀ i < N, a i ≤ amax) (m : ℕ) :
    conv N a m ≤ N * amax ^ 2 := by
  unfold conv
  calc ∑ i ∈ range N, ∑ j ∈ range N, (if i + j = m then a i * a j else 0)
      ≤ ∑ i ∈ range N, amax ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        calc ∑ j ∈ range N, (if i + j = m then a i * a j else 0)
            ≤ ∑ j ∈ range N, (if j = m - i then a i * a j else 0) := by
              apply Finset.sum_le_sum; intro j _
              split_ifs with h1 h2 <;> first | exact le_rfl | omega
          _ = if m - i ∈ range N then a i * a (m - i) else 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ amax ^ 2 := by
              split_ifs with h
              · rw [sq]
                exact Nat.mul_le_mul (ha i (mem_range.mp hi)) (ha _ (mem_range.mp h))
              · exact Nat.zero_le _
    _ = N * amax ^ 2 := by simp

/-- Main Kronecker certificate: digit checks on `A` and `A * A` bound every autoconvolution
value of the digit vector of `A`. -/
theorem kron_cert (B N amax M fuel1 fuel2 A : ℕ) (hA : A < B ^ N)
    (hamax : chk B amax fuel1 A N = true) (hB : N * amax ^ 2 < B)
    (hM : chk B M fuel2 (A * A) (2 * N) = true) :
    ∀ m < 2 * N, conv N (digit B A) m ≤ M := by
  intro m hm
  have ha : ∀ i < N, digit B A i ≤ amax := chk_sound B amax fuel1 A N hamax
  have hpack : ∑ i ∈ range N, digit B A i * B ^ i = A := by
    rw [sum_digit_pow, Nat.mod_eq_of_lt hA]
  have hsq := sq_pack B N (digit B A)
  rw [hpack] at hsq
  have hlt : ∀ m < 2 * N, conv N (digit B A) m < B :=
    fun m _ => lt_of_le_of_lt (conv_le N _ amax ha m) hB
  have hdig := digit_of_sum B (2 * N) (conv N (digit B A)) hlt m hm
  rw [← hsq] at hdig
  rw [← hdig]
  exact chk_sound B M fuel2 (A * A) (2 * N) hM m hm

/-- La suma por pares es la convolución causal de P09 con extensión por cero. -/
theorem conv_eq_intAutoconv (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    conv N a k = P09.InterfazP10.intAutoconv (fun i : Fin N => a i) k := by
  let term (i : ℕ) := (if i < N then a i else 0) *
    (if k - i < N then a (k - i) else 0)
  have hpair : conv N a k =
      ∑ i ∈ range (max N (k + 1)), if i ≤ k then term i else 0 := by
    unfold conv
    calc
      _ = ∑ i ∈ range N, if i ≤ k then term i else 0 := by
        apply sum_congr rfl
        intro i hi
        have hiN := mem_range.mp hi
        by_cases hik : i ≤ k
        · have hij (j : ℕ) : i + j = k ↔ j = k - i := by omega
          simp only [hik, ↓reduceIte, hij]
          rw [Finset.sum_ite_eq']
          simp [term, hiN, Finset.mem_range]
        · rw [ite_eq_right hik]
          apply Finset.sum_eq_zero
          intro j _
          rw [ite_eq_right (show i + j ≠ k by omega)]
      _ = ∑ i ∈ range (max N (k + 1)), if i ≤ k then term i else 0 := by
        apply sum_subset (range_mono (le_max_left _ _))
        intro i _ hi
        have h : ¬ i < N := by simpa only [mem_range] using hi
        simp [term, h]
  rw [hpair, P09.InterfazP10.intAutoconv]
  calc
    _ = ∑ i ∈ range (k + 1), if i ≤ k then term i else 0 := by
      symm
      apply sum_subset (range_mono (le_max_right _ _))
      intro i _ hik
      have hk : ¬ i < k + 1 := by simpa only [mem_range] using hik
      exact ite_eq_right (show ¬ i ≤ k by omega)
    _ = _ := by
      apply sum_congr rfl
      intro i hik
      have hk : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hik)
      by_cases hi : i < N <;> by_cases hj : k - i < N <;> simp [term, hk, hi, hj]

/-- Lleva las comprobaciones del entero empaquetado a una densidad admisible de P11. -/
theorem exists_admissible_of_packed
    {B N amax M fuel₁ fuel₂ A D p q : ℕ}
    (hN : 1 ≤ N) (hA : A < B ^ N)
    (hamax : chk B amax fuel₁ A N = true) (hB : N * amax ^ 2 < B)
    (hM : chk B M fuel₂ (A * A) (2 * N) = true)
    (hD : 0 < D) (hSum : D ≤ dsum B fuel₁ A N) (hq : 0 < q)
    (hRatio : q * N * M ≤ p * D ^ 2) :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤ (p : ℝ) / (q : ℝ) := by
  let b : Fin N → ℕ := fun i => digit B A i
  let mass := ∑ i : Fin N, b i
  have hmass : D ≤ mass := by
    have h := hSum.trans (dsum_le B fuel₁ A N)
    simpa only [mass, b, Fin.sum_univ_eq_sum_range] using h
  have hmasspos := lt_of_lt_of_le hD hmass
  have hconv (k : Fin (2 * N - 1)) :
      P09.InterfazP10.intAutoconv b k ≤ M := by
    rw [← conv_eq_intAutoconv]
    exact kron_cert B N amax M fuel₁ fuel₂ A hA hamax hB hM k (by omega)
  have hcert (k : Fin (2 * N - 1)) :
      q * N * P09.InterfazP10.intAutoconv b k ≤ p * mass ^ 2 := by
    calc
      _ ≤ q * N * M := Nat.mul_le_mul_left _ (hconv k)
      _ ≤ p * D ^ 2 := hRatio
      _ ≤ _ := by gcongr
  have hsound := P10.continuous_peak_cert_sound hN b mass p q hmasspos hq rfl hcert
  let aQ := P09.InterfazP10.ratWeight b mass
  let aR : Fin N → ℝ := fun i => (aQ i : ℝ)
  have hpmf : P05.IsPMF aQ := P09.InterfazP10.ratWeight_isPMF b mass hmasspos rfl
  have hnn (i : Fin N) : 0 ≤ aR i := by
    change (0 : ℝ) ≤ (aQ i : ℝ)
    exact_mod_cast hpmf.1 i
  have htotal : ∑ i : Fin N, aR i = 1 := by
    change (∑ i : Fin N, (aQ i : ℝ)) = 1
    have h : (∑ i : Fin N, aQ i) = 1 := hpmf.2
    exact_mod_cast h
  exact ⟨P09.InterfazP10.stepFn aR,
    P11.CotaNoTrivial.stepFn_admissible_of_pmf hN aR hnn htotal, hsound.2.2.2.2⟩

end P12.Kronecker

end
