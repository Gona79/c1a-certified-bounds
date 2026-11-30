/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibLab.P10.PuenteEscalonado

/-!
# P10 — Óptimo global exacto en `N = 2` (F05) y certificados continuos en Lean

Reutiliza `P10.continuous_peak_cert_sound` sin duplicar pruebas:
- **F05:** `opt_N2_lower_bound` y `opt_N2_global_min`: para toda distribución
  `(a₀, a₁)` del símplex de dimensión 2, `max (2 a₀²) (max (4 a₀ a₁) (2 a₁²)) ≥ 8/9`,
  alcanzándose exactamente en `(1/3, 2/3)`.
- **Certificados continuos verificados en Lean (`∀ t : ℝ, (f_N * f_N)(t) ≤ U`):**
  - `cert_continuo_uniforme_N2`: cota `1` (`b = [1, 1], D = 2`).
  - `cert_continuo_optimo_N2`: cota `8 / 9` (`b = [1, 2], D = 3`).
  - `cert_continuo_N4`: cota `51417 / 62500 = 0.822672` (`b = [261, 394, 96, 249], D = 1000`).
  - `cert_continuo_N8`: cota `12364 / 15625 = 0.791296` (`D = 1000`, estrictamente `< 4/5`).
-/

@[expose] public section

namespace P10.Certificados

/-- **P10-F05 (cota inferior universal en `N = 2`):** Para todo `x ∈ [0, 1]`,
el máximo de los tres valores nodales `{2x², 4x(1-x), 2(1-x)²}` es al menos `8/9`. -/
theorem opt_N2_lower_bound (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (8 : ℚ) / 9 ≤ max (2 * x ^ 2) (max (4 * x * (1 - x)) (2 * (1 - x) ^ 2)) := by
  by_cases h1 : x ≤ 1 / 3
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_right _ _)
    nlinarith
  · push Not at h1
    by_cases h2 : x ≤ 2 / 3
    · apply le_trans _ (le_max_right _ _)
      apply le_trans _ (le_max_left _ _)
      nlinarith
    · push Not at h2
      apply le_trans _ (le_max_left _ _)
      nlinarith

/-- **P10-F05 (óptimo global exacto en `N = 2`):** El mínimo global del pico reescalado
`2 * max_k (a * a)_k` sobre el símplex `Fin 2 → ℚ` es exactamente `8 / 9`,
alcanzado en `a = [1/3, 2/3]`. -/
theorem opt_N2_global_min :
    (∀ a : Fin 2 → ℚ, P05.IsPMF a →
      (8 : ℚ) / 9 ≤ max (2 * P09.autoconv (P05.extZero a) 0)
        (max (2 * P09.autoconv (P05.extZero a) 1)
             (2 * P09.autoconv (P05.extZero a) 2))) ∧
    max (2 * P09.autoconv (P05.extZero P09.seq13_23) 0)
      (max (2 * P09.autoconv (P05.extZero P09.seq13_23) 1)
           (2 * P09.autoconv (P05.extZero P09.seq13_23) 2)) = 8 / 9 := by
  constructor
  · intro a ha
    have hsum : a 0 + a 1 = 1 := by
      have hm := ha.2
      unfold P05.mass at hm
      rw [Fin.sum_univ_two] at hm
      exact hm
    have h0 : P09.autoconv (P05.extZero a) 0 = a 0 ^ 2 := by
      unfold P09.autoconv P04.conv P05.extZero
      simp
      ring
    have h1 : P09.autoconv (P05.extZero a) 1 = 2 * a 0 * a 1 := by
      unfold P09.autoconv P04.conv P05.extZero
      simp [Finset.sum_range_succ]
      ring
    have h2 : P09.autoconv (P05.extZero a) 2 = a 1 ^ 2 := by
      unfold P09.autoconv P04.conv P05.extZero
      simp [Finset.sum_range_succ]
      ring
    have ha1 : a 1 = 1 - a 0 := by linarith
    have hx0 : 0 ≤ a 0 := ha.1 0
    have hx1 : a 0 ≤ 1 := by linarith [ha.1 1]
    rw [h0, h1, h2, ha1]
    have hlow := opt_N2_lower_bound (a 0) hx0 hx1
    have hrw1 : 2 * (2 * a 0 * (1 - a 0)) = 4 * a 0 * (1 - a 0) := by ring
    rw [hrw1]
    exact hlow
  · rw [P09.control_13_23_autoconv.1, P09.control_13_23_autoconv.2.1,
        P09.control_13_23_autoconv.2.2.1]
    norm_num

/-- Pesos baseline uniforme `N = 2`: `b = [1, 1], D = 2`. -/
def bUnif2 : Fin 2 → ℕ := fun _ => 1

/-- **Certificado continuo Lean (baseline uniforme `N = 2`):**
`f_2 ≥ 0`, `∫_0^1 f_2 = 1` y `(f_2 * f_2)(t) ≤ 1` para todo `t : ℝ`. -/
theorem cert_continuo_uniforme_N2 :
    let f2 := P09.InterfazP10.stepFn (fun i => (P09.InterfazP10.ratWeight bUnif2 2 i : ℝ))
    (∀ x : ℝ, 0 ≤ f2 x) ∧
    (∫ x in (0 : ℝ)..1, f2 x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont f2 f2 t ≤ 1) := by
  have h := P10.continuous_peak_cert_sound (N := 2) (by decide) bUnif2 2 1 1
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  refine ⟨h.1, h.2.2.2.1, ?_⟩
  intro t
  simpa using h.2.2.2.2 t

/-- Pesos óptimos `N = 2`: `b = [1, 2], D = 3`. -/
def bOpt2 : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 2

/-- **Certificado continuo Lean (óptimo `N = 2`):**
`f_2 ≥ 0`, `∫_0^1 f_2 = 1` y `(f_2 * f_2)(t) ≤ 8 / 9` para todo `t : ℝ`. -/
theorem cert_continuo_optimo_N2 :
    let f2 := P09.InterfazP10.stepFn (fun i => (P09.InterfazP10.ratWeight bOpt2 3 i : ℝ))
    (∀ x : ℝ, 0 ≤ f2 x) ∧
    (∫ x in (0 : ℝ)..1, f2 x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont f2 f2 t ≤ 8 / 9) := by
  have h := P10.continuous_peak_cert_sound (N := 2) (by decide) bOpt2 3 8 9
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  refine ⟨h.1, h.2.2.2.1, ?_⟩
  intro t
  simpa using h.2.2.2.2 t

/-- Candidato racional optimizado `N = 4`: `b = [261, 394, 96, 249], D = 1000`. -/
def bCand4 : Fin 4 → ℕ
  | ⟨0, _⟩ => 261
  | ⟨1, _⟩ => 394
  | ⟨2, _⟩ => 96
  | ⟨3, _⟩ => 249

/-- **Certificado continuo Lean (`N = 4`):**
`f_4 ≥ 0`, `∫_0^1 f_4 = 1` y `(f_4 * f_4)(t) ≤ 51417 / 62500` (`0.822672`) para todo `t : ℝ`. -/
theorem cert_continuo_N4 :
    let f4 := P09.InterfazP10.stepFn (fun i => (P09.InterfazP10.ratWeight bCand4 1000 i : ℝ))
    (∀ x : ℝ, 0 ≤ f4 x) ∧
    (∫ x in (0 : ℝ)..1, f4 x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont f4 f4 t ≤ 51417 / 62500) := by
  have h := P10.continuous_peak_cert_sound (N := 4) (by decide) bCand4 1000 51417 62500
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  refine ⟨h.1, h.2.2.2.1, ?_⟩
  intro t
  simpa using h.2.2.2.2 t

/-- Candidato racional optimizado `N = 8`:
`b = [118, 133, 161, 236, 40, 50, 70, 192], D = 1000`. -/
def bCand8 : Fin 8 → ℕ
  | ⟨0, _⟩ => 118
  | ⟨1, _⟩ => 133
  | ⟨2, _⟩ => 161
  | ⟨3, _⟩ => 236
  | ⟨4, _⟩ => 40
  | ⟨5, _⟩ => 50
  | ⟨6, _⟩ => 70
  | ⟨7, _⟩ => 192

/-- **Certificado continuo Lean (`N = 8`, estrictamente `< 0.80`):**
`f_8 ≥ 0`, `∫_0^1 f_8 = 1` y `(f_8 * f_8)(t) ≤ 12364 / 15625` (`0.791296`) para todo `t : ℝ`. -/
theorem cert_continuo_N8 :
    let f8 := P09.InterfazP10.stepFn (fun i => (P09.InterfazP10.ratWeight bCand8 1000 i : ℝ))
    (∀ x : ℝ, 0 ≤ f8 x) ∧
    (∫ x in (0 : ℝ)..1, f8 x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont f8 f8 t ≤ 12364 / 15625) := by
  have h := P10.continuous_peak_cert_sound (N := 8) (by decide) bCand8 1000 12364 15625
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  refine ⟨h.1, h.2.2.2.1, ?_⟩
  intro t
  simpa using h.2.2.2.2 t

/-- Candidato racional optimizado `N = 16` (`D = 1000`). -/
def bCand16 : Fin 16 → ℕ
  | ⟨0, _⟩ => 103
  | ⟨1, _⟩ => 75
  | ⟨2, _⟩ => 72
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 35
  | ⟨5, _⟩ => 33
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 39
  | ⟨8, _⟩ => 73
  | ⟨9, _⟩ => 141
  | ⟨10, _⟩ => 76
  | ⟨11, _⟩ => 68
  | ⟨12, _⟩ => 95
  | ⟨13, _⟩ => 47
  | ⟨14, _⟩ => 56
  | _ => 87

/-- **Certificado continuo Lean (`N = 16`, estrictamente `< 0.78`):**
`f_16 ≥ 0`, `∫_0^1 f_16 = 1` y `(f_16 * f_16)(t) ≤ 24301 / 31250` (`0.777632`)
para todo `t : ℝ`. -/
theorem cert_continuo_N16 :
    let f16 := P09.InterfazP10.stepFn (fun i => (P09.InterfazP10.ratWeight bCand16 1000 i : ℝ))
    (∀ x : ℝ, 0 ≤ f16 x) ∧
    (∫ x in (0 : ℝ)..1, f16 x = 1) ∧
    (∀ t : ℝ, P09.Continuo.convCont f16 f16 t ≤ 24301 / 31250) := by
  have h := P10.continuous_peak_cert_sound (N := 16) (by decide) bCand16 1000 24301 31250
    (by decide) (by decide) (by decide) (by decide)
  dsimp only at h ⊢
  refine ⟨h.1, h.2.2.2.1, ?_⟩
  intro t
  simpa using h.2.2.2.2 t

end P10.Certificados

end
