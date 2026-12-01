/-
Copyright (c) 2026 Gona79. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Gona79
-/
module

public import Lean.Elab.Term.TermElabM
public import MathlibLab.P12.Kronecker
public import C1aBounds.TestigoCuadrado

/-!
# Comprobación de la instancia superior de frontera

`certificados/superior.bin` contiene el binario de alturas en base 2^112.
El elaborador construye bloques naturales de hasta 4096 bytes, unidos por sumas y desplazamientos.
Las desigualdades del literal se comprueban en el kernel.
-/

public section

namespace P12.SuperiorEmpaquetada

open Lean Elab Term

private meta def readPacked (bytes : ByteArray) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, len =>
    if len ≤ 1 then
      if len = 0 then 0 else bytes[start]!.toNat
    else
      let half := len / 2
      readPacked bytes fuel start half +
        (readPacked bytes fuel (start + half) (len - half) <<< (8 * half))

private meta def readPackedExpr (bytes : ByteArray) : Nat -> Nat -> Nat -> Expr
  | 0, _, _ => mkNatLit 0
  | fuel + 1, start, len =>
    if len <= 4096 then
      mkNatLit (readPacked bytes 24 start len)
    else
      let half := len / 2
      mkApp2 (mkConst ``Nat.add)
        (readPackedExpr bytes fuel start half)
        (mkApp2 (mkConst ``Nat.shiftLeft)
          (readPackedExpr bytes fuel (start + half) (len - half))
          (mkNatLit (8 * half)))

elab "p12_packed_witness" : term => do
  let path := "certificados/superior.bin"
  let bytes ← IO.FS.readBinFile path
  if bytes.size != 14 * 262144 then
    throwError "Longitud incorrecta del testigo empaquetado"
  return readPackedExpr bytes 24 0 bytes.size

private noncomputable def packed : ℕ := p12_packed_witness
private def base : ℕ := 2 ^ 112
private def cells : ℕ := 262144
private def mass : ℕ := 63766462834574519
private def peak : ℕ := 11654047819092657266415513098

set_option maxRecDepth 4096

set_option maxHeartbeats 0 in
-- La comprobacion del certificado recorre el entero empaquetado completo.
private theorem packedLt : packed < base ^ cells := by decide +kernel
set_option maxHeartbeats 0 in
-- La comprobacion del certificado recorre el entero empaquetado completo.
private theorem digitLe :
    Kronecker.chk base (10 ^ 14) 21 packed cells = true := by decide +kernel
set_option maxHeartbeats 0 in
-- La comprobacion del certificado recorre el entero empaquetado completo.
private theorem peakLe :
    Kronecker.chk base peak 21 (packed * packed) (2 * cells) = true := by decide +kernel
set_option maxHeartbeats 0 in
-- La comprobacion del certificado recorre el entero empaquetado completo.
private theorem massLe : mass ≤ Kronecker.dsum base 21 packed cells := by decide +kernel

set_option maxHeartbeats 0 in
-- La instancia conecta las comprobaciones completas con el puente continuo.
/-- Testigo superior continuo en la escala local C. -/
theorem certified_upper_bound :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤
        (6110077422976451092894456531124224 : ℝ) / 8132323564866346800956367528162722 := by
  exact Kronecker.exists_admissible_of_packed
    (by decide) packedLt digitLe (by decide) peakLe (by decide) massLe
    (by decide) (by decide)

set_option maxHeartbeats 0 in
-- Reutiliza las cuatro comprobaciones del certificado ya presentes.
/-- Testigo superior con pertenencia explicita a L2. -/
theorem certified_upper_bound_memLp :
    ∃ f : ℝ → ℝ, P11.IsAdmissible f ∧ MeasureTheory.MemLp f 2 ∧
      ∀ t : ℝ, P09.Continuo.convCont f f t ≤
        (6110077422976451092894456531124224 : ℝ) / 8132323564866346800956367528162722 := by
  exact Kronecker.exists_admissible_memLp_of_packed
    (by decide) packedLt digitLe (by decide) peakLe (by decide) massLe
    (by decide) (by decide)

#print axioms certified_upper_bound

end P12.SuperiorEmpaquetada

end
