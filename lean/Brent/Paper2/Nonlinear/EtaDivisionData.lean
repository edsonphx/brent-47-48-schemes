import Brent.Paper2.Nonlinear.EtaPolynomialData
import Brent.Paper2.Nonlinear.EtaArchiveCharacters
import Brent.Paper2.Nonlinear.EtaCorrectionData
import Brent.Paper2.Nonlinear.DotSeparatedList
import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Mathlib.Tactic.Ring

/-! Decode each original correction polynomial exactly. Closed list
equalities check the archived strings; all subsequent evaluations use
these independently small integer coefficient lists. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.Receiving.EtaDivisionData
open PhysicalSource
open GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def decodeTerm (n : Nat) (s : String) : Term n :=
  (fun i => EtaArchive.digit (s.toList.getD i.val '0'),
    EtaArchive.signed (EtaArchive.unsigned (s.toList.drop n)))
def decode (n : Nat) (s : String) : List (Term n) :=
  (s.splitOn ".").map (decodeTerm n)

/-- The unchanged base-64 alphabet, exposed as a character list so
closed checks do not repeatedly decode its UTF-8 string. -/
def decodeDigit (c : Char) : Nat :=
  (['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z', '-', '_'] : List Char).idxOf c

private theorem digit_eq_decodeDigit (c : Char) :
    EtaArchive.digit c = decodeDigit c := by
  exact congrArg (fun cs : List Char => cs.idxOf c)
    EtaArchiveCharacters.alphabet_chars

def decodeChars (n : Nat) (cs : List Char) : Term n :=
  (fun i => decodeDigit (cs.getD i.val '0'),
    EtaArchive.signed ((cs.drop n).foldl (fun a c => 64*a+decodeDigit c) 0))

theorem decode_eq_chars (n : Nat) (s : String) :
    decode n s = (List.splitOnP (· == '.') s.toList).map (decodeChars n) := by
  simp only [decode, DotSeparatedList.splitOn_eq_list, List.map_map,
    Function.comp_def, decodeTerm, String.toList_ofList,
    EtaArchive.unsigned, digit_eq_decodeDigit]
  rfl

theorem eval_decode {n : Nat} (x : Fin n → K) (s : String) :
    EtaArchive.eval x s=((decode n s).map (value x)).sum := by
  simp only [EtaArchive.eval,decode,List.map_map,Function.comp_def]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f7_decode : decode 4 EtaArchive.f7=f7Terms := by
  exact (decode_eq_chars 4 EtaArchive.f7).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f7_chars).trans (by decide +kernel))

theorem f7_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f7=f7P p := by
  rw [eval_decode,f7_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f9_decode : decode 4 EtaArchive.f9=f9Terms := by
  exact (decode_eq_chars 4 EtaArchive.f9).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f9_chars).trans (by decide +kernel))

theorem f9_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f9=f9P p := by
  rw [eval_decode,f9_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f10_decode : decode 4 EtaArchive.f10=f10Terms := by
  exact (decode_eq_chars 4 EtaArchive.f10).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f10_chars).trans (by decide +kernel))

theorem f10_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f10=f10P p := by
  rw [eval_decode,f10_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f16_decode : decode 4 EtaArchive.f16=f16Terms := by
  exact (decode_eq_chars 4 EtaArchive.f16).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f16_chars).trans (by decide +kernel))

theorem f16_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f16=f16P p := by
  rw [eval_decode,f16_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f17_decode : decode 4 EtaArchive.f17=f17Terms := by
  exact (decode_eq_chars 4 EtaArchive.f17).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f17_chars).trans (by decide +kernel))

theorem f17_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f17=f17P p := by
  rw [eval_decode,f17_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f18_decode : decode 4 EtaArchive.f18=f18Terms := by
  exact (decode_eq_chars 4 EtaArchive.f18).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 4))
        EtaArchiveCharacters.f18_chars).trans (by decide +kernel))

theorem f18_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f18=f18P p := by
  rw [eval_decode,f18_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem denomData_decode : decode 6 EtaArchive.denomData=denomDataTerms := by
  exact (decode_eq_chars 6 EtaArchive.denomData).trans
    ((congrArg (fun cs : List Char =>
      (List.splitOnP (· == '.') cs).map (decodeChars 6))
        EtaArchiveCharacters.denomData_chars).trans (by decide +kernel))

theorem denomData_binding (p : Base K) : EtaArchive.eval (![p.s,p.r,p.A,p.T,p.z,p.w] : Fin 6 → K) EtaArchive.denomData=denomDataP p := by
  rw [eval_decode,denomData_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f7_factor (p : Base K) : f7P p= -F p := by
  simp [f7P,f7Terms,value,Fin.prod_univ_succ,F,hn,dn,BN,tr,det,
    PhysicalSource.L] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f9_factor (p : Base K) : f9P p= -lvN p := by
  simp [f9P,f9Terms,value,Fin.prod_univ_succ,lvN,F,hn,dn,BN,tr,det,
    PhysicalSource.L] <;> ring

theorem etaDen_binding (p : Base K) :
    EtaArchive.denominator p.A p.T p.s p.r p.z p.w=etaDen p := by
  exact denomData_binding p

end Brent.Paper2.Nonlinear.Receiving.EtaDivisionData
