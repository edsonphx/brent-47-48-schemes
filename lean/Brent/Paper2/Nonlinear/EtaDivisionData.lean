import Brent.Paper2.Nonlinear.EtaPolynomialData
import Brent.Paper2.Nonlinear.EtaCorrectionData
import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Brent.Paper2.Nonlinear.DotSeparatedList
import Mathlib.Tactic.Ring

/-! Decode each original correction polynomial exactly. Closed list
equalities check the archived strings; all subsequent evaluations use
these independently small integer coefficient lists. -/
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

/-- The original string decoder evaluated by structural character-list splitting. -/
theorem decode_eq_list (n : Nat) (s : String) :
    decode n s = (List.splitOnP (· == '.') s.toList).map
      (fun chars => decodeTerm n (String.ofList chars)) := by
  simp only [decode, DotSeparatedList.splitOn_eq_list, List.map_map, Function.comp_def]

theorem eval_decode {n : Nat} (x : Fin n → K) (s : String) :
    EtaArchive.eval x s=((decode n s).map (value x)).sum := by
  simp only [EtaArchive.eval,decode,List.map_map,Function.comp_def]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f7_decode : decode 4 EtaArchive.f7=f7Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f7_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f7=f7P p := by
  rw [eval_decode,f7_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f9_decode : decode 4 EtaArchive.f9=f9Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f9_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f9=f9P p := by
  rw [eval_decode,f9_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f10_decode : decode 4 EtaArchive.f10=f10Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f10_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f10=f10P p := by
  rw [eval_decode,f10_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f16_decode : decode 4 EtaArchive.f16=f16Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f16_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f16=f16P p := by
  rw [eval_decode,f16_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f17_decode : decode 4 EtaArchive.f17=f17Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f17_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f17=f17P p := by
  rw [eval_decode,f17_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem f18_decode : decode 4 EtaArchive.f18=f18Terms := by
  rw [decode_eq_list]
  decide +kernel

theorem f18_binding (p : Base K) : EtaArchive.eval (![p.A,p.T,p.z,p.w] : Fin 4 → K) EtaArchive.f18=f18P p := by
  rw [eval_decode,f18_decode]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem denomData_decode : decode 6 EtaArchive.denomData=denomDataTerms := by
  rw [decode_eq_list]
  decide +kernel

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
