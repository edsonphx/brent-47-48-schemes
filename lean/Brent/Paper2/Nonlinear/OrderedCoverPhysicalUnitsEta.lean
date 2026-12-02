import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsCubic
import Brent.Paper2.Residual.RelativeMovingRegular

/-! Exact regularity of the encoded eta denominator polynomials. These
proofs evaluate the original integer polynomials through a common
coefficient ring. They do not reduce an arbitrary rational function
modulo the witness prime. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
open ModularRegularAt
open RankSource
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem eta_term_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : Nat} (x : Fin n → R) (s : String) :
    f (Receiving.EtaArchive.term x s) =
      Receiving.EtaArchive.term (fun i => f (x i)) s := by
  simp only [Receiving.EtaArchive.term,map_mul,map_intCast,map_prod,map_pow]

theorem eta_eval_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : Nat} (x : Fin n → R) (s : String) :
    f (Receiving.EtaArchive.eval x s) =
      Receiving.EtaArchive.eval (fun i => f (x i)) s := by
  unfold Receiving.EtaArchive.eval
  generalize s.splitOn "." = L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,map_add,eta_term_map,ih]

theorem eta_eval_regular {R F L : Type*} [CommRing R] [Field F] [Field L]
    (C : Context R F L) {n : Nat} {x : Fin n → F} {y : Fin n → L}
    (h : ∀ i, At C (x i) (y i)) (s : String) :
    At C (Receiving.EtaArchive.eval x s) (Receiving.EtaArchive.eval y s) := by
  let a : Fin n → R := fun i => ModularRegularAt.lift C (h i)
  have he : (fun i => C.emb (a i)) = x :=
    funext (fun i => lift_emb C (h i))
  have hm : (fun i => C.mark (a i)) = y :=
    funext (fun i => lift_mark C (h i))
  exact ⟨Receiving.EtaArchive.eval a s,
    by rw [eta_eval_map,he],by rw [eta_eval_map,hm]⟩

open RankPhysical

theorem eta_f9_regular (o : Fin 2) :
    At (ctx o)
      (Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
        Receiving.EtaArchive.f9)
      (Receiving.EtaArchive.eval ![anchor.A,anchor.T,anchor.z,anchor.physical.w]
        Receiving.EtaArchive.f9) := by
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact A_regular o
  · exact T_regular o
  · exact z_regular o
  · exact w_regular o

theorem eta_den_regular (o : Fin 2) :
    At (ctx o)
      (Receiving.EtaArchive.denominator base.A base.T base.s base.r base.z base.physical.w)
      (Receiving.EtaArchive.denominator anchor.A anchor.T anchor.s anchor.r anchor.z
        anchor.physical.w) := by
  unfold Receiving.EtaArchive.denominator
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact s_regular o
  · exact r_regular o
  · exact A_regular o
  · exact T_regular o
  · exact z_regular o
  · exact w_regular o

theorem eta_f9_mark :
    Receiving.EtaArchive.eval ![anchor.A,anchor.T,anchor.z,anchor.physical.w]
      Receiving.EtaArchive.f9 = (692 : E) := by decide +kernel

theorem eta_den_mark :
    Receiving.EtaArchive.denominator anchor.A anchor.T anchor.s anchor.r anchor.z
      anchor.physical.w = (783 : E) := by decide +kernel

theorem eta_f9_nonzero :
    Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
      Receiving.EtaArchive.f9 ≠ 0 :=
  generic_ne (eta_f9_regular 0) (by rw [eta_f9_mark]; decide)

theorem eta_den_nonzero :
    Receiving.EtaArchive.denominator base.A base.T base.s base.r base.z
      base.physical.w ≠ 0 :=
  generic_ne (eta_den_regular 0) (by rw [eta_den_mark]; decide)

theorem eta_slot_den_nonzero :
    (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 9) ≠ 0 := by
  change (base.z+1) *
    Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
      Receiving.EtaArchive.f9 ≠ 0
  exact mul_ne_zero (physical_open 0).z1 eta_f9_nonzero

theorem eta_slot_den_with_A_nonzero :
    ((Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 9)) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 11) ≠ 0 :=
  mul_ne_zero eta_slot_den_nonzero (physical_open 0).A

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits

/-! The same evaluation proof works over the actual formal receiving
source. The residue here is rational, not the modular generic mark. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsMarkedEta
open Residual
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase)
open RelativeMovingRegular
open OrderedCoverPhysicalUnits (eta_eval_regular)
noncomputable section

def C : ModularRegularAt.Context Source K Rat :=
  ⟨ctx.emb,ctx.mark,ctx.inj,ctx.unit⟩

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem marked_eta_f9_regular :
    RegularAt.At ctx
      (Receiving.EtaArchive.eval ![movingBase.A,movingBase.T,movingBase.z,
        movingBase.physical.w] Receiving.EtaArchive.f9)
      (Receiving.EtaArchive.eval ![Receiving.anchorBase.A,Receiving.anchorBase.T,
        Receiving.anchorBase.z,Receiving.anchorBase.physical.w] Receiving.EtaArchive.f9) := by
  change ModularRegularAt.At C _ _
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem marked_eta_den_regular :
    RegularAt.At ctx
      (Receiving.EtaArchive.denominator movingBase.A movingBase.T movingBase.s
        movingBase.r movingBase.z movingBase.physical.w)
      (Receiving.EtaArchive.denominator Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.s Receiving.anchorBase.r Receiving.anchorBase.z
        Receiving.anchorBase.physical.w) := by
  change ModularRegularAt.At C _ _
  unfold Receiving.EtaArchive.denominator
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact s_regular
  · exact r_regular
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem marked_eta_f9_unit :
    IsUnit (RegularAt.lift ctx marked_eta_f9_regular) := by
  apply ctx.unit
  rw [RegularAt.lift_mark]
  decide +kernel

theorem marked_eta_den_unit :
    IsUnit (RegularAt.lift ctx marked_eta_den_regular) := by
  apply ctx.unit
  rw [RegularAt.lift_mark]
  decide +kernel

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsMarkedEta
