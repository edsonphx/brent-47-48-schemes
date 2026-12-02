import Brent.Paper2.Nonlinear.Agent30OddRankBoundaryUnits
import Brent.Paper2.Nonlinear.Agent30OddRankElimination

/-! The actual odd donor determinant is a unit in the boundary algebra.
The two residue points certify the norm of one element of that algebra;
no splitting of the generic quadratic is assumed. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankDonorUnits
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankBoundary
open Agent30OddRankBoundaryUnits ModularRegularAt
open Receiving Receiving.ActualNumerators
open Receiving.Agent29FinalBoundaryTransfer (line0 line1)
open Receiving.Agent29FinalBoundaryUnits (donorA donorB donorAtRoot donorAtRoot_nonzero)
open Agent30OddRankInterfaces (referenceAt donorAt)
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def actualA : Matrix (Fin 8) (Fin 8) K :=
  let s := EtaArchive.actualSource base
  let M := DonorCompatibility.normD s
  (line0 aRight*mixRight s firstRoot secondRoot 3) • M 2-
    (line0 aRight*mixRight s firstRoot secondRoot 1) • M 3

def actualB : Matrix (Fin 8) (Fin 8) K :=
  let s := EtaArchive.actualSource base
  let M := DonorCompatibility.normD s
  (mixLeft s firstRoot secondRoot 3+line1 aLeft aRight*mixRight s firstRoot secondRoot 3) • M 2-
    (mixLeft s firstRoot secondRoot 1+line1 aLeft aRight*mixRight s firstRoot secondRoot 1) • M 3

theorem actualA_regular : MatAt (ctx ()) actualA donorA := by
  let C := ctx ()
  have h := referenceAt ()
  have hD := donorAt ()
  have hline0 := ModularRegularAt.div C (ModularRegularAt.neg C
    (ModularRegularAt.one C)) h.e Worker15.witness_em_unit
  exact matrix_sub C
    (matrix_smul C (ModularRegularAt.mul C hline0 hD.right3) hD.D2)
    (matrix_smul C (ModularRegularAt.mul C hline0 hD.right1) hD.D3)

theorem actualB_regular : MatAt (ctx ()) actualB donorB := by
  let C := ctx ()
  have h := referenceAt ()
  have hD := donorAt ()
  have hline1 := ModularRegularAt.div C (ModularRegularAt.neg C h.a)
    h.e Worker15.witness_em_unit
  exact matrix_sub C
    (matrix_smul C (ModularRegularAt.add C hD.left3
      (ModularRegularAt.mul C hline1 hD.right3)) hD.D2)
    (matrix_smul C (ModularRegularAt.add C hD.left1
      (ModularRegularAt.mul C hline1 hD.right1)) hD.D3)

def genericDonor : Matrix (Fin 8) (Fin 8) GenericBoundary :=
  actualA.map (AdjoinRoot.of genericQuadratic)+AdjoinRoot.root genericQuadratic •
    actualB.map (AdjoinRoot.of genericQuadratic)

theorem genericDonor_unit : IsUnit genericDonor := by
  obtain ⟨A,hAj,hAm⟩ := matrix_lift (ctx ()) actualA_regular
  obtain ⟨B,hBj,hBm⟩ := matrix_lift (ctx ()) actualB_regular
  let N : Matrix (Fin 8) (Fin 8) LocalBoundary := A.map ofLocal+z • B.map ofLocal
  have hr (i : Fin 2) : N.map (residue i)=donorAtRoot i := by
    ext a b
    simp only [N,donorAtRoot,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_mul,residue_of,residue_z]
    change mark () (A a b)+(OddRuling.boundaryPoints i).1*mark () (B a b)=_
    rw [← hAm,← hBm] <;> rfl
  have hu : IsUnit N := matrix_unit_of_two_residues N (fun i => by
    rw [hr]; exact donorAtRoot_nonzero i)
  have hg : N.map genericMap=genericDonor := by
    ext a b
    simp only [N,genericDonor,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_mul,ofLocal,z,genericMap,AdjoinRoot.map_of,AdjoinRoot.map_root]
    rw [← hAj,← hBj] <;> rfl
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← hg,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (((Matrix.isUnit_iff_isUnit_det _).mp hu).map genericMap)

end
end Brent.Paper2.Nonlinear.Agent30OddRankDonorUnits
