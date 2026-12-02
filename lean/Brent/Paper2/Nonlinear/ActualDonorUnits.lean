import Brent.Paper2.Nonlinear.DonorReferenceAlgebra
import Brent.Paper2.Nonlinear.ActualAffineInverse
import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.RegularAt

/-! Nonvanishing of the actual donor-intertwiner block is transported
from the corrected rational source. No modular zero test is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualDonorUnits
open PhysicalSource CubicBalance ActualAffineInverse
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem delta_of_reference (b : Base K) (u : UnitOpen b)
    (hd : (D b 1).det≠0) : DonorAlgebra.delta b≠0 := by
  have e := congrArg Matrix.det
    (block_right_inv (D b 1) (donor_even b 1 (by decide)) hd 0)
  rw [Matrix.det_mul,Matrix.det_one,(block_donor b 1 (by decide)).1,
    SourceEvenDet.donor_factor b u 1,Matrix.det_smul,
    Matrix.det_mul,Matrix.det_mul] at e
  intro h
  change (DonorPolynomial.P b 1).det=0 at h
  simp [h] at e

/-- The upper odd donor block is already invertible at the rational
anchor. Its determinant is evaluated before any eight-dimensional
matrix inverse is introduced. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_odd_block :
    (blockAt (D PhysicalSource.anchor 2) 0 1).det≠0 := by
  rw [← SmallDet.det4_eq]
  decide

theorem anchor_intertwiner :
    (blockAt (intertwiner (K:=Rat) anchorBase) 0 1).det≠0 := by
  have hd : (D anchorBase.physical 1).det≠0 := by
    rw [PhysicalReference.anchor_physical]
    exact PhysicalSource.donor_unit
  have hi := even_inv (donor_even anchorBase.physical 1 (by decide)) hd
  have he := block_left_inv (D anchorBase.physical 1)
    (donor_even _ 1 (by decide)) hd 1
  have hd' := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd'
  have hI : (block (inv (D anchorBase.physical 1)) 1).det≠0 := by
    intro h
    simp [h] at hd'
  unfold intertwiner
  rw [blockAt_mul,off_zero _ hi 0 1 (by decide),mul_zero,zero_add]
  change (blockAt (D anchorBase.physical 2) 0 1 *
      block (inv (D anchorBase.physical 1)) 1).det≠0
  rw [Matrix.det_mul]
  apply mul_ne_zero _ hI
  rw [PhysicalReference.anchor_physical]
  exact anchor_odd_block

/-- The existing RegularAt lifts of the two donor matrices suffice.
Only their rational residues, not any unproved determinant identity
over the moving source, enter this nonvanishing argument. -/
theorem intertwiner_nonzero_of_regular
    {S : Type*} [CommRing S] (C : RegularAt.Context S K)
    (b : GraphBase K)
    (h1 : RegularAt.MatAt C (D b.physical 1) (D anchorBase.physical 1))
    (h2 : RegularAt.MatAt C (D b.physical 2) (D anchorBase.physical 2)) :
    (blockAt (intertwiner b) 0 1).det≠0 := by
  have hd : (D anchorBase.physical 1).det≠0 := by
    rw [PhysicalReference.anchor_physical]
    exact PhysicalSource.donor_unit
  have h := RegularAt.matrix_mul C h2 (RegularAt.matrix_inv C h1 hd)
  have hb : RegularAt.MatAt C (blockAt (intertwiner b) 0 1)
      (blockAt (intertwiner (K:=Rat) anchorBase) 0 1) := by
    intro i j
    exact h _ _
  obtain ⟨M,hm,hq⟩ := RegularAt.matrix_lift C hb
  have hn : C.mark M.det≠0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hq]
    exact anchor_intertwiner
  have hne : M.det≠0 := by
    intro hz
    exact hn (by rw [hz,map_zero])
  intro hz
  apply hne
  apply C.inj
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hm,hz,map_zero]

end Brent.Paper2.Nonlinear.Receiving.ActualDonorUnits
