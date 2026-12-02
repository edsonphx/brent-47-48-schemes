import Brent.Paper2.Residual.RelativeFrame
import Brent.Paper2.Residual.RelativeAugmentedChart
import Brent.Paper2.Nonlinear.ReceivingAnchorData
import Brent.Paper2.Nonlinear.RegularAt

/-!
Physical common-total transport at the actual receiving source.

Unlike an abstract source satisfying the desired total, this
construction takes Receiving.aggregate itself as input. The
transport is applied to both aggregates and subsequently to the
fixed slice change of the relative polynomial chart.

The remaining inputs are the common moduli, graph-shift identities,
and invertibility of the actual lower graph frame. No commutator
vanishing or divisor dominance is inferred from the total identity.
-/
namespace Brent.Paper2.Residual.RelativeTransport

open scoped BigOperators
open Nonlinear
open RelativeFrame
open Receiving (GraphBase Source Input)
open PhysicalSource (M8)

section Ring
variable {R : Type*} [CommRing R]
abbrev Full := Matrix (Fin 8) (Fin 64) R
abbrev Half := Matrix (Fin 4) (Fin 64) R

def lo (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
def hi (i : Fin 4) : Fin 8 := ⟨4+i.val,by omega⟩

def full (s : Fin 8 → Matrix (Fin 8) (Fin 8) R) : Full (R:=R) :=
  fun k j => s k (Fin.ofNat 8 (j.val/8)) (Fin.ofNat 8 j.val)

def upper (s : Fin 8 → Matrix (Fin 8) (Fin 8) R) : Half (R:=R) :=
  fun k j => full s (lo k) j

def lower (s : Fin 8 → Matrix (Fin 8) (Fin 8) R) : Half (R:=R) :=
  fun k j => full s (hi k) j

theorem stack_halves (s : Fin 8 → Matrix (Fin 8) (Fin 8) R) :
    stack (upper s) (lower s)=full s := by
  ext i j
  fin_cases i <;> rfl

theorem stack_add (a b c d : Half (R:=R)) :
    stack (a+b) (c+d)=stack a c+stack b d := by
  ext i j
  by_cases hi : i.val<4 <;> simp [stack,hi]

/-- The fixed operation used by Receiving.sliceChange: row 6 receives
three times row 7. The definition acts directly on the flattening. -/
def sliceMatrix : Matrix (Fin 8) (Fin 8) R :=
  fun i j => (if i=j then 1 else 0)+(if i=6 ∧ j=7 then 3 else 0)

def change (T : Full (R:=R)) : Full (R:=R) :=
  sliceMatrix*T

theorem change_entry (T : Full (R:=R)) (k : Fin 8) (j : Fin 64) :
    change T k j=if k=6 then T 6 j+3*T 7 j else T k j := by
  simp only [change,sliceMatrix,Matrix.mul_apply,add_mul,
    Finset.sum_add_distrib]
  by_cases hk : k=6
  · subst k
    simp
  · simp [hk]

theorem change_add (A B : Full (R:=R)) : change (A+B)=change A+change B := by
  exact Matrix.mul_add _ _ _

end Ring

section Physical
variable {K : Type*} [Field K] [DecidableEq K]

theorem slice_change (s : Fin 8 → M8 (K:=K)) :
    change (full s)=full (Receiving.sliceChange s) := by
  ext k j
  rw [change_entry]
  by_cases hk : k=6
  · subst k
    rfl
  · simp [full,Receiving.sliceChange,hk]

theorem upper_total (s : Source K)
    (hg : ∀ h, OriginalTotal.graphShift s.base.A s.base.T
      s.base.c s.base.z s.base.y h=
      OriginalTotal.shiftFromPhysical s.base.physical h) :
    upper (Receiving.total s)=upperTensor s.base-
      graphMatrix s.base*lowerTensor s.base := by
  rw [← flatten_graph,show OriginalTotal.graphShift s.base.A s.base.T
    s.base.c s.base.z s.base.y=OriginalTotal.shiftFromPhysical s.base.physical
    from funext hg]
  ext i j
  have hlt : (lo i).val<4 := i.isLt
  have hf : Fin.ofNat 4 (lo i).val=i := by
    apply Fin.ext
    simp [lo,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
  simp only [upper,full,Receiving.total,hlt,if_true,hf,
    upperTensor,flatten,Matrix.sub_apply,OriginalTotal.upper,
    OriginalTotal.shiftFromPhysical,PhysicalSource.D,PhysicalSource.graded]
  split
  · rfl
  · simp

theorem lower_total (s : Source K)
    (hg : ∀ h, OriginalTotal.graphShift s.base.A s.base.T
      s.base.c s.base.z s.base.y h=
      OriginalTotal.shiftFromPhysical s.base.physical h) :
    lower (Receiving.total s)=lowerGraph s.base*lowerTensor s.base := by
  rw [← flatten_shift_graph s.base hg]
  ext i j
  have hlt : ¬ (hi i).val<4 := by simp [hi]
  have hf : Fin.ofNat 4 (hi i).val=i := by
    apply Fin.ext
    simp [hi,Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  simp [lower,full,Receiving.total,hlt,hf,flatten]

theorem receiver_upper_zero (s : Source K) (v : Input K) :
    upper (Receiving.aggregate s v 0)=0 := by
  ext i j
  have hlt : (lo i).val<4 := i.isLt
  simp [upper,full,Receiving.aggregate,hlt]

theorem upper_add (s : Source K) (v : Input K) :
    upper (Receiving.aggregate s v 0)+upper (Receiving.aggregate s v 1)=
      upper (Receiving.total s) := by
  ext i j
  exact congrFun (congrFun (Receiving.total_identity s v (lo i))
    (Fin.ofNat 8 (j.val/8))) (Fin.ofNat 8 j.val)

theorem lower_add (s : Source K) (v : Input K) :
    lower (Receiving.aggregate s v 0)+lower (Receiving.aggregate s v 1)=
      lower (Receiving.total s) := by
  ext i j
  exact congrFun (congrFun (Receiving.total_identity s v (hi i))
    (Fin.ofNat 8 (j.val/8))) (Fin.ofNat 8 j.val)

/-- The input unit is tied to the actual moving lower graph matrix,
rather than a freely chosen compensating frame. -/
structure FrameData (β γ : GraphBase K) where
  movingUnit : (RelativeFrame.M (K:=K))ˣ
  moving_eq : (movingUnit : RelativeFrame.M (K:=K))=lowerGraph γ
  upper_eq : upperTensor β=upperTensor γ
  lower_eq : lowerTensor β=lowerTensor γ
  ref_shift : ∀ h, OriginalTotal.graphShift β.A β.T β.c β.z β.y h=
    OriginalTotal.shiftFromPhysical β.physical h
  mov_shift : ∀ h, OriginalTotal.graphShift γ.A γ.T γ.c γ.z γ.y h=
    OriginalTotal.shiftFromPhysical γ.physical h

def transported (β : GraphBase K) (s : Source K) (v : Input K)
    (f : FrameData β s.base) (g : Fin 2) : Full (R:=K) :=
  let t := Receiving.aggregate s v g
  change (stack
    (top (graphMatrix β) (graphMatrix s.base) f.movingUnit (upper t) (lower t))
    (bottom (lowerGraph β) f.movingUnit (lower t)))

/-- All 512 physical tensor entries, before any packing, agree with
the actual reference total. This result does not use the cubic or
nonlinear compatibility; it is an exact frame identity. -/
theorem transported_total (β : GraphBase K) (s : Source K) (v : Input K)
    (f : FrameData β s.base) (r : Source K) (hr : r.base=β) :
    transported β s v f 0+transported β s v f 1=
      full (Receiving.sliceChange (Receiving.total r)) := by
  unfold transported
  dsimp only
  rw [← change_add,← stack_add,← top_add,← bottom_add,
    upper_add,lower_add,upper_total s f.mov_shift,lower_total s f.mov_shift]
  have hc := common_total (graphMatrix β) (graphMatrix s.base)
    (lowerGraph β) f.movingUnit (upperTensor s.base) (lowerTensor s.base)
  rw [f.moving_eq] at hc
  rw [hc.1,hc.2,← f.upper_eq,← f.lower_eq]
  have hu := upper_total r (by simpa only [hr] using f.ref_shift)
  have hl := lower_total r (by simpa only [hr] using f.ref_shift)
  rw [hr] at hu hl
  rw [← hu,← hl,stack_halves,slice_change]

/-- The actual separating five-minor vanishes identically, not
merely at the marked point or modulo a prime. -/
theorem transported_minor (β : GraphBase K) (s : Source K) (v : Input K)
    (f : FrameData β s.base) :
    Geometry.ActualReceiverMinor.minor (transported β s v f 0)=0 := by
  unfold Geometry.ActualReceiverMinor.minor transported
  dsimp only
  rw [receiver_upper_zero]
  exact RelativeFrame.receiver_minor_zero (graphMatrix β) (graphMatrix s.base)
    (lowerGraph β) f.movingUnit (lower (Receiving.aggregate s v 0))
    sliceMatrix Geometry.ActualReceiverMinor.rows Geometry.ActualReceiverMinor.cols

/-- Direct binding of the transported matrices to the reference
total at the level of the 256 packed physical equations. -/
theorem packed_total (β : GraphBase K) (s : Source K) (v : Input K)
    (f : FrameData β s.base) (r : Source K) (hr : r.base=β)
    (i : Fin 256) :
    let k := Fin.ofNat 8 (i.val/32)
    let j := Fin.ofNat 32 i.val
    let row := Spectral.TransferJacobian.row j
    let col := Spectral.TransferJacobian.col (RationalAnchor.parity k) j
    transported β s v f 0 k ⟨8*row.val+col.val,by omega⟩+
      transported β s v f 1 k ⟨8*row.val+col.val,by omega⟩=
      Receiving.sliceChange (Receiving.total r) k row col := by
  dsimp only
  let k : Fin 8 := Fin.ofNat 8 (i.val/32)
  let j : Fin 32 := Fin.ofNat 32 i.val
  let row := Spectral.TransferJacobian.row j
  let col := Spectral.TransferJacobian.col (RationalAnchor.parity k) j
  have he := congrFun (congrFun (transported_total β s v f r hr) k)
    (⟨8*row.val+col.val,by have := row.isLt; have := col.isLt; omega⟩ : Fin 64)
  have hrow : Fin.ofNat 8 ((8*row.val+col.val)/8)=row := by
    apply Fin.ext
    have h := col.isLt
    have hr' := row.isLt
    simp [Fin.ofNat]
    omega
  have hcol : Fin.ofNat 8 (8*row.val+col.val)=col := by
    apply Fin.ext
    simp [Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt col.isLt]
  simpa only [Matrix.add_apply,full,hrow,hcol,k,j,row,col] using he

end Physical

section Regular
variable {R K : Type*} [CommRing R] [Field K] [DecidableEq K]

/-- The archived rational anchor is an actual open point of the lower
graph frame. This determinant test uses its original matrix formula. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lowerGraph_anchor_nonzero :
    (lowerGraph Receiving.anchorBase).det≠0 := by decide +kernel

/-- Regular lifting of the actual lower graph matrix automatically
supplies the unit required by the common-total frame. -/
theorem lowerGraph_unit_of_regular (C : RegularAt.Context R K)
    (γ : GraphBase K)
    (h : RegularAt.MatAt C (lowerGraph γ) (lowerGraph Receiving.anchorBase)) :
    IsUnit (lowerGraph γ) := by
  obtain ⟨M,he,hm⟩ := RegularAt.matrix_lift C h
  have hu : IsUnit M.det := C.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]
    exact lowerGraph_anchor_nonzero)
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have h' := hM.map (RingHom.mapMatrix C.emb)
  simpa only [RingHom.mapMatrix_apply,he] using h'

end Regular
end Brent.Paper2.Residual.RelativeTransport
