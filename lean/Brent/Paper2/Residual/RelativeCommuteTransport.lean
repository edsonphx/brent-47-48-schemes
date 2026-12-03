import Brent.Paper2.Nonlinear.ReceivingNormalizationCertificate
import Brent.Paper2.Residual.RelativeFrameAt
import Brent.Paper2.Residual.RelativeCenteredPair

/-! Simultaneous linear recombination and change of normalizing
reference preserve pairwise commutativity. This is the precise
algebraic bridge from the physical nonlinear commutators to the
generator commutators in RelativeCenteredPair.RegularPair.
No equality of the old and new reference matrices is required. -/
namespace Brent.Paper2.Residual.RelativeCommuteTransport
open scoped BigOperators
open Nonlinear RegularAt RelativeFrameAt RelativeFrame RelativeTransport
open RelativeSourceSubstitution (K ctx)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeGraphSource (referenceBase movingBase)
open RelativeCenteredPair (reference generator)
noncomputable section

section Algebra
variable {F : Type*} [Field F] [DecidableEq F]
abbrev Mat (F : Type*) := Matrix (Fin 8) (Fin 8) F

def linear (A : Fin 8 → Mat F) (c : Fin 8 → F) : Mat F :=
  ∑ i : Fin 8,c i • A i

theorem linear_mul (A : Fin 8 → Mat F) (c : Fin 8 → F) (B : Mat F) :
    linear A c*B=linear (fun i => A i*B) c := by
  simp only [linear,Finset.sum_mul,Matrix.smul_mul]

theorem commute_linear_right (A : Mat F) (T : Fin 8 → Mat F)
    (h : ∀ i, Commute A (T i)) (c : Fin 8 → F) :
    Commute A (linear T c) := by
  show A*linear T c=linear T c*A
  simp only [linear,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h i).eq]

theorem linear_commutes (T : Fin 8 → Mat F)
    (h : ∀ i j, Commute (T i) (T j)) (c d : Fin 8 → F) :
    Commute (linear T c) (linear T d) := by
  apply commute_linear_right
  intro i
  exact (commute_linear_right (T i) T (h i) c).symm

theorem commute_inverse_of_units (X D E : Mat F)
    (hDE : D*E=1) (hED : E*D=1) (hXD : Commute X D) :
    Commute X E := by
  show X*E=E*X
  calc
    X*E = (E*D)*X*E := by rw [hED,one_mul]
    _ = E*(D*X)*E := by noncomm_ring
    _ = E*(X*D)*E := by rw [hXD.eq]
    _ = E*X*(D*E) := by noncomm_ring
    _ = E*X := by rw [hDE,mul_one]

/-- For any two new linear slices, their normalized ratios commute
using any invertible new reference lying in the same linear span. -/
theorem rebase (A : Fin 8 → Mat F) (B Bi : Mat F)
    (hB : B*Bi=1) (hBi : Bi*B=1)
    (h : ∀ i j, Commute (A i*Bi) (A j*Bi))
    (c d r : Fin 8 → F) (Ri : Mat F)
    (hR : linear A r*Ri=1) (hRi : Ri*linear A r=1) :
    Commute (linear A c*Ri) (linear A d*Ri) := by
  let N : Fin 8 → Mat F := fun i => A i*Bi
  let X := linear N c
  let Y := linear N d
  let D := linear N r
  let E := B*Ri
  have hXY : Commute X Y := linear_commutes N h c d
  have hXD : Commute X D := linear_commutes N h c r
  have hYD : Commute Y D := linear_commutes N h d r
  have hD : D=linear A r*Bi := (linear_mul A r Bi).symm
  have hDE : D*E=1 := by
    rw [hD]
    change (linear A r*Bi)*(B*Ri)=1
    calc
      _ = linear A r*((Bi*B)*Ri) := by noncomm_ring
      _ = 1 := by rw [hBi,one_mul,hR]
  have hED : E*D=1 := by
    rw [hD]
    change (B*Ri)*(linear A r*Bi)=1
    calc
      _ = B*((Ri*linear A r)*Bi) := by noncomm_ring
      _ = 1 := by rw [hRi,one_mul,hB]
  have hXE : Commute X E := commute_inverse_of_units X D E hDE hED hXD
  have hYE : Commute Y E := commute_inverse_of_units Y D E hDE hED hYD
  have hX : X*E=linear A c*Ri := by
    dsimp only [X,N,E]
    rw [← linear_mul]
    calc
      _ = linear A c*((Bi*B)*Ri) := by noncomm_ring
      _ = _ := by rw [hBi,one_mul]
  have hY : Y*E=linear A d*Ri := by
    dsimp only [Y,N,E]
    rw [← linear_mul]
    calc
      _ = linear A d*((Bi*B)*Ri) := by noncomm_ring
      _ = _ := by rw [hBi,one_mul]
  rw [← hX,← hY]
  exact (hXY.mul_right hXE).mul_left
    (hYE.symm.mul_right (Commute.refl E))

theorem rebase_inverse (A : Fin 8 → Mat F) (B : Mat F)
    (hB : B.det≠0)
    (h : ∀ i j, Commute (A i*Receiving.inv B) (A j*Receiving.inv B))
    (c d r : Fin 8 → F) (hR : (linear A r).det≠0) :
    Commute (linear A c*Receiving.inv (linear A r))
      (linear A d*Receiving.inv (linear A r)) :=
  rebase A B (Receiving.inv B) (Receiving.inv_right B hB)
    (Receiving.inv_left B hB) h c d r _
    (Receiving.inv_right _ hR) (Receiving.inv_left _ hR)

end Algebra

section Physical

def upperMix : Matrix (Fin 4) (Fin 4) K :=
  upperRight (graphMatrix referenceBase) (graphMatrix movingBase) movingUnit

def lowerMix : Matrix (Fin 4) (Fin 4) K :=
  lowerRight (lowerGraph referenceBase) movingUnit

/-- The actual block-triangular transport as one first-mode
matrix, in the physical ordering of the eight slices. -/
def preMix : Matrix (Fin 8) (Fin 8) K :=
  fun i j => if i.val<4 then
    if j.val<4 then if i=j then 1 else 0
    else upperMix (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else if j.val<4 then 0
    else lowerMix (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def weights : Matrix (Fin 8) (Fin 8) K := sliceMatrix*preMix

theorem preMix_binding (T : Fin 8 → Mat K) :
    preMix*full T=
      stack (top (graphMatrix referenceBase) (graphMatrix movingBase) movingUnit
        (upper T) (lower T))
      (bottom (lowerGraph referenceBase) movingUnit (lower T)) := by
  ext i j
  fin_cases i <;>
    simp [preMix,upperMix,lowerMix,full,upper,lower,lo,hi,stack,top,bottom,
      Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ] <;> ring

theorem weighted_flat (g : Fin 2) :
    actualFlat g=weights*full (Receiving.aggregate actualSource actualInput g) := by
  unfold actualFlat transported
  change sliceMatrix*stack _ _=weights*_
  rw [← preMix_binding,weights,Matrix.mul_assoc]

theorem slices_linear (g : Fin 2) (k : Fin 8) :
    slices g k=linear (Receiving.aggregate actualSource actualInput g) (weights k) := by
  ext i j
  change actualFlat g k (entryIndex i j)=_
  rw [weighted_flat]
  simp [linear,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,full,entryIndex_left,entryIndex_right]

theorem reference_nonzero (g : Fin 2) : (reference slices g).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det (reference slices g)).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx (slices_regular g 4)
      (RelativeCenteredPair.anchor_ref_nonzero g))).ne_zero

/-- The old reference is slice 5 for the receiver and slice 1
for the donor, before first-mode transport. Both are actual
regular invertible matrices at the rational anchor. -/
def oldRefIndex (g : Fin 2) : Fin 8 := if g=0 then 5 else 1

def oldReference (g : Fin 2) : Mat K :=
  Receiving.aggregate actualSource actualInput g (oldRefIndex g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem old_anchor_nonzero (g : Fin 2) :
    (Receiving.aggregate Receiving.anchorSource Receiving.anchorInput g
      (oldRefIndex g)).det≠0 := by
  fin_cases g
  · exact Nonlinear.ReceivingNormalizationCertificate.reference_nonsingular
  · have h := congrArg Matrix.det Receiving.anchor_donor_inverse_left
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    change (PhysicalSource.D Receiving.anchorBase.physical 1).det = 0 at hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h

theorem oldReference_nonzero (g : Fin 2) : (oldReference g).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det (oldReference g)).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (RelativeAggregateRegular.aggregate_regular g (oldRefIndex g))
      (old_anchor_nonzero g))).ne_zero

/-- This is the sole commutator input to the transported pair:
pairwise normalized commutation of the original physical slices.
All changes of reference and first-mode mixing are discharged. -/
theorem transported_commutes
    (h : ∀ g i j,
      Commute (Receiving.aggregate actualSource actualInput g i*
        Receiving.inv (oldReference g))
      (Receiving.aggregate actualSource actualInput g j*
        Receiving.inv (oldReference g)))
    (g : Fin 2) (i j : Fin 8) :
    Commute (slices g i*Receiving.inv (reference slices g))
      (slices g j*Receiving.inv (reference slices g)) := by
  have hR := reference_nonzero g
  change (slices g 4).det≠0 at hR
  rw [slices_linear] at hR
  have hc := rebase_inverse (Receiving.aggregate actualSource actualInput g)
    (oldReference g) (oldReference_nonzero g) (h g)
    (weights i) (weights j) (weights 4) hR
  simpa only [reference,← slices_linear] using hc

theorem generator_commutes
    (h : ∀ g i j,
      Commute (Receiving.aggregate actualSource actualInput g i*
        Receiving.inv (oldReference g))
      (Receiving.aggregate actualSource actualInput g j*
        Receiving.inv (oldReference g)))
    (g : Fin 2) (k : Fin 8) :
    Commute (generator slices g)
      (slices g k*Receiving.inv (reference slices g)) :=
  transported_commutes h g 6 k

end Physical
end
end Brent.Paper2.Residual.RelativeCommuteTransport
