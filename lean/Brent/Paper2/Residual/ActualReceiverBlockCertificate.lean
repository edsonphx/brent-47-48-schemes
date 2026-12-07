import Brent.Paper2.Residual.ActualReceiverRemainder
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! Use the two four-dimensional diagonal blocks of the even reference.
The cubic makes their determinants equal at the actual root. Thus the
block adjugate is a single nonzero scalar times the full inverse there.
This replaces seven-degree cofactors with three-degree cofactors in
each of the remaining polynomial commutator certificates. -/
namespace Brent.Paper2.Residual.ActualReceiverBlockCertificate
open Nonlinear Receiving CubicBalance
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput block4)
open ActualReceiverAffine (N cubic)
open ActualReceiverRemainder
noncomputable section

def blockAdj {F : Type*} [CommRing F]
    (A : Matrix (Fin 8) (Fin 8) F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => if i.val/4=j.val/4 then
    (block4 A (Fin.ofNat 2 (i.val/4))).adjugate
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else 0

theorem blockAdj_map {F G : Type*} [CommRing F] [CommRing G]
    (f : F →+* G) (A : Matrix (Fin 8) (Fin 8) F) :
    (blockAdj A).map f=blockAdj (A.map f) := by
  ext i j
  by_cases h : i.val/4=j.val/4
  · simp only [blockAdj,Matrix.map_apply,h,if_true]
    have he : (block4 A (Fin.ofNat 2 (i.val/4))).map f=
        block4 (A.map f) (Fin.ofNat 2 (i.val/4)) := rfl
    rw [← he]
    have ha := f.map_adjugate (block4 A (Fin.ofNat 2 (i.val/4)))
    exact (congrArg (fun B : Matrix (Fin 4) (Fin 4) G =>
      B (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)) ha)
  · simp [blockAdj,h]

theorem blockAdj_even (A : M) : even (blockAdj A) := by
  intro i j h
  simp [blockAdj,h]

theorem blockAdj_diagonal (A : M) (g : Fin 2) :
    block (blockAdj A) g=(block A g).adjugate := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem block_det_nonzero (A : M) (he : even A)
    (hd : A.det≠0) (g : Fin 2) : (block A g).det≠0 := by
  have h := congrArg Matrix.det
    (ActualAffineInverse.block_right_inv A he hd g)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

theorem blockAdj_mul (A : M) (he : even A)
    (hb : balanced A) :
    A*blockAdj A=(block A 0).det • (1 : M) := by
  apply ActualDonorDivision.full_eq_of_blocks
  intro g h
  by_cases e : g=h
  · subst h
    change block (A*blockAdj A) g=
      block ((block A 0).det • (1 : M)) g
    rw [block_mul _ _ he,blockAdj_diagonal,Matrix.mul_adjugate,
      block_smul,block_one]
    fin_cases g
    · rfl
    · rw [← hb]
  · rw [off_zero _ (even_mul he (blockAdj_even A)) _ _ e,
        off_zero _ (even_smul _ even_one) _ _ e]

theorem blockAdj_scaled (A : M) (he : even A)
    (hb : balanced A) (hd : A.det≠0) :
    blockAdj A=(block A 0).det • inv A := by
  have h := congrArg (fun B : M => inv A*B) (blockAdj_mul A he hb)
  simpa only [← mul_assoc,inv_left _ hd,one_mul,Matrix.mul_smul,
    mul_one] using h

def referenceValue : M := (N 1).map ev

theorem referenceValue_even : even referenceValue := by
  rw [referenceValue,ref_value]
  apply even_mul
  · exact even_S actualSource actualInput RelativeActualPair.donor_det_nonzero
  · intro i j h
    apply RelativeActualPair.receiving_grade 1
    have hi := i.isLt
    have hj := j.isLt
    omega

theorem referenceValue_balanced : balanced referenceValue := by
  rw [referenceValue,ref_value]
  have h := RelativeReceivingRoot.actual_cubic
  unfold Receiving.cubic at h
  rw [ActualCubic.cubic_matrix_binding _ _ left_nonzero,
    SmallDet.det4_eq,SmallDet.det4_eq] at h
  exact sub_eq_zero.mp h

def blockNumerator (i j : Fin 4) : PM :=
  N i*blockAdj (N 1)*N j-N j*blockAdj (N 1)*N i

theorem commute_of_block (i j : Fin 4)
    (h : ∀ a b, cubic∣blockNumerator i j a b) :
    Commute (value i*inv iRef) (value j*inv iRef) := by
  have hz : (blockNumerator i j).map ev=0 := by
    ext a b
    exact eval_dvd _ (h a b)
  have he : (N i).map ev*blockAdj referenceValue*(N j).map ev=
      (N j).map ev*blockAdj referenceValue*(N i).map ev := by
    apply sub_eq_zero.mp
    simpa only [blockNumerator,Matrix.map_mul,Matrix.map_sub,
      blockAdj_map,referenceValue] using hz
  have hcross := cross_of_scaled_middle i j (blockAdj referenceValue)
    (block referenceValue 0).det
    (block_det_nonzero _ referenceValue_even ref_nonzero 0)
    (blockAdj_scaled _ referenceValue_even referenceValue_balanced ref_nonzero)
    he
  have hr := congrArg (fun X : M => X*inv iRef) hcross
  simpa only [mul_assoc] using hr

theorem receiving_of_blocks
    (h02 : ∀ a b, cubic∣blockNumerator 0 2 a b)
    (h03 : ∀ a b, cubic∣blockNumerator 0 3 a b)
    (h23 : ∀ a b, cubic∣blockNumerator 2 3 a b) :
    ActualPhysicalClosure.ReceivingCompatible :=
  receiving_of_commutes (commute_of_block 0 2 h02)
    (commute_of_block 0 3 h03) (commute_of_block 2 3 h23)

end
end Brent.Paper2.Residual.ActualReceiverBlockCertificate
