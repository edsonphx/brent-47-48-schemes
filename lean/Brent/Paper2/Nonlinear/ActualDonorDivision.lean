import Brent.Paper2.Nonlinear.DonorDivisionDescent
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! Actual C195 donor-division identities. The two off-diagonal
blocks are the independently checked polynomial identities and their
physical flips; the diagonal blocks vanish by the original grading.
The final cancellation uses the same reference unit as the
receiving resolvent. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualDonorDivision
open PhysicalSource SourceAlternating SourceAffineBinding CubicBalance
open DonorDivisionPolynomial DonorDivisionActualCoefficients DonorDivisionDescent
open GraphReflection
open PhysicalReference (weightedZ)
open ActualAffineInverse (block_left_inv)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def fullMix (b : GraphBase K) (M : M2 (K:=K)) (h : Fin 2) : M8 (K:=K) :=
  M h 0 • D b.physical 2+M h 1 • D b.physical 3

def Lrow (b : GraphBase K) (i : Fin 4) : M8 (K:=K) :=
  (R b.physical i).transpose*Om b.physical

theorem Lrow_even (b : GraphBase K) (i : Fin 4) (hi : i.val<2) :
    even (Lrow b i) :=
  even_mul (even_transpose (receiver_even _ _ hi)) (omega_even _)

theorem blockAt_even_mul (A B : M8) (ha : even A) (g h : Fin 2) :
    blockAt (A*B) g h=block A g*blockAt B g h := by
  rw [blockAt_mul]
  fin_cases g
  · rw [off_zero A ha 0 1 (by decide),zero_mul,add_zero]
    rfl
  · rw [off_zero A ha 1 0 (by decide),zero_mul,zero_add]
    rfl

theorem fullMix_block (b : GraphBase K) (M : M2) (h g k : Fin 2) :
    blockAt (fullMix b M h) g k=
      if g=k then 0 else rawMix (if g=0 then b.physical else flip b.physical) M h := by
  ext i j
  fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [fullMix,rawMix,blockAt,D,graded,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.ofNat]

theorem Lrow_block (b : GraphBase K) (i : Fin 4) (hi : i.val<2) (g : Fin 2) :
    block (Lrow b i) g=
      (receiver (if g=0 then b.physical else flip b.physical) i).transpose*
       omega (if g=0 then b.physical else flip b.physical) := by
  rw [Lrow,block_mul _ _ (even_transpose (receiver_even _ _ hi)),block_transpose]
  fin_cases g
  · simpa using congrArg₂ (fun A B : M4 => A.transpose*B)
      (block_receiver b.physical i hi).1 (omega_block b.physical).1
  · simpa using congrArg₂ (fun A B : M4 => A.transpose*B)
      (block_receiver b.physical i hi).2 (omega_block b.physical).2

theorem weightedZ_block_raw (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (g : Fin 2) :
    block (weightedZ b) g=rawZ (if g=0 then b.physical else flip b.physical) := by
  have hb := Z_blocks b u.physical hd hc
  fin_cases g
  · exact hb.1.trans (raw_z_binding b.physical u.physical hc).symm
  · exact hb.2.trans (raw_z_binding (flip b.physical) u.physical.flip hc).symm

theorem full_eq_of_blocks (A B : M8)
    (h : ∀ g k : Fin 2, blockAt A g k=blockAt B g k) : A=B := by
  ext i j
  have e:=congrArg (fun M : M4 => M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (h (Fin.ofNat 2 (i.val/4)) (Fin.ofNat 2 (j.val/4)))
  fin_cases i <;> fin_cases j <;> exact e

theorem weighted_full (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    weightedZ b*inv (D b.physical 1)*fullMix b (etaMatrix b) h=
      Lrow b 0*fullMix b (boundaryMatrix b 0) h+
      Lrow b 1*fullMix b (boundaryMatrix b 2) h := by
  have hc : cgDen b.physical≠0 := by
    rw [show cgDen b.physical= -DonorDivisionBoundary.xN b.physical by
      rw [xN_cgDen,neg_neg]]
    exact neg_ne_zero.mpr (DonorDivisionBoundary.xN_ne b u)
  have hi := even_inv (donor_even b.physical 1 (by decide)) hd
  have hz := Z_even b u.physical hd
  have hb0 := block_left_inv (D b.physical 1)
    (donor_even b.physical 1 (by decide)) hd 0
  have hb1 := block_left_inv (D b.physical 1)
    (donor_even b.physical 1 (by decide)) hd 1
  rw [(block_donor b.physical 1 (by decide)).1] at hb0
  rw [(block_donor b.physical 1 (by decide)).2] at hb1
  have h0 := raw_weighted_division b.physical u.physical hr hc _
    hb0 (boundaryMatrix b 0) (boundaryMatrix b 2) (etaMatrix b) h
    (weighted_actual b u hr he h)
  have h1 := raw_weighted_division (flip b.physical) u.physical.flip
    (by simpa [PhysicalSource.flip] using hr) hc _ hb1
    (boundaryMatrix b 0) (boundaryMatrix b 2) (etaMatrix b) h
    (weighted_actual_flip b u hr he h)
  apply full_eq_of_blocks
  intro g k
  change blockAt ((weightedZ b*inv (D b.physical 1))*_) g k=
    blockAt (Lrow b 0*_) g k+blockAt (Lrow b 1*_) g k
  rw [blockAt_even_mul _ _ (even_mul hz hi),block_mul _ _ hz,
    blockAt_even_mul _ _ (Lrow_even b 0 (by decide)),
    blockAt_even_mul _ _ (Lrow_even b 1 (by decide)),
    fullMix_block,fullMix_block,fullMix_block,
    weightedZ_block_raw b u hd hc,Lrow_block b 0 (by decide),
    Lrow_block b 1 (by decide)]
  fin_cases g <;> fin_cases k
  · simp
  · simpa [gram] using h0
  · simpa [gram] using h1
  · simp

/-- The actual archived correction is a donor quotient, not a
free parameter and not a fitted specialization. -/
theorem actual_division (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    Q b*fullMix b (etaMatrix b) h=
      X b*fullMix b (boundaryMatrix b 0) h+
      fullMix b (boundaryMatrix b 2) h := by
  have hh := weighted_full b u hd hr he h
  have hL : Lrow b 0=Lrow b 1*X b := by
    simpa only [Lrow,PhysicalReference.refR,cache_eq,zero_smul,add_zero,shift]
      using PhysicalReference.reference_linear b u.physical hd 0
  have hZ : weightedZ b*inv (D b.physical 1)=Lrow b 1*Q b := by
    unfold weightedZ
    rw [cache_eq]
    change (Lrow b 1*Q b*D b.physical 1)*inv (D b.physical 1)=_
    rw [mul_assoc,inv_right _ hd,mul_one]
  rw [hZ,hL,mul_assoc,mul_assoc,← Matrix.mul_add] at hh
  have e:=congrArg (fun M : M8 => inv (Lrow b 1)*M) hh
  simpa only [← mul_assoc,inv_left _ hl,one_mul] using e

theorem normalized_division (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    Q b*(fullMix b (etaMatrix b) h*inv (D b.physical 1))=
      X b*(fullMix b (boundaryMatrix b 0) h*inv (D b.physical 1))+
      fullMix b (boundaryMatrix b 2) h*inv (D b.physical 1) := by
  have e:=congrArg (fun M : M8 => M*inv (D b.physical 1))
    (actual_division b u hd hl hr he h)
  simpa only [Matrix.add_mul,mul_assoc] using e

end Brent.Paper2.Nonlinear.Receiving.ActualDonorDivision
