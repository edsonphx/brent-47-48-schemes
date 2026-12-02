import Brent.Paper2.Nonlinear.Agent143DerivativeDescentDegree
import Brent.Paper2.Nonlinear.Agent59JetSpectralInverse
import Brent.Paper2.Nonlinear.ActualPureCubic
import Brent.Paper2.Nonlinear.Agent40CrossDerivativeEvenPencils

/-! Agent 107. Lift the original characteristic-zero pure polarization
through a cleared polynomial identity and evaluate at the actual moving
roots. No inference from finitely many anchor values is made. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent59JetSpectral
open PhysicalReference (refR refU weightedZ)
open CrossPolynomialOperator (block map_block)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

section Ring
variable {T U : Type*} [CommRing T] [CommRing U]

def hom3 (A B : Matrix (Fin 4) (Fin 4) T) : T :=
  (ringDetCoeff A B 0).ccc

theorem hom3_map (f : T →+* U) (A B : Matrix (Fin 4) (Fin 4) T) :
    f (hom3 A B)=hom3 (A.map f) (B.map f) := by
  have h := congrArg CubicReduction.Coeff.ccc (ringDetCoeff_map f A B 0)
  simpa only [hom3,CubicReduction.mapCoeff,Matrix.map_zero] using h

theorem hom3_ccc (A B C : Matrix (Fin 4) (Fin 4) T) :
    (ringDetCoeff A B C).ccc=hom3 A B := by
  simp [hom3,ringDetCoeff,ringRowDet,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]

theorem hom3_ddd (A B C : Matrix (Fin 4) (Fin 4) T) :
    (ringDetCoeff A B C).ddd=hom3 A C := by
  simp [hom3,ringDetCoeff,ringRowDet,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]

theorem hom3_scale_left (a : T) (A B : Matrix (Fin 4) (Fin 4) T) :
    hom3 (a • A) B=a*hom3 A B := by
  simp [hom3,ringDetCoeff,ringRowDet,SmallDet.det4,SmallDet.det3,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem hom3_scale_right (a : T) (A B : Matrix (Fin 4) (Fin 4) T) :
    hom3 A (a • B)=a^3*hom3 A B := by
  simp [hom3,ringDetCoeff,ringRowDet,SmallDet.det4,SmallDet.det3,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

def pureGap (A B : Agent59JetSpectral.M T) : T :=
  hom3 (block A 0) (block B 0)-hom3 (block A 1) (block B 1)

theorem pureGap_map (f : T →+* U) (A B : Agent59JetSpectral.M T) :
    f (pureGap A B)=pureGap (A.map f) (B.map f) := by
  simp only [pureGap,map_sub,hom3_map,map_block]

theorem pureGap_scale_left (a : T) (A B : Agent59JetSpectral.M T) :
    pureGap (a • A) B=a*pureGap A B := by
  change hom3 (a • block A 0) (block B 0)-
    hom3 (a • block A 1) (block B 1)=_
  rw [hom3_scale_left,hom3_scale_left]
  unfold pureGap
  ring

theorem pureGap_scale_right (a : T) (A B : Agent59JetSpectral.M T) :
    pureGap A (a • B)=a^3*pureGap A B := by
  change hom3 (block A 0) (a • block B 0)-
    hom3 (block A 1) (a • block B 1)=_
  rw [hom3_scale_right,hom3_scale_right]
  unfold pureGap
  ring
end Ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def purePoly (b : GraphBase K) : P K :=
  polyD b * pureGap ((R b.physical 1).map MvPolynomial.C)
    ((polyL b).adjugate*polyZ b)

/-- Exact polynomial identity, proved at every point of the infinite
characteristic-zero field. Singular reference points are killed by polyD. -/
theorem purePoly_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) : purePoly b=0 := by
  apply MvPolynomial.funext
  intro a
  let e : P K →+* K := MvPolynomial.eval a
  let L := ActualAffineInverse.Lfull b (a 0)
  let R0 := refR b (a 0)
  have hD : e (polyD b)=L.det*R0.det := by
    unfold polyD
    rw [map_mul,RingHom.map_det,RingHom.map_det,polyL_eval,polyR_eval]
  have hA : ((R b.physical 1).map MvPolynomial.C).map e=R b.physical 1 := by
    ext i j
    simp [e,Matrix.map_apply]
  have hB : ((polyL b).adjugate*polyZ b).map e=L.adjugate*weightedZ b := by
    rw [Matrix.map_mul,e.map_adjugate,polyL_eval,polyZ_eval]
  change e (purePoly b)=e 0
  rw [purePoly,map_mul,map_zero,hD,pureGap_map,hA,hB]
  by_cases hL : L.det=0
  · simp [hL]
  by_cases hR : R0.det=0
  · simp [hR]
  rw [adj_of_right_inverse L (inv L) (inv_right _ hL),Matrix.smul_mul,
    pureGap_scale_right]
  have hU : inv L*weightedZ b=refU b (a 0) := by
    simp [L,ActualAffineInverse.Lfull,refU,cache_eq]
  rw [hU]
  have hp : pureGap (R b.physical 1) (refU b (a 0))=0 :=
    sub_eq_zero.mpr (ActualPureCubic.pure_polarization b u hd hc hr (a 0) hR hL)
  rw [hp,mul_zero,mul_zero]

/-- The same polynomial identity in an arbitrary target ring. The
cancellation uses explicit inverse matrices, not a domain assumption
on the target (in particular the dual-number target is permitted). -/
theorem purePoly_at (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) {T : Type*} [CommRing T] (f : P K →+* T)
    (Li Ri : Agent59JetSpectral.M T) (hl : (polyL b).map f*Li=1)
    (hR : (polyR b).map f*Ri=1) :
    pureGap (((R b.physical 1).map MvPolynomial.C).map f)
      (Li*(polyZ b).map f)=0 := by
  let L := (polyL b).map f
  let R0 := (polyR b).map f
  let A := ((R b.physical 1).map MvPolynomial.C).map f
  let W := (polyZ b).map f
  have hl' : L.det*Li.det=1 := det_mul_inv_of_right _ _ hl
  have hr' : R0.det*Ri.det=1 := det_mul_inv_of_right _ _ hR
  have h := congrArg f (purePoly_zero b u hd hc hr)
  have hD : f (polyD b)=L.det*R0.det := by
    unfold polyD
    rw [map_mul,RingHom.map_det,RingHom.map_det]
  rw [purePoly,map_mul,map_zero,hD,pureGap_map,Matrix.map_mul,f.map_adjugate] at h
  change (L.det*R0.det)*pureGap A (L.adjugate*W)=0 at h
  rw [adj_of_right_inverse L Li hl,Matrix.smul_mul,pureGap_scale_right] at h
  have hh := congrArg (fun z : T => (Li.det^4*Ri.det)*z) h
  rw [mul_zero] at hh
  calc
    pureGap A (Li*W) = (L.det*Li.det)^4*(R0.det*Ri.det)*pureGap A (Li*W) := by
      rw [hl',hr',one_pow,one_mul,one_mul]
    _ = (Li.det^4*Ri.det)*((L.det*R0.det)*(L.det^3*pureGap A (Li*W))) := by ring
    _ = 0 := hh

theorem moving_pure_gap (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (x dx : K) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    pureGap (dj (R b.physical 1) 0) (movingU b x dx)=0 := by
  let Li := Worker17.inverseJet ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b x dx
  have hl : (polyL b).map (rootEval x dx)*Li=1 := by
    rw [polyL_jet]
    simpa [movingLref,Li,dj,Matrix.one_apply] using
      Worker17.inverseJet_right _ _ hL
  have hri : (polyR b).map (rootEval x dx)*Ri=1 := by
    rw [polyR_jet]
    simpa [Ri,dj,Matrix.one_apply] using movingJ0_inverse b x dx hR
  have h := purePoly_at b u hd hc hr (rootEval x dx) Li Ri hl hri
  have hA : ((R b.physical 1).map MvPolynomial.C).map (rootEval x dx)=
      dj (R b.physical 1) 0 := by
    ext i j
    simp [Matrix.map_apply,rootEval_C,dj,constantJet]
  rw [hA,polyZ_jet] at h
  exact h

/-- Both pure cubic coefficients of the actual moving chart vanish as
dual numbers, including their derivatives. -/
theorem moving_cubic_pure_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (p l m : K)
    (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (hLl : ((refR b l).transpose*Om b.physical).det≠0)
    (hLm : ((refR b m).transpose*Om b.physical).det≠0) :
    (movingCubic b p l m).ccc=0 ∧ (movingCubic b p l m).ddd=0 := by
  let A := movingR b m (rootDot p m l)-movingR b l (rootDot p l m)
  let B := -movingU b l (rootDot p l m)
  let C := movingU b m (rootDot p m l)
  have hA : A=(rootJet p m l-rootJet p l m) • dj (R b.physical 1) 0 := by
    unfold A
    rw [Agent40CrossDerivative.movingR_affine,Agent40CrossDerivative.movingR_affine,
      sub_smul]
    abel
  have hB : B=(-1 : DualNumber K) • movingU b l (rootDot p l m) := by
    simp [B]
  constructor
  · change (ringDetCoeff (block A 0) (block B 0) (block C 0)).ccc-
      (ringDetCoeff (block A 1) (block B 1) (block C 1)).ccc=0
    rw [hom3_ccc,hom3_ccc]
    change pureGap A B=0
    rw [hA,hB,pureGap_scale_left,pureGap_scale_right,
      moving_pure_gap b u hd hc hr l (rootDot p l m) hl hLl]
    simp
  · change (ringDetCoeff (block A 0) (block B 0) (block C 0)).ddd-
      (ringDetCoeff (block A 1) (block B 1) (block C 1)).ddd=0
    rw [hom3_ddd,hom3_ddd]
    change pureGap A C=0
    rw [hA,pureGap_scale_left]
    change _ * pureGap (dj (R b.physical 1) 0) (movingU b m (rootDot p m l))=0
    rw [moving_pure_gap b u hd hc hr m (rootDot p m l) hm hLm,mul_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
