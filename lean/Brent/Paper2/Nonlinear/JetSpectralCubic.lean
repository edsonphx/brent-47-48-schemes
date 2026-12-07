import Brent.Paper2.Nonlinear.JetSpectralSwap

/-! The degree-four determinant terms in the moving chart cancel
for the actual donor and receiver pencils, over dual numbers.
The donor top pencil includes the moving epsL multiplier. -/
namespace Brent.Paper2.Nonlinear.Receiving.JetSpectral
open PhysicalSource FirstJetPath CrossBoundary GraphClosure
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR)
open scoped BigOperators
noncomputable section

section RingBalance
variable {T : Type*} [CommRing T]

def ringBalanced (A : M T) : Prop := (block A 0).det=(block A 1).det

theorem ringBalanced_mul (A B : M T) (he : Even8 A)
    (ha : ringBalanced A) (hb : ringBalanced B) : ringBalanced (A*B) := by
  unfold ringBalanced at *
  rw [show block (A*B) 0=block A 0*block B 0 from blockAt8_left A B he 0 0,
    show block (A*B) 1=block A 1*block B 1 from blockAt8_left A B he 1 1,
    Matrix.det_mul,Matrix.det_mul,ha,hb]

theorem ringBalanced_intertwiner (A N : M T) (he : Even8 A)
    (h : Commute A N) (z : T)
    (hz : z*(offBlock N 0).det=1) : ringBalanced A := by
  have e := congrArg (fun B : M T => blockAt8 B 0 1) h.eq
  rw [blockAt8_left A N he 0 1,blockAt8_right N A he 0 1] at e
  have hd := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  change (block A 0).det*(offBlock N 0).det=
    (offBlock N 0).det*(block A 1).det at hd
  unfold ringBalanced
  calc
    _ = (z*(offBlock N 0).det)*(block A 0).det := by rw [hz,one_mul]
    _ = z*((block A 0).det*(offBlock N 0).det) := by ring
    _ = z*((offBlock N 0).det*(block A 1).det) := by rw [hd]
    _ = _ := by rw [← mul_assoc,hz,one_mul]

theorem ringBalanced_map {U : Type*} [CommRing U] (f : T →+* U)
    (A : M T) (h : ringBalanced A) : ringBalanced (A.map f) := by
  have e := congrArg f h
  simpa only [ringBalanced,RingHom.map_det,map_block] using e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The actual 81-term determinant expansion, now without Field. -/
theorem ringDet_expand (A B C : Matrix (Fin 4) (Fin 4) T) (c d : T) :
    SmallDet.det4 (A+c • B+d • C)=SmallDet.det4 A+
      CubicReduction.eval (ringDetCoeff A B C) c d+SmallDet.det4 (c • B+d • C) := by
  simp [ringDetCoeff,ringRowDet,CubicReduction.eval,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem eval_ringDiff (a b : CubicReduction.Coeff T) (c d : T) :
    CubicReduction.eval (ringDiff a b) c d=
      CubicReduction.eval a c d-CubicReduction.eval b c d := by
  unfold ringDiff CubicReduction.eval
  ring

end RingBalance

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem dj_constant_map (A : M8 (K:=K)) :
    dj A 0=A.map RulingPolynomialJets.constHom := by
  ext i j
  change (⟨A i j,0⟩ : DualNumber K)=
    RulingPolynomialJets.jetHom (0 : K) 0 (Polynomial.C (A i j))
  rw [RulingPolynomialJets.jetHom_C]

/-- Every balanced field pencil remains balanced with arbitrary ring
coordinates, including independent first-order coordinates. -/
theorem balanced_pencil_lift {T : Type*} [CommRing T] (f : K →+* T)
    (A B : M8 (K:=K)) (h : ∀ x y : K,CubicBalance.balanced (x • A+y • B))
    (x y : T) : ringBalanced (x • A.map f+y • B.map f) := by
  let P := MvPolynomial (Fin 2) K
  let C : K →+* P := MvPolynomial.C
  let F : M P := MvPolynomial.X 0 • A.map C+MvPolynomial.X 1 • B.map C
  have hf : ringBalanced F := by
    unfold ringBalanced
    apply MvPolynomial.funext
    intro a
    let e : P →+* K := MvPolynomial.eval a
    have he : F.map e=a 0 • A+a 1 • B := by
      ext i j
      simp [F,C,e,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    change e (block F 0).det=e (block F 1).det
    rw [RingHom.map_det,RingHom.map_det,map_block,map_block,he]
    exact h (a 0) (a 1)
  let e := MvPolynomial.eval₂Hom f (![x,y] : Fin 2 → T)
  have he : F.map e=x • A.map f+y • B.map f := by
    ext i j
    simp [F,C,e,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← he]
  exact ringBalanced_map e F hf

theorem epsL_even (b : GraphBase K) (p : K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) :
    Even8 (epsL b p) := by
  have hdir := CubicBalance.even_sub CubicBalance.even_one
    (CubicBalance.even_smul p (CubicBalance.even_X b hd))
  have hmul := CubicBalance.even_mul
    (CubicBalance.even_inv (CubicBalance.even_Q b hd) hQ) hdir
  apply dj_even _ _ CubicBalance.even_one
  intro i j hij
  simp [Matrix.neg_apply,hmul i j hij]

theorem epsL_balanced (b : GraphBase K) (u : UnitOpen b.physical) (p : K)
    (hδ : DonorAlgebra.delta b.physical≠0) (hQ : (Q b).det≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0) :
    ringBalanced (epsL b p) := by
  let N := CubicBalance.intertwiner b
  let V := -(inv (Q b)*dir b p)
  have hdir : Commute N (dir b p) :=
    (DonorCompatibility.commute_one N).sub_right
      (DonorCompatibility.commute_smul _ _ p (CubicBalance.X_commutes b u hδ))
  have hv : Commute N V :=
    ((DonorCompatibility.commute_inverse _ _ hQ (CubicBalance.Q_commutes b u hδ)).mul_right hdir).neg_right
  have he : Commute (epsL b p) (dj N 0) := by
    change dj 1 V*dj N 0=dj N 0*dj 1 V
    simp only [dj_mul,one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero]
    rw [hv.eq]
  have hn : (offBlock (dj N 0) 0).det=
      constantJet ((CubicBalance.blockAt N 0 1).det) := by
    rw [dj_constant_map]
    change ((CubicBalance.blockAt N 0 1).map RulingPolynomialJets.constHom).det=_
    rw [← RingHom.map_det]
    exact RulingPolynomialJets.jetHom_C _ _ _
  apply ringBalanced_intertwiner (epsL b p) (dj N 0)
    (epsL_even b p (CubicBalance.donorRefUnit b u hδ) hQ) he
    (constantJet ((CubicBalance.blockAt N 0 1).det)⁻¹)
  rw [hn]
  change RulingPolynomialJets.constHom _ * RulingPolynomialJets.constHom _=1
  rw [← map_mul,inv_mul_cancel₀ hN,map_one]

theorem moving_constant_balance (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m : K) : ringBalanced
      (movingR b m (rootDot p m l)-movingR b l (rootDot p l m)) := by
  have h : movingR b m (rootDot p m l)-movingR b l (rootDot p l m)=
      (rootJet p m l-rootJet p l m) • dj (R b.physical 1) 0 := by
    rw [CrossDerivative.movingR_affine,CrossDerivative.movingR_affine,sub_smul]
    abel
  rw [h]
  have e := balanced_pencil_lift RulingPolynomialJets.constHom (R b.physical 0) (R b.physical 1)
    (CubicBalance.balanced_receiver_pencil b.physical u) 0 (rootJet p m l-rootJet p l m)
  simpa [← dj_constant_map] using e

theorem moving_top_balance (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hQ : (Q b).det≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0)
    (hm : ((refR b m).transpose*Om b.physical).det≠0)
    (c d : DualNumber K) :
    ringBalanced (c • (-movingU b l (rootDot p l m))+
      d • movingU b m (rootDot p m l)) := by
  have hd := CubicBalance.donorRefUnit b u hδ
  rw [movingU_physical b u hd hQ p l m hne hs hp hl,
    movingU_physical b u hd hQ p m l hne.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hm,
    mul_assoc,mul_assoc,CrossDerivative.shifted_donor_jet b hd,
    CrossDerivative.shifted_donor_jet b hd]
  have he : c • (-(epsL b p*(dj (D b.physical 0) 0+
        rootJet p m l • dj (D b.physical 1) 0)))+
      d • (epsL b p*(dj (D b.physical 0) 0+
        rootJet p l m • dj (D b.physical 1) 0))=
      epsL b p*((d-c) • dj (D b.physical 0) 0+
        (d*rootJet p l m-c*rootJet p m l) • dj (D b.physical 1) 0) := by
    simp only [Matrix.mul_add,Matrix.mul_smul,smul_neg,smul_add,smul_smul,
      sub_smul]
    module
  rw [he]
  apply ringBalanced_mul _ _ (epsL_even b p hd hQ) (epsL_balanced b u p hδ hQ hN)
  rw [dj_constant_map,dj_constant_map]
  exact balanced_pencil_lift RulingPolynomialJets.constHom _ _
    (CubicBalance.balanced_donor_pencil b.physical u) _ _

/-- The determinant difference is the actual moving cubic; the
constant and degree-four terms vanish with their first derivatives. -/
theorem moving_cubic_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hQ : (Q b).det≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0)
    (hm : ((refR b m).transpose*Om b.physical).det≠0)
    (c d : DualNumber K) :
    cubic (movingData b p l m) c d=CubicReduction.eval (movingCubic b p l m) c d := by
  let A := movingR b m (rootDot p m l)-movingR b l (rootDot p l m)
  let B := -movingU b l (rootDot p l m)
  let C := movingU b m (rootDot p m l)
  have he : H (movingData b p l m).right d-H (movingData b p l m).left c=
      A+c • B+d • C := by
    change movingR b m (rootDot p m l)+d • movingU b m (rootDot p m l)-
      (movingR b l (rootDot p l m)+c • movingU b l (rootDot p l m))=_
    dsimp [A,B,C]
    rw [smul_neg]
    abel
  have h0 := moving_constant_balance b u p l m
  have h4 := moving_top_balance b u hδ hQ hN p l m hne hs hp hl hm c d
  change ringBalanced A at h0
  change ringBalanced (c • B+d • C) at h4
  have hb (g : Fin 2) : block (A+c • B+d • C) g=
      block A g+c • block B g+d • block C g := rfl
  have htop (g : Fin 2) : block (c • B+d • C) g=
      c • block B g+d • block C g := rfl
  unfold ringBalanced at h0 h4
  rw [htop,htop] at h4
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq] at h0 h4
  unfold cubic
  rw [he,hb,hb,ringDet_expand,ringDet_expand]
  change _=CubicReduction.eval (ringDiff
    (ringDetCoeff (block A 0) (block B 0) (block C 0))
    (ringDetCoeff (block A 1) (block B 1) (block C 1))) c d
  rw [eval_ringDiff,h0,h4]
  ring

end
end Brent.Paper2.Nonlinear.Receiving.JetSpectral
