import Brent.Paper2.Nonlinear.OddPivotClosure
import Brent.Paper2.Nonlinear.JetSpectralCubic
import Brent.Paper2.Nonlinear.OddDivisibilityJet

/-! Lift the pure quadratic source cancellation to both components
of the actual graph first jet. No field cancellation is performed
over the dual-number ring: the determinant factor is cancelled by
its explicit block inverse. -/
namespace Brent.Paper2.Nonlinear.OddPivot
open PhysicalSource SourceAlternating
open Receiving Receiving.ActualCubic Receiving.ActualAffineInverse
open Receiving.SourceAffineBinding Receiving.CubicBalance
open PhysicalReference (refR weightedZ)
open Receiving.FirstJetPath Receiving.OddJetClearing
open Receiving.OddJetCoefficients
open Receiving.OddJetAxisBinding
open scoped BigOperators
noncomputable section

section Ring
variable {S T : Type*} [CommRing S] [CommRing T]

def quadR (A B : Matrix (Fin 4) (Fin 4) S) : S :=
  (detCoeff A B 0).cc

theorem quadR_cc (A B C : Matrix (Fin 4) (Fin 4) S) :
    (detCoeff A B C).cc=quadR A B := by
  simp [quadR,detCoeff,OddJetCoefficients.rowDet,SmallDet.det4,
    SmallDet.det3,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]

theorem quadR_dd (A B C : Matrix (Fin 4) (Fin 4) S) :
    (detCoeff A B C).dd=quadR A C := by
  simp [quadR,detCoeff,OddJetCoefficients.rowDet,SmallDet.det4,
    SmallDet.det3,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ]

theorem quadR_map (f : S →+* T) (A B : Matrix (Fin 4) (Fin 4) S) :
    f (quadR A B)=quadR (A.map f) (B.map f) := by
  simp [quadR,detCoeff,OddJetCoefficients.rowDet,SmallDet.det4,
    SmallDet.det3,Matrix.submatrix_apply,Matrix.map_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ,apply_ite]

theorem quadR_line (A B Z : Matrix (Fin 4) (Fin 4) S) (x : S) :
    quadR (A+x • B) Z =
      quadR A Z+x*(quadR (A+B) Z-quadR A Z-quadR B Z)+x^2*quadR B Z := by
  simp [quadR,detCoeff,OddJetCoefficients.rowDet,SmallDet.det4,
    SmallDet.det3,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem quadR_scale (a b : S) (A B : Matrix (Fin 4) (Fin 4) S) :
    quadR (a • A) (b • B)=a^2*b^2*quadR A B := by
  simp [quadR,detCoeff,OddJetCoefficients.rowDet,SmallDet.det4,
    SmallDet.det3,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem quadR_smul (a : S) (A B : Matrix (Fin 4) (Fin 4) S) :
    quadR (a • A) B=a^2*quadR A B := by
  simpa using quadR_scale a (1 : S) A B

theorem quadR_neg (A B : Matrix (Fin 4) (Fin 4) S) :
    quadR A (-B)=quadR A B := by
  simpa using quadR_scale (1 : S) (-1 : S) A B

theorem quadR_extract (A B : Matrix (Fin 4) (Fin 4) S) :
    2*quadR A B=(A+(1 : S) • B).det+(A+(-1 : S) • B).det-
      2*A.det-2*B.det := by
  have h (t : S) : (A+t • B).det=
      A.det+(detCoeff A B 0).c*t+(detCoeff A B 0).cc*t^2+
      (detCoeff A B 0).ccc*t^3+t^4*B.det := by
    have he := JetSpectral.ringDet_expand A B 0 t 0
    change SmallDet.det4 (A+t • B+0 • (0 : Matrix (Fin 4) (Fin 4) S))=
      SmallDet.det4 A+CubicReduction.eval (detCoeff A B 0) t 0+
        SmallDet.det4 (t • B+0 • (0 : Matrix (Fin 4) (Fin 4) S)) at he
    simpa [CubicReduction.eval,SmallDet.det4_eq,Matrix.det_smul,add_assoc] using he
  rw [h 1,h (-1)]
  unfold quadR
  ring

theorem quadR_left_mul (L A B : Matrix (Fin 4) (Fin 4) S)
    (c : S) (hc : c*2=1) :
    quadR (L*A) (L*B)=L.det*quadR A B := by
  have h : 2*quadR (L*A) (L*B)=2*(L.det*quadR A B) := by
    rw [quadR_extract]
    simp only [← Matrix.mul_smul,← Matrix.mul_add,Matrix.det_mul]
    rw [show (2 : S)*(L.det*quadR A B)=L.det*(2*quadR A B) by ring,
      quadR_extract]
    ring
  calc
    _ = c*(2*quadR (L*A) (L*B)) := by rw [← mul_assoc,hc,one_mul]
    _ = c*(2*(L.det*quadR A B)) := by rw [h]
    _ = _ := by rw [← mul_assoc,hc,one_mul]

end Ring

section Field
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem quadR_field (A B : M4 (K:=K)) : quadR A B=quad A B := rfl

/-- Three field identities determine the actual quadratic polynomial.
Mapping those identities preserves the full first jet, not just
its residue. -/
theorem quad_affine_lift {S : Type*} [CommRing S] (f : K →+* S)
    (A B Z A' B' Z' : M4 (K:=K))
    (h : ∀ x : K, quad (A+x • B) Z=quad (A'+x • B') Z')
    (x : S) :
    quadR (A.map f+x • B.map f) (Z.map f)=
      quadR (A'.map f+x • B'.map f) (Z'.map f) := by
  have h0 : quad A Z=quad A' Z' := by simpa using h 0
  have h1 : quad (A+B) Z=quad (A'+B') Z' := by simpa using h 1
  have hn := h (-1)
  rw [quad_line,quad_line] at hn
  have hB : quad B Z=quad B' Z' := by
    linear_combination (hn+h1-2*h0)/2
  have e0 := congrArg f h0
  have e1 := congrArg f h1
  have eB := congrArg f hB
  simp only [← quadR_field,quadR_map,Matrix.map_add] at e0 e1 eB
  rw [quadR_line,quadR_line,e0,e1,eB]

abbrev cb {S : Type*} [CommRing S] (M : Matrix (Fin 8) (Fin 8) S) (g : Fin 2) :=
  CrossPolynomialOperator.block M g

theorem omega_balance (b : Base K) : balanced (Om b) := by
  unfold balanced
  rw [(omega_block b).1,(omega_block b).2,← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [omega,PhysicalSource.flip,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem Lrow_balance (b : GraphBase K) (u : UnitOpen b.physical) (x y : K) :
    balanced (x • ActualDonorDivision.Lrow b 0+y • ActualDonorDivision.Lrow b 1) := by
  let P := x • R b.physical 0+y • R b.physical 1
  have hp : even P := even_add (even_smul x (receiver_even _ _ (by decide)))
    (even_smul y (receiver_even _ _ (by decide)))
  have h : x • ActualDonorDivision.Lrow b 0+y • ActualDonorDivision.Lrow b 1 =
      P.transpose*Om b.physical := by
    simp [P,ActualDonorDivision.Lrow,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.add_mul,Matrix.smul_mul]
  rw [h]
  unfold balanced
  rw [block_mul _ _ (even_transpose hp),block_mul _ _ (even_transpose hp),
    block_transpose,block_transpose,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,Matrix.det_transpose,
    show (block P 0).det=(block P 1).det from balanced_receiver_pencil b.physical u x y,
    show (block (Om b.physical) 0).det=(block (Om b.physical) 1).det from omega_balance b.physical]

theorem Lfull_line (b : GraphBase K) (x : K) :
    Lfull b x=ActualDonorDivision.Lrow b 0+x • ActualDonorDivision.Lrow b 1 := by
  simp [Lfull,refR,cache_eq,ActualDonorDivision.Lrow,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul]

theorem Ljet_line (b : GraphBase K) (x v : K) :
    Ljet b x v=(ActualDonorDivision.Lrow b 0).map RulingPolynomialJets.constHom+
      (⟨x,v⟩ : DualNumber K) • (ActualDonorDivision.Lrow b 1).map RulingPolynomialJets.constHom := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet,Lfull_line]
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [dj,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,TrivSqZeroExt.fst_mul,DualNumber.snd_mul]

theorem Ljet_even (b : GraphBase K) (x v : K) :
    CrossProjectorBinding.Even8 (Ljet b x v) := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet]
  exact JetSpectral.dj_even _ _ (L_even b x)
    (even_smul v (ActualDonorDivision.Lrow_even b 1 (by decide)))

theorem Ljet_balance (b : GraphBase K) (u : UnitOpen b.physical) (x v : K) :
    (cb (Ljet b x v) 0).det=(cb (Ljet b x v) 1).det := by
  rw [Ljet_line]
  simpa only [one_smul] using JetSpectral.balanced_pencil_lift
    RulingPolynomialJets.constHom (ActualDonorDivision.Lrow b 0) (ActualDonorDivision.Lrow b 1)
    (Lrow_balance b u) 1 (⟨x,v⟩ : DualNumber K)

theorem weighted_quad_jet (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x v : K) :
    quadR (cb (Ljet b x v*dj (R b.physical 1) 0) 0) (cb (dj (weightedZ b) 0) 0)=
      quadR (cb (Ljet b x v*dj (R b.physical 1) 0) 1) (cb (dj (weightedZ b) 0) 1) := by
  let A := ActualDonorDivision.Lrow b 0*R b.physical 1
  let B := ActualDonorDivision.Lrow b 1*R b.physical 1
  have h (t : K) : quad (block A 0+t • block B 0) (block (weightedZ b) 0)=
      quad (block A 1+t • block B 1) (block (weightedZ b) 1) := by
    have e := weighted_quad_common b u hd hc hr t
    rw [Lfull_line,Matrix.add_mul,Matrix.smul_mul,block_add,block_add,
      block_smul,block_smul] at e
    exact e
  have e := quad_affine_lift RulingPolynomialJets.constHom _ _ _ _ _ _ h (⟨x,v⟩ : DualNumber K)
  rw [Ljet_line,JetSpectral.dj_constant_map,JetSpectral.dj_constant_map,
    Matrix.add_mul,Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul]
  change quadR ((block A 0).map RulingPolynomialJets.constHom+_ • (block B 0).map RulingPolynomialJets.constHom)
      ((block (weightedZ b) 0).map RulingPolynomialJets.constHom)=
    quadR ((block A 1).map RulingPolynomialJets.constHom+_ • (block B 1).map RulingPolynomialJets.constHom)
      ((block (weightedZ b) 1).map RulingPolynomialJets.constHom)
  exact e

theorem physical_quad_jet (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x v : K) (hL : (Lfull b x).det≠0) :
    let U := Linv b x v*dj (weightedZ b) 0
    quadR (cb (dj (R b.physical 1) 0) 0) (cb U 0)=
      quadR (cb (dj (R b.physical 1) 0) 1) (cb U 1) := by
  let L := Ljet b x v
  let U := Linv b x v*dj (weightedZ b) 0
  let Rj := dj (R b.physical 1) 0
  let Zj := dj (weightedZ b) 0
  change quadR (cb Rj 0) (cb U 0)=quadR (cb Rj 1) (cb U 1)
  have he (M : JM (K:=K)) (g : Fin 2) :
      cb (L*M) g=cb L g*cb M g :=
    CrossProjectorBinding.blockAt8_left L M (Ljet_even b x v) g g
  have hU : L*U=Zj := by
    dsimp [L,U,Zj]
    rw [← mul_assoc,L_cancel b x v hL,one_mul]
  have h := weighted_quad_jet b u hd hc hr x v
  change quadR (cb (L*Rj) 0) (cb Zj 0)=quadR (cb (L*Rj) 1) (cb Zj 1) at h
  rw [← hU,he,he,he,he] at h
  let c : DualNumber K := RulingPolynomialJets.constHom ((2 : K)⁻¹)
  have h2 : c*2=1 := by
    change RulingPolynomialJets.constHom ((2 : K)⁻¹)*RulingPolynomialJets.constHom 2=1
    rw [← map_mul,inv_mul_cancel₀ (by norm_num : (2 : K)≠0),map_one]
  rw [quadR_left_mul _ _ _ c h2,quadR_left_mul _ _ _ c h2,
    Ljet_balance b u x v] at h
  have hi : cb L 1*cb (Linv b x v) 1=1 := by
    rw [← he,L_cancel b x v hL]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd1 := congrArg Matrix.det hi
  rw [Matrix.det_mul,Matrix.det_one] at hd1
  have h' := congrArg (fun z : DualNumber K => (cb (Linv b x v) 1).det*z) h
  have hu : (cb (Linv b x v) 1).det*(cb L 1).det=1 := by rwa [mul_comm]
  simpa only [← mul_assoc,hu,one_mul] using h'

theorem refJet_line (b : GraphBase K) (p l m : K) :
    refJet b p l m=dj (R b.physical 0) 0+
      (⟨l,MovingRulingRootJets.velocity p l m⟩ : DualNumber K) • dj (R b.physical 1) 0 := by
  rw [refJet,MovingPfaffianAdjugate.r_jet,refR,cache_eq]
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [dj,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul]

/-- Both the value AND the derivative of the pure quadratic
determinant coefficients vanish. This is stronger than the
marked field pivotCorrection identity. -/
theorem cubicJet_quadratics (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (p l m : K)
    (hl : (Lfull b l).det≠0) (hm : (Lfull b m).det≠0) :
    (cubicJet b p l m).cc=0 ∧ (cubicJet b p l m).dd=0 := by
  let t : DualNumber K := ⟨m-l,MovingRulingRootJets.velocity p m l-MovingRulingRootJets.velocity p l m⟩
  have hA : refJet b p m l-refJet b p l m=t • dj (R b.physical 1) 0 := by
    rw [refJet_line,refJet_line]
    change _=(_-_) • dj (R b.physical 1) 0
    rw [sub_smul]
    abel
  have h (g : Fin 2) :
      chartBlock (refJet b p m l-refJet b p l m) g=
      t • cb (dj (R b.physical 1) 0) g := by rw [hA]; rfl
  have h1 := physical_quad_jet b u hd hc hr l (MovingRulingRootJets.velocity p l m) hl
  have h2 := physical_quad_jet b u hd hc hr m (MovingRulingRootJets.velocity p m l) hm
  change quadR (cb (dj (R b.physical 1) 0) 0) (chartBlock (Ujet b p l m) 0)=
    quadR (cb (dj (R b.physical 1) 0) 1) (chartBlock (Ujet b p l m) 1) at h1
  change quadR (cb (dj (R b.physical 1) 0) 0) (chartBlock (Ujet b p m l) 0)=
    quadR (cb (dj (R b.physical 1) 0) 1) (chartBlock (Ujet b p m l) 1) at h2
  constructor
  · change (detCoeff (chartBlock (refJet b p m l-refJet b p l m) 0)
        (chartBlock (-Ujet b p l m) 0) (chartBlock (Ujet b p m l) 0)).cc-
      (detCoeff (chartBlock (refJet b p m l-refJet b p l m) 1)
        (chartBlock (-Ujet b p l m) 1) (chartBlock (Ujet b p m l) 1)).cc=0
    rw [quadR_cc,quadR_cc,h 0,h 1]
    change quadR (t • cb (dj (R b.physical 1) 0) 0) (-chartBlock (Ujet b p l m) 0)-
      quadR (t • cb (dj (R b.physical 1) 0) 1) (-chartBlock (Ujet b p l m) 1)=0
    rw [quadR_neg,quadR_neg,quadR_smul,quadR_smul,h1,sub_self]
  · change (detCoeff (chartBlock (refJet b p m l-refJet b p l m) 0)
        (chartBlock (-Ujet b p l m) 0) (chartBlock (Ujet b p m l) 0)).dd-
      (detCoeff (chartBlock (refJet b p m l-refJet b p l m) 1)
        (chartBlock (-Ujet b p l m) 1) (chartBlock (Ujet b p m l) 1)).dd=0
    rw [quadR_dd,quadR_dd,h 0,h 1,quadR_smul,quadR_smul,h2,sub_self]

theorem left_raw_derivative_zero (b : GraphBase K) (p l m : K)
    (hq : (cubicJet b p l m).cc=0)
    (hz : derivativeVector b p l m=0) (g : Fin 2) (i j : Fin 4) :
    (physicalQuadratic b p l m (physIndex g i) (physIndex g j)).snd=0 := by
  rw [left_derivative_correction b p l m hz g i j,hq,mul_zero]
  rfl

theorem right_raw_derivative_zero (b : GraphBase K) (p l m : K)
    (hq : (cubicJet b p l m).dd=0)
    (hz : derivativeVector b p l m=0) (g : Fin 2) (i j : Fin 4) :
    (physicalQuadratic b p m l (physIndex g i) (physIndex g j)).snd=0 := by
  rw [right_derivative_correction b p l m hz g i j,hq,mul_zero]
  rfl

end Field
end
end Brent.Paper2.Nonlinear.OddPivot
