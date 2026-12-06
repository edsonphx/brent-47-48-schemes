import Brent.Paper2.Nonlinear.JetSpectralInverse

/-! The moving-root inverse identities and the actual root-swap
row, using the original physical reduced numerators. No graph
constant-vector or characteristic-polynomial equality is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.JetSpectral
open PhysicalSource FirstJetPath CrossBoundary CrossDerivative
open PhysicalReference (refR refU refA refS refB refJ0 refJ1 weightedZ)
open CrossPolynomialOperator CrossProjectorBinding
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def movingB (b : GraphBase K) (x dx : K) : DualNumber K :=
  quadScalar (constantJet (1/2 : K)) (movingA b x dx)

def movingRef (b : GraphBase K) (x dx : K) : Ref (DualNumber K) :=
  ⟨movingR b x dx,movingU b x dx,movingJ0 b x dx,movingJ1 b x dx,
    movingS b x dx,movingB b x dx⟩

theorem movingB_fst (b : GraphBase K) (x dx : K) :
    jetFst (movingB b x dx)=refB b x := by
  rw [movingB,quadScalar_map,movingA_fst,jetFst_constant]
  unfold quadScalar halfTrace refB refS
  have h : (1/2 : K)*(∑ i : Fin 4,
      refA b x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))=
      (∑ i : Fin 4,refA b x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2 := by ring
  rw [h]

theorem movingRef_fst (b : GraphBase K) (x dx : K) :
    (movingRef b x dx).map jetFst=physicalRef b x := by
  simp [movingRef,Ref.map,physicalRef,movingB_fst]

theorem dj_one : dj (1 : M8 (K:=K)) 0=(1 : Jet8 K) := by
  ext i j
  by_cases h : i=j <;> simp [dj,Matrix.one_apply,h]

theorem inverseJet_left (A B : M8 (K:=K)) (hA : A.det≠0) :
    MovingRootInverseJets.inverseJet A B*dj A B=dj 1 0 := by
  rw [MovingRootInverseJets.inverseJet,dj_mul,inv_left _ hA,Matrix.neg_mul]
  rw [mul_assoc (inv A*B) (inv A) A,inv_left _ hA,mul_one,
    add_neg_cancel]

theorem moving_inverse_pair (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (c : DualNumber K)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    let a := movingRef b x dx
    H a c*J a c=q a c • (1 : Jet8 K) ∧
      J a c*H a c=q a c • (1 : Jet8 K) := by
  dsimp only
  let A := movingA b x dx
  let R0 := movingR b x dx
  let I := movingJ0 b x dx
  let U := movingU b x dx
  let S := movingS b x dx
  let B := movingB b x dx
  have hri : R0*I=1 := by
    rw [show R0*I=dj 1 0 from movingJ0_inverse b x dx hR,dj_one]
  have hir : I*R0=1 := by
    change MovingRootInverseJets.inverseJet (refR b x) (dx • R b.physical 1)*
      dj (refR b x) (dx • R b.physical 1)=1
    rw [inverseJet_left _ _ hR,dj_one]
  have ha : A*A=S • A-B • (1 : Jet8 K) :=
    moving_quadratic b u x dx hd hc hr hR hL
  have hAR : A*R0=U := by
    change (U*I)*R0=U
    rw [mul_assoc,hir,mul_one]
  have hH : AffineReferenceInverse.H A R0 c=H (movingRef b x dx) c := by
    change (1+c • A)*R0=R0+c • U
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,hAR]
  have hJ : AffineReferenceInverse.J A I S c=J (movingRef b x dx) c := by
    change I*((1+c*S) • (1 : Jet8 K)-c • A)=I+c • (I*(S • 1-A))
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      smul_sub,smul_smul,add_smul,one_smul]
    module
  have hq : AffineReferenceInverse.q S B c=q (movingRef b x dx) c := by
    change 1+c*S+c*c*B=1+S*c+B*c*c
    ring
  constructor
  · rw [← hH,← hJ,← hq]
    exact AffineReferenceInverse.left A R0 I S B c ha hri
  · rw [← hH,← hJ,← hq]
    exact AffineReferenceInverse.right A R0 I S B c ha hir

theorem dj_even (A B : M8 (K:=K)) (ha : CubicBalance.even A)
    (hb : CubicBalance.even B) : Even8 (dj A B) := by
  intro i j hij
  change (⟨A i j,B i j⟩ : DualNumber K)=0
  rw [ha i j hij,hb i j hij]
  rfl

theorem even_zero_field : CubicBalance.even (0 : M8 (K:=K)) := by
  intro i j h
  rfl

theorem inverseJet_even (A B : M8 (K:=K)) (ha : CubicBalance.even A)
    (hb : CubicBalance.even B) (hA : A.det≠0) :
    Even8 (MovingRootInverseJets.inverseJet A B) := by
  have hi := CubicBalance.even_inv ha hA
  apply dj_even _ _ hi
  intro i j hij
  have h := CubicBalance.even_mul (CubicBalance.even_mul hi hb) hi
  simp [Matrix.neg_apply,h i j hij]

theorem even_add_jet {A B : Jet8 K} (ha : Even8 A) (hb : Even8 B) :
    Even8 (A+B) := by
  intro i j h
  simp [Matrix.add_apply,ha i j h,hb i j h]

theorem even_sub_jet {A B : Jet8 K} (ha : Even8 A) (hb : Even8 B) :
    Even8 (A-B) := by
  intro i j h
  simp [Matrix.sub_apply,ha i j h,hb i j h]

theorem even_smul_jet (a : DualNumber K) {A : Jet8 K} (ha : Even8 A) :
    Even8 (a • A) := by
  intro i j h
  simp [Matrix.smul_apply,ha i j h]

theorem moving_reference_even (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (c : DualNumber K)
    (hd : (D b.physical 1).det≠0)
    (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    Even8 (H (movingRef b x dx) c) ∧
      Even8 (J (movingRef b x dx) c) := by
  have h0 := SourceAffineBinding.reference_even b x
  have h1 := CubicBalance.even_smul dx (CubicBalance.receiver_even b.physical 1 (by decide))
  have hL0 := ActualAffineInverse.L_even b x
  have hL1 := CubicBalance.even_mul
    (SourceAffineBinding.even_transpose h1) (SourceAffineBinding.omega_even b.physical)
  have hZ := SourceAffineBinding.Z_even b u hd
  have hRj : Even8 (movingR b x dx) := dj_even _ _ h0 h1
  have hU : Even8 (movingU b x dx) :=
    even8_mul (inverseJet_even _ _ hL0 hL1 hL) (dj_even _ _ hZ even_zero_field)
  have hI : Even8 (movingJ0 b x dx) := inverseJet_even _ _ h0 h1 hR
  have hA : Even8 (movingA b x dx) := even8_mul hU hI
  have hId : Even8 (1 : Jet8 K) := by
    intro i j h
    have hij : i≠j := fun e => h (by rw [e])
    simp [Matrix.one_apply,hij]
  have hJ : Even8 (movingJ1 b x dx) :=
    even8_mul hI (even_sub_jet (even_smul_jet _ hId) hA)
  exact ⟨even_add_jet hRj (even_smul_jet c hU),
    even_add_jet hI (even_smul_jet c hJ)⟩

def movingData (b : GraphBase K) (p l m : K) : Data (DualNumber K) :=
  ⟨movingRef b l (rootDot p l m),movingRef b m (rootDot p m l),
    constantJet (l/b.physical.A),constantJet (m/b.physical.A)⟩

theorem movingData_fst (b : GraphBase K) (p l m : K) :
    (movingData b p l m).map jetFst=physicalData b l m := by
  simp [movingData,Data.map,physicalData,movingRef_fst]

def reducedMatrix (b : GraphBase K) (p l m : K) (h s : Fin 2)
    (c d : DualNumber K) : Jet8 K :=
  fun i j => CubicReduction.eval (movingReduced b p l m h s i j) c d

theorem reduced_left_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hl : (refR b l).det≠0) (h : Fin 2)
    (c d : DualNumber K) (hz : CubicReduction.eval (movingCubic b p l m) c d=0) :
    reducedMatrix b p l m h 0 c d=
      CommutatorIdentities.cross (H (movingData b p l m).right d)
        (J (movingData b p l m).left c)
        (ringAffine (movingOddAffine b p l m h) c d) := by
  ext i j
  change CubicReduction.eval (reduceJet (movingRaw b p l m h 0 i j)
      (movingCubic b p l m)) c d=_
  rw [reduceJet_on_cubic _ _ _ _ hz]
  have he := raw_left_eval b u hδ hR hO p l m hl h c d i j
  simpa [ringAffine,movingEvenAffine,movingInverseAffine,movingData,
    movingRef,H,J] using he.symm

theorem reduced_right_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hm : (refR b m).det≠0) (h : Fin 2)
    (c d : DualNumber K) (hz : CubicReduction.eval (movingCubic b p l m) c d=0) :
    reducedMatrix b p l m h 1 c d=
      CommutatorIdentities.cross (H (movingData b p l m).left c)
        (J (movingData b p l m).right d)
        (ringAffine (movingOddAffine b p l m h) c d) := by
  ext i j
  change CubicReduction.eval (reduceJet (movingRaw b p l m h 1 i j)
      (movingCubic b p l m)) c d=_
  rw [reduceJet_on_cubic _ _ _ _ hz]
  have he := raw_right_eval b u hδ hR hO p l m hm h c d i j
  simpa [ringAffine,movingEvenAffine,movingInverseAffine,movingData,
    movingRef,H,J] using he.symm

/-- Exact sixteen root-swap equations over the moving dual chart.
This uses no constant cross-vector vanishing or spectral premise. -/
theorem actual_swap_rows (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (hLl : ((refR b l).transpose*Om b.physical).det≠0)
    (hLm : ((refR b m).transpose*Om b.physical).det≠0)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b p l m) c d=0) :
    let a := movingData b p l m
    (sample a g c d).q • vec (offBlock (reducedMatrix b p l m h 0 c d) g)+
      (sample a g c d).K.mulVec
        (vec (offBlock (reducedMatrix b p l m h 1 c d) g))=0 := by
  dsimp only
  have hl' := moving_inverse_pair b u l (rootDot p l m) c hd hc hr hl hLl
  have hm' := moving_inverse_pair b u m (rootDot p m l) d hd hc hr hm hLm
  have heL := moving_reference_even b u l (rootDot p l m) c hd hl hLl
  have heM := moving_reference_even b u m (rootDot p m l) d hd hm hLm
  apply swap_row _ _ _ _ _ _ heM.1 heL.2
  rw [reduced_left_binding b u hδ hR hO p l m hl h c d hz,
    reduced_right_binding b u hδ hR hO p l m hm h c d hz]
  exact full_root_swap _ _ _ _ _ _ _ hl'.2 hl'.1 hm'.1 hm'.2

end
end Brent.Paper2.Nonlinear.Receiving.JetSpectral
