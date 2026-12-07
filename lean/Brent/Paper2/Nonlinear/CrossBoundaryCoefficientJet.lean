import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Nonlinear.CrossBoundaryPhysicalJet

/-! Moving dual coefficient operator. The ring expressions below
are the row-multilinear and trilinear expansions of ActualCubic and
ActualNumerators, with exactly their coefficient order. They do not
evaluate a Field-valued receiving function on dual numbers. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossBoundary
open PhysicalSource ActualNumerators ActualCrossReduction
open FirstJetPath
open scoped BigOperators
noncomputable section

section RingCoefficients
variable {S T : Type*} [CommRing S] [CommRing T]

def ringTriple (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S) (i j : Fin 8) :
    CubicReduction.Coeff S :=
  ⟨
    (A 0*B 0*C 1) i j+
      (A 0*B 1*C 0) i j+
      (A 1*B 0*C 0) i j,
    (A 0*B 0*C 2) i j+
      (A 0*B 2*C 0) i j+
      (A 2*B 0*C 0) i j,
    (A 0*B 1*C 1) i j+
      (A 1*B 0*C 1) i j+
      (A 1*B 1*C 0) i j,
    (A 0*B 1*C 2) i j+
      (A 0*B 2*C 1) i j+
      (A 1*B 0*C 2) i j+
      (A 1*B 2*C 0) i j+
      (A 2*B 0*C 1) i j+
      (A 2*B 1*C 0) i j,
    (A 0*B 2*C 2) i j+
      (A 2*B 0*C 2) i j+
      (A 2*B 2*C 0) i j,
    (A 1*B 1*C 1) i j,
    (A 1*B 1*C 2) i j+
      (A 1*B 2*C 1) i j+
      (A 2*B 1*C 1) i j,
    (A 1*B 2*C 2) i j+
      (A 2*B 1*C 2) i j+
      (A 2*B 2*C 1) i j,
    (A 2*B 2*C 2) i j⟩


def ringDiff (a b : CubicReduction.Coeff S) : CubicReduction.Coeff S :=
  ⟨a.c-b.c,a.d-b.d,a.cc-b.cc,a.cd-b.cd,a.dd-b.dd,
    a.ccc-b.ccc,a.ccd-b.ccd,a.cdd-b.cdd,a.ddd-b.ddd⟩


def ringRowDet (A B C : Matrix (Fin 4) (Fin 4) S) (r : Fin 4 → Fin 3) : S :=
  SmallDet.det4 (fun i j => if r i=0 then A i j else if r i=1 then B i j else C i j)

def ringDetCoeff (A B C : Matrix (Fin 4) (Fin 4) S) : CubicReduction.Coeff S :=
  ⟨
    ringRowDet A B C ![1,0,0,0]+
      ringRowDet A B C ![0,1,0,0]+
      ringRowDet A B C ![0,0,1,0]+
      ringRowDet A B C ![0,0,0,1],
    ringRowDet A B C ![2,0,0,0]+
      ringRowDet A B C ![0,2,0,0]+
      ringRowDet A B C ![0,0,2,0]+
      ringRowDet A B C ![0,0,0,2],
    ringRowDet A B C ![1,1,0,0]+
      ringRowDet A B C ![1,0,1,0]+
      ringRowDet A B C ![0,1,1,0]+
      ringRowDet A B C ![1,0,0,1]+
      ringRowDet A B C ![0,1,0,1]+
      ringRowDet A B C ![0,0,1,1],
    ringRowDet A B C ![2,1,0,0]+
      ringRowDet A B C ![1,2,0,0]+
      ringRowDet A B C ![2,0,1,0]+
      ringRowDet A B C ![0,2,1,0]+
      ringRowDet A B C ![1,0,2,0]+
      ringRowDet A B C ![0,1,2,0]+
      ringRowDet A B C ![2,0,0,1]+
      ringRowDet A B C ![0,2,0,1]+
      ringRowDet A B C ![0,0,2,1]+
      ringRowDet A B C ![1,0,0,2]+
      ringRowDet A B C ![0,1,0,2]+
      ringRowDet A B C ![0,0,1,2],
    ringRowDet A B C ![2,2,0,0]+
      ringRowDet A B C ![2,0,2,0]+
      ringRowDet A B C ![0,2,2,0]+
      ringRowDet A B C ![2,0,0,2]+
      ringRowDet A B C ![0,2,0,2]+
      ringRowDet A B C ![0,0,2,2],
    ringRowDet A B C ![1,1,1,0]+
      ringRowDet A B C ![1,1,0,1]+
      ringRowDet A B C ![1,0,1,1]+
      ringRowDet A B C ![0,1,1,1],
    ringRowDet A B C ![2,1,1,0]+
      ringRowDet A B C ![1,2,1,0]+
      ringRowDet A B C ![1,1,2,0]+
      ringRowDet A B C ![2,1,0,1]+
      ringRowDet A B C ![1,2,0,1]+
      ringRowDet A B C ![2,0,1,1]+
      ringRowDet A B C ![0,2,1,1]+
      ringRowDet A B C ![1,0,2,1]+
      ringRowDet A B C ![0,1,2,1]+
      ringRowDet A B C ![1,1,0,2]+
      ringRowDet A B C ![1,0,1,2]+
      ringRowDet A B C ![0,1,1,2],
    ringRowDet A B C ![2,2,1,0]+
      ringRowDet A B C ![2,1,2,0]+
      ringRowDet A B C ![1,2,2,0]+
      ringRowDet A B C ![2,2,0,1]+
      ringRowDet A B C ![2,0,2,1]+
      ringRowDet A B C ![0,2,2,1]+
      ringRowDet A B C ![2,1,0,2]+
      ringRowDet A B C ![1,2,0,2]+
      ringRowDet A B C ![2,0,1,2]+
      ringRowDet A B C ![0,2,1,2]+
      ringRowDet A B C ![1,0,2,2]+
      ringRowDet A B C ![0,1,2,2],
    ringRowDet A B C ![2,2,2,0]+
      ringRowDet A B C ![2,2,0,2]+
      ringRowDet A B C ![2,0,2,2]+
      ringRowDet A B C ![0,2,2,2]⟩


def ringComm (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S)
    (i j : Fin 8) : CubicReduction.Coeff S :=
  ringDiff (ringTriple A B C i j) (ringTriple C B A i j)

theorem ringTriple_map (f : S →+* T)
    (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S) (i j : Fin 8) :
    CubicReduction.mapCoeff f (ringTriple A B C i j)=
      ringTriple (fun k => (A k).map f) (fun k => (B k).map f)
        (fun k => (C k).map f) i j := by
  simp only [ringTriple,CubicReduction.mapCoeff,map_add,
    ← Matrix.map_mul,Matrix.map_apply]

theorem ringDiff_map (f : S →+* T) (a b : CubicReduction.Coeff S) :
    CubicReduction.mapCoeff f (ringDiff a b)=
      ringDiff (CubicReduction.mapCoeff f a) (CubicReduction.mapCoeff f b) := by
  simp [ringDiff,CubicReduction.mapCoeff]

theorem ringComm_map (f : S →+* T)
    (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S) (i j : Fin 8) :
    CubicReduction.mapCoeff f (ringComm A B C i j)=
      ringComm (fun k => (A k).map f) (fun k => (B k).map f)
        (fun k => (C k).map f) i j := by
  simp only [ringComm,ringDiff_map,ringTriple_map]

theorem ringRowDet_map (f : S →+* T)
    (A B C : Matrix (Fin 4) (Fin 4) S) (r : Fin 4 → Fin 3) :
    f (ringRowDet A B C r)=ringRowDet (A.map f) (B.map f) (C.map f) r := by
  unfold ringRowDet
  rw [CrossPolynomialOperator.map_det4]
  congr 1
  ext i j
  simp only [Matrix.map_apply,apply_ite (f : S → T)]

theorem ringDetCoeff_map (f : S →+* T)
    (A B C : Matrix (Fin 4) (Fin 4) S) :
    CubicReduction.mapCoeff f (ringDetCoeff A B C)=
      ringDetCoeff (A.map f) (B.map f) (C.map f) := by
  simp only [ringDetCoeff,CubicReduction.mapCoeff,map_add,ringRowDet_map]

def ringAffine (A : Fin 3 → Matrix (Fin 8) (Fin 8) S) (c d : S) :
    Matrix (Fin 8) (Fin 8) S := A 0+c • A 1+d • A 2

theorem ringTriple_expand (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S)
    (c d : S) (i j : Fin 8) :
    (ringAffine A c d*ringAffine B c d*ringAffine C c d) i j=
      (A 0*B 0*C 0) i j+CubicReduction.eval (ringTriple A B C i j) c d := by
  simp [ringAffine,ringTriple,CubicReduction.eval,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem ringComm_expand (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) S)
    (c d : S) (i j : Fin 8) :
    (CommutatorIdentities.cross (ringAffine A c d) (ringAffine B c d)
      (ringAffine C c d)) i j=
      (A 0*B 0*C 0-C 0*B 0*A 0) i j+
        CubicReduction.eval (ringComm A B C i j) c d := by
  unfold CommutatorIdentities.cross ringComm
  rw [Matrix.sub_apply,ringTriple_expand,ringTriple_expand]
  simp [ringDiff,CubicReduction.eval,Matrix.sub_apply] <;> ring
end RingCoefficients

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def movingEvenAffine (b : GraphBase K) (p l m : K) (right : Bool) :
    Fin 3 → Jet8 K :=
  let dx := rootDot p l m
  ![movingR b l dx,if right then 0 else movingU b l dx,
    if right then movingU b l dx else 0]

def movingInverseAffine (b : GraphBase K) (p l m : K) (right : Bool) :
    Fin 3 → Jet8 K :=
  let dx := rootDot p l m
  ![movingJ0 b l dx,if right then 0 else movingJ1 b l dx,
    if right then movingJ1 b l dx else 0]

theorem movingEvenAffine_fst (b : GraphBase K) (p l m : K) (r : Bool) (i : Fin 3) :
    (movingEvenAffine b p l m r i).map jetFst=evenAffine b l r i := by
  cases r <;> fin_cases i <;> simp [movingEvenAffine,evenAffine]

theorem movingInverseAffine_fst (b : GraphBase K) (p l m : K) (r : Bool) (i : Fin 3) :
    (movingInverseAffine b p l m r i).map jetFst=inverseAffine b l r i := by
  cases r <;> fin_cases i <;> simp [movingInverseAffine,inverseAffine]

def movingRaw (b : GraphBase K) (p l m : K) (h s : Fin 2) (i j : Fin 8) :
    CubicReduction.Coeff (DualNumber K) :=
  if s=0 then ringComm (movingEvenAffine b p m l true)
    (movingInverseAffine b p l m false) (movingOddAffine b p l m h) i j
  else ringComm (movingEvenAffine b p l m false)
    (movingInverseAffine b p m l true) (movingOddAffine b p l m h) i j

def movingCubic (b : GraphBase K) (p l m : K) :
    CubicReduction.Coeff (DualNumber K) :=
  let A := movingR b m (rootDot p m l)-movingR b l (rootDot p l m)
  let B := -movingU b l (rootDot p l m)
  let C := movingU b m (rootDot p m l)
  ringDiff
    (ringDetCoeff (CrossPolynomialOperator.block A 0)
      (CrossPolynomialOperator.block B 0) (CrossPolynomialOperator.block C 0))
    (ringDetCoeff (CrossPolynomialOperator.block A 1)
      (CrossPolynomialOperator.block B 1) (CrossPolynomialOperator.block C 1))

theorem movingCubic_fst (b : GraphBase K) (p l m : K) :
    CubicReduction.mapCoeff jetFst (movingCubic b p l m)=
      ActualCubic.chartCoeff b l m := by
  simp only [movingCubic,ringDiff_map,ringDetCoeff_map,
    CrossPolynomialOperator.map_block,Matrix.map_sub,MatrixScalarMap.map_neg,
    movingR_fst,movingU_fst]
  rfl

theorem movingRaw_fst (b : GraphBase K) (p l m : K) (h s : Fin 2)
    (i j : Fin 8) (a d : K) (hQ : (Q b).det≠0) :
    CubicReduction.mapCoeff jetFst (movingRaw b p l m h s i j)=
      if s=0 then crossCoeff (EtaArchive.actualSource b) ⟨0,a,d⟩ l m h i j
      else RightChartNumeratorTransport.rightCross (EtaArchive.actualSource b) ⟨0,a,d⟩ l m h i j := by
  fin_cases s
  · simp only [movingRaw,if_true,ringComm_map,movingEvenAffine_fst,
      movingInverseAffine_fst,movingOddAffine_fst b p l m h a d hQ]
    rfl
  · simp only [movingRaw,show (1 : Fin 2)≠0 by decide,if_false,
      ringComm_map,movingEvenAffine_fst,movingInverseAffine_fst,
      movingOddAffine_fst b p l m h a d hQ]
    rfl

/-- Use the exact original c²d pivot, including its derivative.
This is the dual version of CubicReduction.reduce. -/
def reduceJet (n q : CubicReduction.Coeff (DualNumber K)) :
    CubicReduction.Coeff (DualNumber K) :=
  CubicReduction.subtractMultiple n q
    (n.ccd*scalarJetInv q.ccd.fst q.ccd.snd)

theorem reduceJet_fst (n q : CubicReduction.Coeff (DualNumber K)) :
    CubicReduction.mapCoeff jetFst (reduceJet n q)=
      CubicReduction.reduce (CubicReduction.mapCoeff jetFst n)
        (CubicReduction.mapCoeff jetFst q) := by
  unfold reduceJet CubicReduction.reduce
  rw [CubicReduction.map_reduction]
  congr 1
  simp [CubicReduction.mapCoeff,scalarJetInv,jetFst_apply,
    TrivSqZeroExt.fst_mul,div_eq_mul_inv]

/-- The common pivot vanishes as a dual number, not merely after
projection to the graph. Thus both its value and its derivative
are absent from the packed five-monomial coefficient vector. -/
theorem reduceJet_ccd_zero (n q : CubicReduction.Coeff (DualNumber K))
    (hq : q.ccd.fst≠0) : (reduceJet n q).ccd=0 := by
  have hi : q.ccd*scalarJetInv q.ccd.fst q.ccd.snd=1 := by
    have he : q.ccd=(⟨q.ccd.fst,q.ccd.snd⟩ : DualNumber K) := by
      apply TrivSqZeroExt.ext <;> rfl
    conv_lhs => rw [he]
    exact scalarJetInv_mul _ _ hq
  change n.ccd-(n.ccd*scalarJetInv q.ccd.fst q.ccd.snd)*q.ccd=0
  rw [mul_assoc,mul_comm (scalarJetInv q.ccd.fst q.ccd.snd) q.ccd,hi,
    mul_one,sub_self]

theorem reduceJet_on_cubic (n q : CubicReduction.Coeff (DualNumber K))
    (c d : DualNumber K) (hz : CubicReduction.eval q c d=0) :
    CubicReduction.eval (reduceJet n q) c d=CubicReduction.eval n c d :=
  (CubicReduction.on_cubic n q _ c d hz).symm

def movingReduced (b : GraphBase K) (p l m : K) (h s : Fin 2) (i j : Fin 8) :
    CubicReduction.Coeff (DualNumber K) :=
  reduceJet (movingRaw b p l m h s i j) (movingCubic b p l m)

theorem movingReduced_fst (b : GraphBase K) (p l m : K) (h s : Fin 2)
    (i j : Fin 8) (a d : K) (hQ : (Q b).det≠0) :
    CubicReduction.mapCoeff jetFst (movingReduced b p l m h s i j)=
      if s=0 then leftReduced b ⟨0,a,d⟩ l m h i j
      else rightReduced b ⟨0,a,d⟩ l m h i j := by
  rw [movingReduced,reduceJet_fst,movingRaw_fst b p l m h s i j a d hQ,
    movingCubic_fst]
  fin_cases s <;> rfl

/-- The physical field pivot certificate suffices for the dual
common-pivot cancellation in either chart and every matrix entry. -/
theorem movingReduced_ccd_zero (b : GraphBase K) (p l m : K)
    (h s : Fin 2) (i j : Fin 8)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (movingReduced b p l m h s i j).ccd=0 := by
  apply reduceJet_ccd_zero
  have he := congrArg CubicReduction.Coeff.ccd (movingCubic_fst b p l m)
  change (movingCubic b p l m).ccd.fst=(ActualCubic.chartCoeff b l m).ccd at he
  exact he.symm ▸ hq

def jetFive (n : CubicReduction.Coeff (DualNumber K)) : Fin 5 → K :=
  ![n.c.snd,n.d.snd,n.cc.snd,n.cd.snd,n.dd.snd]

def derivativeEntries (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 2 → Fin 5 → Fin 16 → K :=
  fun s k i => jetFive (movingReduced b p l m h s
    (Fin.ofNat 8 (4*g.val+i.val/4))
    (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))) k

/-- The exact 160-vector of moving-root derivatives in the archived
parity-block convention, NOT the five generic field coefficients. -/
def actualDerivativeVector (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 160 → K := packBoundary (derivativeEntries b p l m h g)

theorem derivative_eval (n : CubicReduction.Coeff (DualNumber K))
    (c d : DualNumber K)
    (hc : n.c.fst=0) (hd : n.d.fst=0)
    (hcc : n.cc.fst=0) (hcd : n.cd.fst=0) (hdd : n.dd.fst=0)
    (h3 : n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0) :
    (CubicReduction.eval n c d).snd=
      ∑ k : Fin 5,CrossCoefficient.mon c.fst d.fst k*jetFive n k := by
  obtain ⟨hccc,hccd,hcdd,hddd⟩ := h3
  rw [residualJet_eval n c d hc hd hcc hcd hdd hccc hccd hcdd hddd]
  simp [CrossCoefficient.mon,jetFive,Fin.sum_univ_succ,pow_two] <;> ring

end
end Brent.Paper2.Nonlinear.Receiving.CrossBoundary
