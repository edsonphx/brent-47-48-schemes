import Brent.Paper2.Nonlinear.OddJetPhysical

/-! Exact construction of the 448 unknowns in the graph first-jet
operator. All nine unreduced coefficients are computed from the
physical matrices over dual numbers; the common cubic pivot is
removed using its actual reciprocal jet. The resulting vector is
not a list of independently introduced unknown derivatives. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetCoefficients
open scoped BigOperators
open PhysicalSource ActualOddRulingDegree ActualOddJetTransport
open FirstJetPath OddJetClearing OddJetPhysical
noncomputable section

abbrev Mat (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

section Ring
variable {R : Type*} [CommRing R]

def tripleRing (A B C : Fin 3 → Mat R 8) (i j : Fin 8) :
    CubicReduction.Coeff R :=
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


def rowDet (A B C : Mat R 4) (r : Fin 4 → Fin 3) : R :=
  SmallDet.det4 (fun i j => if r i=0 then A i j else if r i=1 then B i j else C i j)

def detCoeff (A B C : Mat R 4) : CubicReduction.Coeff R :=
  ⟨
    rowDet A B C ![1,0,0,0]+
      rowDet A B C ![0,1,0,0]+
      rowDet A B C ![0,0,1,0]+
      rowDet A B C ![0,0,0,1],
    rowDet A B C ![2,0,0,0]+
      rowDet A B C ![0,2,0,0]+
      rowDet A B C ![0,0,2,0]+
      rowDet A B C ![0,0,0,2],
    rowDet A B C ![1,1,0,0]+
      rowDet A B C ![1,0,1,0]+
      rowDet A B C ![0,1,1,0]+
      rowDet A B C ![1,0,0,1]+
      rowDet A B C ![0,1,0,1]+
      rowDet A B C ![0,0,1,1],
    rowDet A B C ![2,1,0,0]+
      rowDet A B C ![1,2,0,0]+
      rowDet A B C ![2,0,1,0]+
      rowDet A B C ![0,2,1,0]+
      rowDet A B C ![1,0,2,0]+
      rowDet A B C ![0,1,2,0]+
      rowDet A B C ![2,0,0,1]+
      rowDet A B C ![0,2,0,1]+
      rowDet A B C ![0,0,2,1]+
      rowDet A B C ![1,0,0,2]+
      rowDet A B C ![0,1,0,2]+
      rowDet A B C ![0,0,1,2],
    rowDet A B C ![2,2,0,0]+
      rowDet A B C ![2,0,2,0]+
      rowDet A B C ![0,2,2,0]+
      rowDet A B C ![2,0,0,2]+
      rowDet A B C ![0,2,0,2]+
      rowDet A B C ![0,0,2,2],
    rowDet A B C ![1,1,1,0]+
      rowDet A B C ![1,1,0,1]+
      rowDet A B C ![1,0,1,1]+
      rowDet A B C ![0,1,1,1],
    rowDet A B C ![2,1,1,0]+
      rowDet A B C ![1,2,1,0]+
      rowDet A B C ![1,1,2,0]+
      rowDet A B C ![2,1,0,1]+
      rowDet A B C ![1,2,0,1]+
      rowDet A B C ![2,0,1,1]+
      rowDet A B C ![0,2,1,1]+
      rowDet A B C ![1,0,2,1]+
      rowDet A B C ![0,1,2,1]+
      rowDet A B C ![1,1,0,2]+
      rowDet A B C ![1,0,1,2]+
      rowDet A B C ![0,1,1,2],
    rowDet A B C ![2,2,1,0]+
      rowDet A B C ![2,1,2,0]+
      rowDet A B C ![1,2,2,0]+
      rowDet A B C ![2,2,0,1]+
      rowDet A B C ![2,0,2,1]+
      rowDet A B C ![0,2,2,1]+
      rowDet A B C ![2,1,0,2]+
      rowDet A B C ![1,2,0,2]+
      rowDet A B C ![2,0,1,2]+
      rowDet A B C ![0,2,1,2]+
      rowDet A B C ![1,0,2,2]+
      rowDet A B C ![0,1,2,2],
    rowDet A B C ![2,2,2,0]+
      rowDet A B C ![2,2,0,2]+
      rowDet A B C ![2,0,2,2]+
      rowDet A B C ![0,2,2,2]⟩


def diff (a b : CubicReduction.Coeff R) : CubicReduction.Coeff R :=
  ⟨a.c-b.c,a.d-b.d,a.cc-b.cc,a.cd-b.cd,a.dd-b.dd,
    a.ccc-b.ccc,a.ccd-b.ccd,a.cdd-b.cdd,a.ddd-b.ddd⟩

def commRing (A B C : Fin 3 → Mat R 8) (i j : Fin 8) :
    CubicReduction.Coeff R :=
  diff (tripleRing A B C i j) (tripleRing C B A i j)

theorem triple_expand (A B C : Fin 3 → Mat R 8) (c d : R)
    (i j : Fin 8) :
    ((A 0+c • A 1+d • A 2)*(B 0+c • B 1+d • B 2)*
      (C 0+c • C 1+d • C 2)) i j =
      (A 0*B 0*C 0) i j+CubicReduction.eval (tripleRing A B C i j) c d := by
  simp [tripleRing,CubicReduction.eval,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul] <;> ring

theorem diff_eval (a b : CubicReduction.Coeff R) (c d : R) :
    CubicReduction.eval (diff a b) c d=
      CubicReduction.eval a c d-CubicReduction.eval b c d := by
  simp [diff,CubicReduction.eval] <;> ring

theorem comm_expand (A B C : Fin 3 → Mat R 8) (c d : R)
    (i j : Fin 8) :
    (((A 0+c • A 1+d • A 2)*(B 0+c • B 1+d • B 2)*
      (C 0+c • C 1+d • C 2)) -
     ((C 0+c • C 1+d • C 2)*(B 0+c • B 1+d • B 2)*
      (A 0+c • A 1+d • A 2))) i j =
    (A 0*B 0*C 0-C 0*B 0*A 0) i j+
      CubicReduction.eval (commRing A B C i j) c d := by
  rw [Matrix.sub_apply,triple_expand,triple_expand,commRing,diff_eval,
    Matrix.sub_apply]
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def refJet (b : GraphBase K) (p l m : K) : JM :=
  matrixJet (rPoly b) l (MovingRulingRootJets.velocity p l m)

def Ujet (b : GraphBase K) (p l m : K) : JM :=
  Linv b l (MovingRulingRootJets.velocity p l m)*dj (PhysicalReference.weightedZ b) 0

def chartBlock (a : JM (K:=K)) (g : Fin 2) :
    Mat (DualNumber K) 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

/-- The actual determinant cubic, using the original order of c,d
and the two affine physical reference jets. -/
def cubicJet (b : GraphBase K) (p l m : K) :
    CubicReduction.Coeff (DualNumber K) :=
  let A := refJet b p m l-refJet b p l m
  let B := -Ujet b p l m
  let C := Ujet b p m l
  diff (detCoeff (chartBlock A 0) (chartBlock B 0) (chartBlock C 0))
    (detCoeff (chartBlock A 1) (chartBlock B 1) (chartBlock C 1))

def physicalOddAffine (b : GraphBase K) (p l m : K) (h : Fin 2) :
    Fin 3 → JM (K:=K) :=
  ![Rconst b h,physicalT b p l m h,physicalT b p m l h]

def inverseAffineJet (b : GraphBase K) (p l m : K) (ch : Fin 2) :
    Fin 3 → JM (K:=K) :=
  if ch=0 then
    ![J0jet b l (MovingRulingRootJets.velocity p l m),J1jet b l (MovingRulingRootJets.velocity p l m),0]
  else
    ![J0jet b m (MovingRulingRootJets.velocity p m l),0,J1jet b m (MovingRulingRootJets.velocity p m l)]

def oddCoeffJet (b : GraphBase K) (p l m : K) (ch : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff (DualNumber K) :=
  commRing (physicalOddAffine b p l m 0)
    (inverseAffineJet b p l m ch) (physicalOddAffine b p l m 1) i j

def pivotInv (q : CubicReduction.Coeff (DualNumber K)) : DualNumber K :=
  MovingRootInverseJets.reciprocal q.ccd.fst q.ccd.snd

theorem pivot_cancel (q : CubicReduction.Coeff (DualNumber K))
    (hq : q.ccd.fst≠0) : q.ccd*pivotInv q=1 := by
  have he : q.ccd=(⟨q.ccd.fst,q.ccd.snd⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;> rfl
  rw [pivotInv]
  calc
    _ = (⟨q.ccd.fst,q.ccd.snd⟩ : DualNumber K)*
        MovingRootInverseJets.reciprocal q.ccd.fst q.ccd.snd := by rw [← he]
    _ = 1 := MovingRootInverseJets.reciprocal_right _ _ hq

def reduceJet (n q : CubicReduction.Coeff (DualNumber K)) :
    CubicReduction.Coeff (DualNumber K) :=
  CubicReduction.subtractMultiple n q (n.ccd*pivotInv q)

theorem reduced_pivot_zero (n q : CubicReduction.Coeff (DualNumber K))
    (hq : q.ccd.fst≠0) : (reduceJet n q).ccd=0 := by
  have h := pivot_cancel q hq
  change n.ccd-(n.ccd*pivotInv q)*q.ccd=0
  calc
    _ = n.ccd-n.ccd*(q.ccd*pivotInv q) := by ring
    _ = 0 := by rw [h,mul_one,sub_self]

theorem reduced_pure_left (n q : CubicReduction.Coeff (DualNumber K))
    (hn : n.ddd=0) (hq : q.ddd=0) : (reduceJet n q).ddd=0 := by
  simp [reduceJet,CubicReduction.subtractMultiple,hn,hq]

theorem reduced_pure_right (n q : CubicReduction.Coeff (DualNumber K))
    (hn : n.ccc=0) (hq : q.ccc=0) : (reduceJet n q).ccc=0 := by
  simp [reduceJet,CubicReduction.subtractMultiple,hn,hq]

theorem oddCoeff_left_pure (b : GraphBase K) (p l m : K)
    (i j : Fin 8) : (oddCoeffJet b p l m 0 i j).ddd=0 := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet]

theorem oddCoeff_right_pure (b : GraphBase K) (p l m : K)
    (i j : Fin 8) : (oddCoeffJet b p l m 1 i j).ccc=0 := by
  simp [oddCoeffJet,commRing,diff,tripleRing,inverseAffineJet]

def actualReduced (b : GraphBase K) (p l m : K) (ch : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff (DualNumber K) :=
  reduceJet (oddCoeffJet b p l m ch i j) (cubicJet b p l m)

/-- Entries of the archived coefficient vector are row-major within
each parity block. No off-diagonal block is identified with a
diagonal one. -/
def physIndex (g : Fin 2) (i : Fin 4) : Fin 8 :=
  ⟨4*g.val+i.val,by have hg := g.isLt; have hi := i.isLt; omega⟩

def coefficientEntry (b : GraphBase K) (p l m : K) (g ch : Fin 2)
    (k : Fin 7) (i j : Fin 4) : DualNumber K :=
  CubicReduction.vector
    (actualReduced b p l m ch (physIndex g i) (physIndex g j)) ch.val k

def column (g ch : Fin 2) (k : Fin 7) (i j : Fin 4) : Fin 448 :=
  ⟨224*g.val+112*ch.val+16*k.val+4*i.val+j.val,by
    have hg := g.isLt
    have hc := ch.isLt
    have hk := k.isLt
    have hi := i.isLt
    have hj := j.isLt
    omega⟩

def derivativeVector (b : GraphBase K) (p l m : K) : Fin 448 → K :=
  fun j => (coefficientEntry b p l m (Fin.ofNat 2 (j.val/224))
    (Fin.ofNat 2 (j.val/112)) (Fin.ofNat 7 (j.val/16))
    (Fin.ofNat 4 (j.val/4)) (Fin.ofNat 4 j.val)).snd

theorem derivative_column (b : GraphBase K) (p l m : K)
    (g ch : Fin 2) (k : Fin 7) (i j : Fin 4) :
    derivativeVector b p l m (column g ch k i j)=
      (coefficientEntry b p l m g ch k i j).snd := by
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  have h0 : Fin.ofNat 2 ((column g ch k i j).val/224)=g := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/224)%2=g.val
    omega
  have h1 : Fin.ofNat 2 ((column g ch k i j).val/112)=ch := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/112)%2=ch.val
    omega
  have h2 : Fin.ofNat 7 ((column g ch k i j).val/16)=k := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/16)%7=k.val
    omega
  have h3 : Fin.ofNat 4 ((column g ch k i j).val/4)=i := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/4)%4=i.val
    omega
  have h4 : Fin.ofNat 4 (column g ch k i j).val=j := by
    apply Fin.ext
    change (224*g.val+112*ch.val+16*k.val+4*i.val+j.val)%4=j.val
    omega
  simp only [derivativeVector,h0,h1,h2,h3,h4]

/-- Extraction is valid for every packed coefficient, not just the
64 diagonal-path evaluations. -/
theorem derivative_entries_zero (b : GraphBase K) (p l m : K)
    (h : derivativeVector b p l m=0) :
    ∀ g ch k i j, (coefficientEntry b p l m g ch k i j).snd=0 := by
  intro g ch k i j
  have hh := congrFun h (column g ch k i j)
  rw [derivative_column] at hh
  exact hh

end
end Brent.Paper2.Nonlinear.Receiving.OddJetCoefficients
