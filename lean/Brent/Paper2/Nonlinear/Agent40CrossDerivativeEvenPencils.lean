import Brent.Paper2.Nonlinear.Agent36GraphClosureOddJet

/-! C195-G: exact moving even pencils on the physical trace-selector
path. The root-free receiving jets are evaluated before the vertex
gauge. Both root velocities and the derivative of L are retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent40CrossDerivative
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent36GraphClosure
open PhysicalReference (refR rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenReceiving0 (b : GraphBase K) : Jet8 K :=
  dj (R b.physical 0) 0+
    epsL b (rulingRatio b)*
      (mnJet b (slope b (rulingRatio b)) • dj (D b.physical 1) 0)

def evenReceiving1 (b : GraphBase K) : Jet8 K :=
  dj (R b.physical 1) 0+
    epsL b (rulingRatio b)*
      (epsB b (slope b (rulingRatio b)) • dj (D b.physical 0) 0)

theorem movingR_affine (b : GraphBase K) (p l m : K) :
    movingR b l (rootDot p l m)=
      dj (R b.physical 0) 0+rootJet p l m • dj (R b.physical 1) 0 := by
  rw [movingR,refR,cache_eq,rootJet,dj_smul,dj_add]
  simp

theorem shifted_donor_jet (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (p l m : K) :
    shiftJet b p l m*dj (D b.physical 1) 0=
      dj (D b.physical 0) 0+rootJet p l m • dj (D b.physical 1) 0 := by
  rw [shiftJet,dj_mul,shift,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul,donor_zero b hd,rootJet,dj_smul,dj_add]
  simp [Matrix.smul_mul]

/-- The moving product is -A+t, not the frozen graph value -A.
The derivative in mn is exactly the one required by the actual
root-free even receiving slice. -/
theorem mn_moving_product (b : GraphBase K) (p l m e : K)
    (ha : b.A≠0) (h0 : FirstJetPath.p0 b≠0)
    (hne : l≠m) (hp : l*m= -b.A) :
    mnJet b e=(epsB b e*rootJet p l m)*rootJet p m l := by
  rw [mul_assoc,rootJet_prod p b.A l m hne hp,mn_binding b ha h0,epsB]
  apply TrivSqZeroExt.ext <;>
    simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul] <;>
    field_simp [ha] <;> ring

/-- The actual left diagonal chart pencil is the root-free receiving
pencil over dual numbers. No determinant or commutator vanishing
is used. In particular the derivative of the root multiplying
the second receiving slice is included on the right. -/
theorem diagonal_even_pencil (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h0 : FirstJetPath.p0 b≠0)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0) :
    movingR b l (rootDot (rulingRatio b) l m)+
      diagonalChartJet b l m • movingU b l (rootDot (rulingRatio b) l m)=
      evenReceiving0 b+rootJet (rulingRatio b) l m • evenReceiving1 b := by
  have hmn := mn_moving_product b (rulingRatio b) l m
    (slope b (rulingRatio b)) u.A h0 hne hp
  rw [movingR_affine, movingU_physical b u hd hQ (rulingRatio b) l m hne hs hp hl,
    mul_assoc,shifted_donor_jet b hd]
  unfold diagonalChartJet evenReceiving0 evenReceiving1
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul]
  rw [← hmn]
  module

theorem diagonal_even_pencils (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h0 : FirstJetPath.p0 b≠0)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0)
    (hm : ((refR b m).transpose*Om b.physical).det≠0) :
    (movingR b l (rootDot (rulingRatio b) l m)+
      diagonalChartJet b l m • movingU b l (rootDot (rulingRatio b) l m)=
      evenReceiving0 b+rootJet (rulingRatio b) l m • evenReceiving1 b) ∧
    (movingR b m (rootDot (rulingRatio b) m l)+
      diagonalChartJet b m l • movingU b m (rootDot (rulingRatio b) m l)=
      evenReceiving0 b+rootJet (rulingRatio b) m l • evenReceiving1 b) :=
  ⟨diagonal_even_pencil b u hd hQ h0 l m hne hs hp hl,
   diagonal_even_pencil b u hd hQ h0 m l hne.symm
     (by simpa only [add_comm] using hs)
     (by simpa only [mul_comm] using hp) hm⟩

/-- The selected mixed pivot vanishes as a dual coefficient, not
merely in the constant projection. The inverse is the explicitly
differentiated inverse from the actual reduction. -/
theorem reduceJet_ccd_zero (n q : CubicReduction.Coeff (DualNumber K))
    (hq : q.ccd.fst≠0) : (reduceJet n q).ccd=0 := by
  have hi : q.ccd*scalarJetInv q.ccd.fst q.ccd.snd=1 := by
    cases h : q.ccd
    simpa only [h] using scalarJetInv_mul q.ccd.fst q.ccd.snd hq
  change n.ccd-(n.ccd*scalarJetInv q.ccd.fst q.ccd.snd)*q.ccd=0
  rw [mul_assoc,mul_comm (scalarJetInv _ _) q.ccd,hi,mul_one,sub_self]

end
end Brent.Paper2.Nonlinear.Receiving.Agent40CrossDerivative
