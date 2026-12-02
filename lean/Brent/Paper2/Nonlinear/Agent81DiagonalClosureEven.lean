import Brent.Paper2.Nonlinear.Agent36GraphClosureOddJet
import Brent.Paper2.Nonlinear.FirstJetTrace

/-! Actual even receiving pencil on the trace-selector path. The
complementary donor root is moving, as is the physical beta coordinate.
In particular the product of the two roots has derivative one, not zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent81DiagonalClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent36GraphClosure
open PhysicalReference (rulingRatio refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def beta (b : GraphBase K) : DualNumber K :=
  epsB b (slope b (rulingRatio b))

def evenZero (b : GraphBase K) : Jet8 K :=
  dj (R b.physical 0) 0+
    epsL b (rulingRatio b)*
      (mnJet b (slope b (rulingRatio b)) • dj (D b.physical 1) 0)

def evenOne (b : GraphBase K) : Jet8 K :=
  dj (R b.physical 1) 0+
    epsL b (rulingRatio b)*(beta b • dj (D b.physical 0) 0)

theorem beta_root_product (b : GraphBase K) (l m : K)
    (ha : b.A≠0) (h0 : p0 b≠0)
    (hne : l≠m) (hp : l*m= -b.A) :
    beta b*(rootJet (rulingRatio b) l m*rootJet (rulingRatio b) m l)=
      mnJet b (slope b (rulingRatio b)) := by
  rw [rootJet_prod _ _ _ _ hne hp,mn_binding b ha h0]
  apply TrivSqZeroExt.ext <;>
    simp [beta,epsB,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,
      smul_eq_mul,div_eq_mul_inv,ha] <;> field_simp [ha] <;> ring

theorem movingR_root (b : GraphBase K) (p l m : K) :
    movingR b l (rootDot p l m)=
      dj (R b.physical 0) 0+rootJet p l m • dj (R b.physical 1) 0 := by
  rw [rootJet,dj_smul,dj_add]
  simp [movingR,refR,cache_eq,zero_smul,add_zero,zero_add]

/-- The complementary shift times the actual donor reference, without
freezing its nilpotent component. -/
theorem shifted_donor_jet (b : GraphBase K) (p l m : K)
    (hd : (D b.physical 1).det≠0) :
    shiftJet b p l m*dj (D b.physical 1) 0=
      dj (D b.physical 0) 0+rootJet p l m • dj (D b.physical 1) 0 := by
  rw [shiftJet,dj_mul,rootJet,dj_smul,dj_add]
  simp [shift,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    donor_zero b hd,mul_zero,zero_smul,zero_add,add_zero]

/-- The full actual even chart pencil is the root-free physical
even path. Both sides are dual matrices; this supplies the chart
velocity term in addition to the physical slice velocities. -/
theorem diagonal_even_pencil (b : GraphBase K) (u : UnitOpen b.physical)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (hd : (D b.physical 1).det≠0)
    (hQ : (Q b).det≠0) (h0 : p0 b≠0)
    (hl : ((refR b l).transpose*Om b.physical).det≠0) :
    movingR b l (rootDot (rulingRatio b) l m)+
      diagonalChartJet b l m • movingU b l (rootDot (rulingRatio b) l m)=
      evenZero b+rootJet (rulingRatio b) l m • evenOne b := by
  let x := rootJet (rulingRatio b) l m
  let y := rootJet (rulingRatio b) m l
  have hprod : (beta b*x)*y=mnJet b (slope b (rulingRatio b)) := by
    rw [mul_assoc]
    exact beta_root_product b l m u.A h0 hne hp
  rw [movingR_root,movingU_physical b u hd hQ _ l m hne hs hp hl,
    mul_assoc,shifted_donor_jet b _ m l hd]
  change dj (R b.physical 0) 0+x • dj (R b.physical 1) 0+
    (beta b*x) • (epsL b (rulingRatio b)*
      (dj (D b.physical 0) 0+y • dj (D b.physical 1) 0))=_
  unfold evenZero evenOne
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,hprod]
  rw [show beta b*x=x*beta b by ring]
  abel

/-- Actual left and right chart evaluations share the same two
physical even jets. -/
theorem diagonal_even_affine_left (b : GraphBase K)
    (u : UnitOpen b.physical) (l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h0 : p0 b≠0)
    (hl : ((refR b l).transpose*Om b.physical).det≠0) :
    ringAffine (movingEvenAffine b (rulingRatio b) l m false)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=
      evenZero b+rootJet (rulingRatio b) l m • evenOne b := by
  simpa [ringAffine,movingEvenAffine] using
    diagonal_even_pencil b u l m hne hs hp hd hQ h0 hl

theorem diagonal_even_affine_right (b : GraphBase K)
    (u : UnitOpen b.physical) (l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h0 : p0 b≠0)
    (hm : ((refR b m).transpose*Om b.physical).det≠0) :
    ringAffine (movingEvenAffine b (rulingRatio b) m l true)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=
      evenZero b+rootJet (rulingRatio b) m l • evenOne b := by
  simpa [ringAffine,movingEvenAffine] using
    diagonal_even_pencil b u m l hne.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp)
      hd hQ h0 hm

/-- The physical slice jets expand to the archived unscaled even
receiving derivatives, prior to the fixed vertex transformation. -/
theorem evenZero_binding (b : GraphBase K) (ha : b.A≠0)
    (h0 : p0 b≠0) :
    evenZero b=
      dj (R b.physical 0+ActualDonorCompatibility.extra b 0)
        (FirstJetTrace.evenReceivingDot b (rulingRatio b) 0) := by
  rw [evenZero,mn_binding b ha h0,dj_smul,epsL,dj_mul,dj_add]
  simp [FirstJetTrace.evenReceivingDot,FirstJetTrace.evenIndex,
    even0,even1,mix2,ActualDonorCompatibility.extra,Fin.sum_univ_two,
    zero_smul,add_zero,zero_add,one_mul,neg_smul]

theorem evenOne_binding (b : GraphBase K) :
    evenOne b=
      dj (R b.physical 1+ActualDonorCompatibility.extra b 1)
        (FirstJetTrace.evenReceivingDot b (rulingRatio b) 1) := by
  rw [evenOne,beta,epsB,dj_smul,epsL,dj_mul,dj_add]
  simp [FirstJetTrace.evenReceivingDot,FirstJetTrace.evenIndex,
    even0,even1,mix2,ActualDonorCompatibility.extra,Fin.sum_univ_two,
    zero_smul,add_zero,zero_add,one_mul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent81DiagonalClosure
