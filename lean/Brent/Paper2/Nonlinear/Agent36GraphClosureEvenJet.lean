import Brent.Paper2.Nonlinear.Agent26CrossBoundaryCoefficientJet
import Brent.Paper2.Nonlinear.SourceResolvent

namespace Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open PhysicalReference (refR refU weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Graph roots, not the finite odd-denominator boundary. -/
theorem graph_root_left (b : GraphBase K) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    ActualDonorCancellation.qscalar b l=0 := by
  unfold ActualDonorCancellation.qscalar
  linear_combination l*hs-hp

theorem graph_root_right (b : GraphBase K) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    ActualDonorCancellation.qscalar b m=0 :=
  graph_root_left b m l (by simpa [add_comm] using hs)
    (by simpa [mul_comm] using hp)

theorem graph_S (s : Source K) (a d : K) :
    S s ⟨0,a,d⟩=Q s.base := by
  simp [S,cache_eq]

theorem graph_U (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0) :
    refU b l=D b.physical 0+m • D b.physical 1 := by
  rw [PhysicalReference.root_resolvent_linear b u hd l
    (graph_root_left b l m hs hp) hl]
  have h : -(cg b.physical+l)=m := by linear_combination -hs
  rw [sub_eq_add_neg,← neg_smul,h]

/-- At the graph boundary the two receiving pencils use the *other*
root in the donor contribution. No compatibility zero is assumed. -/
theorem graph_even_pencil (s : Source K) (a d l m : K)
    (hQ : (Q s.base).det≠0)
    (hs : l+m= -cg s.base.physical) (hp : l*m= -s.base.A) :
    receiving s ⟨0,a,d⟩ 0+l • receiving s ⟨0,a,d⟩ 1 =
      refR s.base l+(a+d*l) •
        (D s.base.physical 0+m • D s.base.physical 1) := by
  have hL := boundary_L s a d hQ
  simp only [receiving,cache_eq,hL,one_mul,mn,Fin.isValue,
    if_pos rfl,show (1 : Fin 4)≠0 by decide,if_false,
    zero_mul,sub_zero,zero_sub,refR]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination (-a*D s.base.physical 1 i j)*hs+
    (-d*D s.base.physical 1 i j)*hp

/-- Shifted donor factors in dual numbers; the base point is frozen
but neither root is frozen. t is the normalized ruling coordinate. -/
def shiftJet (b : GraphBase K) (p x y : K) : Jet8 K :=
  dj (shift (X b) x) (rootDot p x y • (1 : M8 (K:=K)))

theorem shiftJet_product (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    shiftJet b p l m*shiftJet b p m l=epsS b p := by
  simp only [shiftJet,dj_mul,shift_product,hs,hp,epsS]
  congr 1
  · simp [Q,cache_eq,neg_smul,sub_eq_add_neg]
  · have hsum := rootDot_sum p l m hne
    have hprod := rootDot_prod p l m hne
    simp only [shift,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,smul_add,smul_smul,dir]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (X b i j)*hsum+((1 : M8 (K:=K)) i j)*hprod

theorem movingLref_shift (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (p l m : K) :
    movingLref b l (rootDot p l m)=
      dj ((R b.physical 1).transpose*Om b.physical) 0*shiftJet b p l m := by
  rw [movingLref,shiftJet,dj_mul,PhysicalReference.reference_linear b u hd]
  congr 1
  simp [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
