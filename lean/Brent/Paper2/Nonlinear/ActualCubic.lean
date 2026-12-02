import Brent.Paper2.Nonlinear.CubicBalance
import Brent.Paper2.Nonlinear.CubicReduction

/-! Exact coefficient binding of the actual receiving cubic. The
determinant expansion is by row multilinearity: all 81 assignments
of the four rows to the three matrices are included. The constant
and degree-four terms cancel by the actual donor/receiver identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCubic
open PhysicalSource CubicBalance
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rowDet (A B C : M4 (K:=K)) (r : Fin 4 → Fin 3) : K :=
  SmallDet.det4 (fun i j => if r i=0 then A i j else if r i=1 then B i j else C i j)

def coeff (A B C : M4 (K:=K)) : CubicReduction.Coeff K :=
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem det_expand (A B C : M4 (K:=K)) (c d : K) :
    SmallDet.det4 (A+c • B+d • C)=SmallDet.det4 A+
      CubicReduction.eval (coeff A B C) c d+SmallDet.det4 (c • B+d • C) := by
  simp [coeff,rowDet,CubicReduction.eval,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

def difference (a b : CubicReduction.Coeff K) : CubicReduction.Coeff K :=
  ⟨a.c-b.c,a.d-b.d,a.cc-b.cc,a.cd-b.cd,a.dd-b.dd,
    a.ccc-b.ccc,a.ccd-b.ccd,a.cdd-b.cdd,a.ddd-b.ddd⟩

theorem eval_difference (a b : CubicReduction.Coeff K) (c d : K) :
    CubicReduction.eval (difference a b) c d=
      CubicReduction.eval a c d-CubicReduction.eval b c d := by
  unfold difference CubicReduction.eval
  ring

def detDiff (A : M8 (K:=K)) : K :=
  SmallDet.det4 (block A 0)-SmallDet.det4 (block A 1)

theorem detDiff_zero (A : M8 (K:=K)) (h : balanced A) : detDiff A=0 := by
  unfold detDiff balanced at *
  rw [SmallDet.det4_eq,SmallDet.det4_eq,h,sub_self]

def chartConstant (b : GraphBase K) (l m : K) : M8 (K:=K) :=
  PhysicalReference.refR b m-PhysicalReference.refR b l

def chart (b : GraphBase K) (l m c d : K) : M8 (K:=K) :=
  chartConstant b l m+c • (-PhysicalReference.refU b l)+d • PhysicalReference.refU b m

def chartCoeff (b : GraphBase K) (l m : K) : CubicReduction.Coeff K :=
  difference
    (coeff (block (chartConstant b l m) 0)
      (block (-PhysicalReference.refU b l) 0) (block (PhysicalReference.refU b m) 0))
    (coeff (block (chartConstant b l m) 1)
      (block (-PhysicalReference.refU b l) 1) (block (PhysicalReference.refU b m) 1))

theorem chartConstant_eq (b : GraphBase K) (l m : K) :
    chartConstant b l m=(m-l) • R b.physical 1 := by
  unfold chartConstant PhysicalReference.refR
  simp only [cache_eq,sub_smul]
  abel

theorem constant_balanced (b : GraphBase K) (u : UnitOpen b.physical) (l m : K) :
    balanced (chartConstant b l m) := by
  rw [chartConstant_eq]
  simpa using balanced_receiver_pencil b.physical u 0 (m-l)

theorem top_pencil (s : Source K) (v : Input K) (l m c d : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hd : (D s.base.physical 1).det≠0) :
    c • (-resolvent s.base l)+d • resolvent s.base m=
      L s v*((d-c) • D s.base.physical 0+(d*l-c*m) • D s.base.physical 1) := by
  have hn : ((d-c) • D s.base.physical 0+(d*l-c*m) • D s.base.physical 1)=
      ((-c) • shift (X s.base) m+d • shift (X s.base) l)*D s.base.physical 1 := by
    simp only [shift,smul_add,smul_smul,Matrix.add_mul,Matrix.smul_mul,
      donor_zero _ hd,Matrix.one_mul]
    module
  rw [hn,L,cache_eq,← mul_assoc (Q s.base*inv (S s v)),
    mul_assoc (Q s.base),inverse_split s v l m (-c) d hS hl hm]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
    resolvent,neg_smul,smul_neg]
  abel

theorem top_balanced (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : ((PhysicalReference.refR s.base l).transpose*Om s.base.physical).det≠0)
    (hRm : ((PhysicalReference.refR s.base m).transpose*Om s.base.physical).det≠0) :
    balanced (c • (-PhysicalReference.refU s.base l)+d • PhysicalReference.refU s.base m) := by
  have hd := donorRefUnit s.base u hδ
  have hu := S_unit s v l m hS hl hm
  rw [← PhysicalReference.resolvent_binding s.base u hd l hRl hl,
    ← PhysicalReference.resolvent_binding s.base u hd m hRm hm,
    top_pencil s v l m c d hS hl hm hd]
  have he : even (L s v) := by
    rw [L,cache_eq]
    exact even_mul (even_Q s.base hd) (even_inv (even_S s v hd) hu)
  have hL : balanced (L s v) :=
    balanced_intertwiner _ _ he hN
      (DonorCompatibility.commute_L s v _ hu (X_commutes s.base u hδ)).symm
  apply balanced_mul _ _ he hL
  exact balanced_donor_pencil s.base.physical u (d-c) (d*l-c*m)

/-- The actual determinant difference in the two-root chart is
precisely the nine-coefficient polynomial used by CubicReduction. -/
theorem chart_expansion (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : ((PhysicalReference.refR s.base l).transpose*Om s.base.physical).det≠0)
    (hRm : ((PhysicalReference.refR s.base m).transpose*Om s.base.physical).det≠0) :
    detDiff (chart s.base l m c d)=CubicReduction.eval (chartCoeff s.base l m) c d := by
  have h0 := detDiff_zero _ (constant_balanced s.base u l m)
  have h4 := detDiff_zero _ (top_balanced s v l m c d u hδ hN hS hl hm hRl hRm)
  unfold detDiff at h0 h4
  unfold chartCoeff
  rw [eval_difference]
  unfold detDiff chart
  simp only [block_add,block_smul]
  rw [det_expand,det_expand]
  simp only [block_add,block_smul] at h4
  linear_combination h0+h4

theorem S_mul_L (s : Source K) (v : Input K) (hS : (S s v).det≠0) :
    S s v*L s v=Q s.base := by
  have hx : Commute (X s.base) (Q s.base) := by
    rw [Q,cache_eq]
    exact (((Commute.refl _).mul_right (Commute.refl _)).sub_right
      (DonorCompatibility.commute_smul _ _ _ (Commute.refl _))).sub_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hc : Commute (Q s.base) (S s v) := by
    rw [S,cache_eq]
    exact (Commute.refl _).add_right
      (DonorCompatibility.commute_smul _ _ _
        ((DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _)).sub_right
          (DonorCompatibility.commute_smul _ _ _ hx.symm)))
  rw [L,cache_eq,← mul_assoc,hc.eq.symm,mul_assoc,inv_right _ hS,mul_one]

theorem cubic_matrix_binding (s : Source K) (v : Input K) (hS : (S s v).det≠0) :
    cubicMatrix s v=S s v*receiving s v 1 := by
  simp only [cubicMatrix,receiving,cache_eq,show (1 : Fin 4)≠0 by decide,
    if_false,if_true,Matrix.mul_add,← mul_assoc,S_mul_L s v hS]

theorem cubic_binding (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0)
    (hS : (S s v).det≠0) :
    cubic s v=(block (S s v) 0).det*detDiff (receiving s v 1) := by
  unfold cubic detDiff
  rw [cubic_matrix_binding s v hS]
  rw [block_mul _ _ (even_S s v (donorRefUnit s.base u hδ)) 0,
    block_mul _ _ (even_S s v (donorRefUnit s.base u hδ)) 1]
  simp only [SmallDet.det4_eq,Matrix.det_mul]
  have hb := balanced_S s v u hδ hN
  unfold balanced at hb
  rw [← hb]
  ring

theorem cubic_zero_implies (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0)
    (hS : (S s v).det≠0) (hc : cubic s v=0) :
    detDiff (receiving s v 1)=0 := by
  have h := congrArg (fun M : M8 => (block M 0).det) (inv_right (S s v) hS)
  rw [block_mul _ _ (even_S s v (donorRefUnit s.base u hδ)) 0,
    block_one,Matrix.det_mul,Matrix.det_one] at h
  have hn : (block (S s v) 0).det≠0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  rw [cubic_binding s v u hδ hN hS] at hc
  exact (mul_eq_zero.mp hc).resolve_left hn

/-- The cubic equation imposed on the actual root-free map supplies
the exact zero required by the coefficient reduction on the moving
two-root chart. No polynomial equality is inferred from the witness. -/
theorem actual_on_chart (s : Source K) (v : Input K) (l m : K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : ((PhysicalReference.refR s.base l).transpose*Om s.base.physical).det≠0)
    (hRm : ((PhysicalReference.refR s.base m).transpose*Om s.base.physical).det≠0)
    (hc : cubic s v=0) :
    CubicReduction.eval (chartCoeff s.base l m) (v.a+v.b*l) (v.a+v.b*m)=0 := by
  have hSf := S_factor s v l m hs hp
  have hSu := S_unit s v l m hSf hl hm
  obtain ⟨h1,h2⟩ := PhysicalReference.receiving_pencils s v l m u hne hs hp
    (donorRefUnit s.base u hδ) hl hm hRl hRm
  have hchart : chart s.base l m (v.a+v.b*l) (v.a+v.b*m)=
      (m-l) • receiving s v 1 := by
    unfold chart chartConstant
    rw [smul_neg]
    calc
      _ = (PhysicalReference.refR s.base m+(v.a+v.b*m) • PhysicalReference.refU s.base m)-
          (PhysicalReference.refR s.base l+(v.a+v.b*l) • PhysicalReference.refU s.base l) := by abel
      _ = _ := by rw [← h1,← h2,sub_smul]; abel
  rw [← chart_expansion s v l m _ _ u hδ hN hSf hl hm hRl hRm,hchart]
  have h0 := cubic_zero_implies s v u hδ hN hSu hc
  unfold detDiff at *
  simp only [block_smul,SmallDet.det4_eq,Matrix.det_smul,Fintype.card_fin] at *
  rw [sub_eq_zero.mp h0,sub_self]

end Brent.Paper2.Nonlinear.Receiving.ActualCubic
