import Brent.Paper2.Nonlinear.PhysicalResolventBalance

/-! The original receiving cubic on its two-root reference chart, using
determinant balance from the physical resolvent instead of an odd
intertwiner unit. All source objects and chart coordinates are unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalCubicChart
open PhysicalSource CubicBalance ActualCubic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem chart_expansion (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : SourceAlternating.cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : (ActualAffineInverse.Lfull s.base l).det≠0)
    (hRm : (ActualAffineInverse.Lfull s.base m).det≠0) :
    detDiff (chart s.base l m c d)=CubicReduction.eval (chartCoeff s.base l m) c d := by
  have h0 := detDiff_zero _ (constant_balanced s.base u l m)
  have h4 := detDiff_zero _ (PhysicalResolventBalance.top_balanced
    s v l m c d u hd hc hr hS hl hm hRl hRm)
  unfold detDiff at h0 h4
  unfold chartCoeff
  rw [eval_difference]
  unfold detDiff chart
  simp only [block_add,block_smul]
  rw [det_expand,det_expand]
  simp only [block_add,block_smul] at h4
  linear_combination h0+h4

theorem cubic_binding (s : Source K) (v : Input K) (l m : K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hSf : S s v=shift (X s.base) l*shift (X s.base) m)
    (hS : (S s v).det≠0) :
    cubic s v=(block (S s v) 0).det*detDiff (receiving s v 1) := by
  unfold cubic detDiff
  rw [cubic_matrix_binding s v hS]
  rw [block_mul _ _ (even_S s v hd) 0,block_mul _ _ (even_S s v hd) 1]
  simp only [SmallDet.det4_eq,Matrix.det_mul]
  have hb := PhysicalResolventBalance.S_balanced_of_factor s v u hd l m hSf
  unfold balanced at hb
  rw [← hb]
  ring

theorem cubic_zero_implies (s : Source K) (v : Input K) (l m : K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hSf : S s v=shift (X s.base) l*shift (X s.base) m)
    (hS : (S s v).det≠0) (hc : cubic s v=0) :
    detDiff (receiving s v 1)=0 := by
  rw [cubic_binding s v l m u hd hSf hS] at hc
  exact (mul_eq_zero.mp hc).resolve_left
    (ActualMixedCubic.block_det_ne (S s v) (even_S s v hd) hS 0)

/-- The original cubic equation gives the original chart equation with
an independently supplied donor unit and no intertwiner condition. -/
theorem actual_on_chart (s : Source K) (v : Input K) (l m : K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hg : SourceAlternating.cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : (ActualAffineInverse.Lfull s.base l).det≠0)
    (hRm : (ActualAffineInverse.Lfull s.base m).det≠0)
    (hc : cubic s v=0) :
    CubicReduction.eval (chartCoeff s.base l m) (v.a+v.b*l) (v.a+v.b*m)=0 := by
  have hSf := S_factor s v l m hs hp
  have hSu := S_unit s v l m hSf hl hm
  obtain ⟨h1,h2⟩ := PhysicalReference.receiving_pencils s v l m u hne hs hp
    hd hl hm hRl hRm
  have hchart : chart s.base l m (v.a+v.b*l) (v.a+v.b*m)=
      (m-l) • receiving s v 1 := by
    unfold chart chartConstant
    rw [smul_neg]
    calc
      _ = (PhysicalReference.refR s.base m+(v.a+v.b*m) • PhysicalReference.refU s.base m)-
          (PhysicalReference.refR s.base l+(v.a+v.b*l) • PhysicalReference.refU s.base l) := by abel
      _ = _ := by rw [← h1,← h2,sub_smul]; abel
  rw [← chart_expansion s v l m _ _ u hd hg hr hSf hl hm hRl hRm,hchart]
  have h0 := cubic_zero_implies s v l m u hd hSf hSu hc
  unfold detDiff at *
  simp only [block_smul,SmallDet.det4_eq,Matrix.det_smul,Fintype.card_fin] at *
  rw [sub_eq_zero.mp h0,sub_self]

end Brent.Paper2.Nonlinear.Receiving.PhysicalCubicChart
