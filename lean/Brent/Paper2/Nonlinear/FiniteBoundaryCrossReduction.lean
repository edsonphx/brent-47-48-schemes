import Brent.Paper2.Nonlinear.OddBoundaryLeadingCross

namespace Brent.Paper2.Nonlinear.Receiving.FiniteBoundaryCrossReduction
open PhysicalSource ActualNumerators ActualOddInfinity
open PhysicalReference (refU refR refJ1)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cross_top_zero (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical ≠ 0)
    (hS : (S s v).det ≠ 0) (l m c d : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0)
    (hc : cgDen s.base.physical ≠ 0) (hr : s.base.r ≠ 0)
    (hR : (refR s.base l).det ≠ 0)
    (hLl : (ActualAffineInverse.Lfull s.base l).det ≠ 0)
    (hLm : ((refR s.base m).transpose * Om s.base.physical).det ≠ 0)
    (hQ : (Q s.base).det ≠ 0)
    (hl : (shift (X s.base) l).det ≠ 0)
    (hm : (shift (X s.base) m).det ≠ 0)
    (hq : combined s l m c d 0 = 0) (i j : Fin 8) :
    top (crossCoeff s v l m h i j) c d=0 := by
  unfold crossCoeff
  rw [← comm_top]
  have hE : lin (evenAffine s.base m true) c d=d • refU s.base m := by
    simp [lin,evenAffine]
  have hJ : lin (inverseAffine s.base l false) c d=c • refJ1 s.base l := by
    simp [lin,inverseAffine]
  have hN : lin (oddAffine s v l m h) c d=leading s v l m c d h := rfl
  rw [hE,hJ,hN]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [OddBoundaryLeadingCross.cross_leading s v u hδ hS l m c d h hd hc hr hR hLl hLm hQ hl hm hq]
  rw [mul_comm d c,sub_self,Matrix.zero_apply]

theorem mixed_ratio (n : CubicReduction.Coeff K) (a b : K)
    (ha : a≠0) (hb : b≠0) (hc : n.ccc=0) (hd : n.ddd=0)
    (ht : top n b (-a)=0) : n.ccd*b=n.cdd*a := by
  have hz : (-a*b)*(n.ccd*b-n.cdd*a)=0 := by
    unfold top at ht
    rw [hc,hd,zero_mul,zero_mul,zero_add,add_zero] at ht
    linear_combination ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr ha) hb))

theorem cross_mixed_ratio (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical ≠ 0)
    (hS : (S s v).det ≠ 0) (l m : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0)
    (hc : cgDen s.base.physical ≠ 0) (hr : s.base.r ≠ 0)
    (hR : (refR s.base l).det ≠ 0)
    (hLl : (ActualAffineInverse.Lfull s.base l).det ≠ 0)
    (hLm : ((refR s.base m).transpose * Om s.base.physical).det ≠ 0)
    (hQ : (Q s.base).det ≠ 0)
    (hl : (shift (X s.base) l).det ≠ 0)
    (hm : (shift (X s.base) m).det ≠ 0)
    (ha : mixLeft s l m 0≠0) (hb : mixRight s l m 0≠0)
    (i j : Fin 8) :
    (crossCoeff s v l m h i j).ccd*mixRight s l m 0=
      (crossCoeff s v l m h i j).cdd*mixLeft s l m 0 := by
  obtain ⟨h0,h1⟩ := OddBoundaryLeadingCross.cross_pure s v l m h i j
  exact mixed_ratio _ _ _ ha hb h0 h1
    (cross_top_zero s v u hδ hS l m _ _ h hd hc hr hR hLl hLm hQ hl hm
      (infinity_direction s l m) i j)

/-- The two mix factors have the exact source numerators below.
No modular nonvanishing is promoted to generic nonvanishing. -/
theorem mix_units (s : Source K) (l m : K) (hne : l≠m)
    (j : Fin 4) :
    let p := mixing s.base (gauge s.base) s.eta
    (mixLeft s l m j≠0 ↔ m*p 0 j+m^2*p 1 j-p 2 j≠0) ∧
    (mixRight s l m j≠0 ↔ -l*p 0 j-l^2*p 1 j+p 2 j≠0) := by
  dsimp only
  constructor <;> unfold mixLeft mixRight <;>
    simp [div_ne_zero_iff,sub_ne_zero.mpr hne.symm]

theorem five_reduced (n q : CubicReduction.Coeff K) (a b : K)
    (ha : a≠0) (hq : q.ccd≠0)
    (hn0 : n.ccc=0) (hn1 : n.ddd=0)
    (hq0 : q.ccc=0) (hq1 : q.ddd=0)
    (hn : n.ccd*b=n.cdd*a) (hr : q.ccd*b=q.cdd*a) :
    let r := CubicReduction.reduce n q
    r.ccc=0 ∧ r.ccd=0 ∧ r.cdd=0 ∧ r.ddd=0 := by
  have he : n.cdd-(n.ccd/q.ccd)*q.cdd=0 := by
    apply (mul_left_cancel₀ ha)
    calc
      a*(n.cdd-(n.ccd/q.ccd)*q.cdd) =
          n.ccd*b-(n.ccd/q.ccd)*(q.ccd*b) := by
        linear_combination -hn+(n.ccd/q.ccd)*hr
      _ = 0 := by rw [← mul_assoc,div_mul_cancel₀ _ hq,sub_self]
      _ = a*0 := by rw [mul_zero]
  exact ⟨by simp [CubicReduction.reduce,CubicReduction.subtractMultiple,hn0,hq0],
    CubicReduction.leading_zero n q hq,he,
    by simp [CubicReduction.reduce,CubicReduction.subtractMultiple,hn1,hq1]⟩

theorem five_eval (n q : CubicReduction.Coeff K) (a b c d : K)
    (ha : a≠0) (hq : q.ccd≠0)
    (hn0 : n.ccc=0) (hn1 : n.ddd=0)
    (hq0 : q.ccc=0) (hq1 : q.ddd=0)
    (hn : n.ccd*b=n.cdd*a) (hr : q.ccd*b=q.cdd*a)
    (hz : CubicReduction.eval q c d=0) :
    let r := CubicReduction.reduce n q
    CubicReduction.eval n c d=r.c*c+r.d*d+r.cc*c^2+r.cd*c*d+r.dd*d^2 := by
  obtain ⟨h0,h1,h2,h3⟩ := five_reduced n q a b ha hq hn0 hn1 hq0 hq1 hn hr
  rw [CubicReduction.eval_reduce n q c d hz]
  simp [CubicReduction.eval,h0,h1,h2,h3]

end Brent.Paper2.Nonlinear.Receiving.FiniteBoundaryCrossReduction
