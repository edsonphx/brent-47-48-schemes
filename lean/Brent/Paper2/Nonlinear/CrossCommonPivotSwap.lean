import Brent.Paper2.Nonlinear.ActualGenericCrossClosure

/-! The two eliminated pure axes really are the same mathematical
obligation in opposite ordered-root charts. A swap changes the
selected mixed cubic pivot, so this requires an exact comparison
of the subtraction scalars, not merely a permutation of monomials. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossCommonPivotSwap
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open CubicReduction
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Determination of all nine coefficients of the bivariate cubic.
These evaluations are consequences of a universal characteristic-zero
identity, not a finite-field vanishing test. -/
theorem eval_injective {a b : Coeff K}
    (h : ∀ c d : K,eval a c d=eval b c d) : a=b := by
  have hp := h 1 0
  have hm := h (-1) 0
  have h2 := h 2 0
  have kp := h 0 1
  have km := h 0 (-1)
  have k2 := h 0 2
  norm_num [eval] at hp hm h2 kp km k2
  have c : a.c=b.c := by linear_combination hp-hm/3-h2/6
  have cc : a.cc=b.cc := by linear_combination (hp+hm)/2
  have ccc : a.ccc=b.ccc := by linear_combination (h2-3*hp-hm)/6
  have d : a.d=b.d := by linear_combination kp-km/3-k2/6
  have dd : a.dd=b.dd := by linear_combination (kp+km)/2
  have ddd : a.ddd=b.ddd := by linear_combination (k2-3*kp-km)/6
  have h11 := h 1 1
  have hm1 := h (-1) 1
  have h1m := h 1 (-1)
  norm_num [eval,c,cc,ccc,d,dd,ddd] at h11 hm1 h1m
  have cd : a.cd=b.cd := by linear_combination -(hm1+h1m)/2
  have ccd : a.ccd=b.ccd := by linear_combination (h11+hm1)/2
  have cdd : a.cdd=b.cdd := by linear_combination (h11+h1m)/2
  cases a
  cases b
  simp_all

theorem chart_swap_neg (b : GraphBase K) (l m c d : K) :
    chart b m l c d= -chart b l m d c := by
  simp only [chart,chartConstant,smul_neg]
  abel

theorem detDiff_neg (A : M8 (K:=K)) : detDiff (-A)=detDiff A := by
  unfold detDiff
  rw [show -A=(-1:K) • A by simp]
  simp only [CubicBalance.block_smul,SmallDet.det4_eq,Matrix.det_smul,Fintype.card_fin]
  norm_num

/-- The actual determinant cubic is invariant under changing the
root order together with the coordinate order. -/
theorem chartCoeff_swap {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    chartCoeff b m l=RightChartNumeratorTransport.swapCoeff (chartCoeff b l m) := by
  apply eval_injective
  intro c d
  rw [RightChartNumeratorTransport.swap_eval]
  have hL := chart_expansion (EtaArchive.actualSource b) v l m d c
    o.graph.physical o.donor o.intertwiner
    (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod)
    o.shiftL o.shiftR o.gramL o.gramR
  have hR := chart_expansion (EtaArchive.actualSource b) v m l c d
    o.graph.physical o.donor o.intertwiner
    (S_factor (EtaArchive.actualSource b) v m l o.swapped.sum o.swapped.prod)
    o.shiftR o.shiftL o.gramR o.gramL
  rw [← hR,chart_swap_neg,detDiff_neg,hL]

theorem swap_involutive (q : Coeff K) :
    RightChartNumeratorTransport.swapCoeff (RightChartNumeratorTransport.swapCoeff q)=q := by
  cases q
  rfl

/-- The mixed cubic proportionality makes either mixed coefficient
a valid pivot, with exactly the same subtraction multiplier. -/
theorem reduce_swap (n q : Coeff K) (h0 : q.ccd≠0) (h1 : q.cdd≠0)
    (h : n.ccd*q.cdd=n.cdd*q.ccd) :
    reduce (RightChartNumeratorTransport.swapCoeff n) (RightChartNumeratorTransport.swapCoeff q)=
      RightChartNumeratorTransport.swapCoeff (reduce n q) := by
  have he : n.cdd/q.cdd=n.ccd/q.ccd :=
    (div_eq_div_iff h1 h0).mpr h.symm
  simp [reduce,subtractMultiple,RightChartNumeratorTransport.swapCoeff,he]

theorem cdd_unit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : (chartCoeff b l m).ccd≠0) :
    (chartCoeff b l m).cdd≠0 := by
  intro hz
  have hc := (cubic_coeffs o).2.2
  rw [hz,zero_mul] at hc
  exact (mul_ne_zero h (mix_nonzero o).2) hc

theorem same_multiplier {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) (i j : Fin 8) :
    let n := crossCoeff (EtaArchive.actualSource b) v l m h i j
    let q := chartCoeff b l m
    n.ccd*q.cdd=n.cdd*q.ccd := by
  dsimp only
  have hn := cross_ratio o h i j
  have hq := (cubic_coeffs o).2.2
  apply mul_left_cancel₀ (mix_nonzero o).1
  linear_combination (chartCoeff b l m).ccd*hn-
    (crossCoeff (EtaArchive.actualSource b) v l m h i j).ccd*hq

theorem rightReduced_swap {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (h : Fin 2) (i j : Fin 8) :
    rightReduced b v l m h i j=
      RightChartNumeratorTransport.swapCoeff (leftReduced b v m l h i j) := by
  have hs := chartCoeff_swap o.swapped
  have hq : (chartCoeff b m l).ccd≠0 := by
    rw [chartCoeff_swap o]
    exact cdd_unit o hp
  have hq' : (chartCoeff b m l).cdd≠0 := by
    rw [chartCoeff_swap o]
    exact hp
  unfold rightReduced leftReduced
  rw [RightChartNumeratorTransport.rightCross_swap _ _ _ _ o.distinct,hs]
  exact reduce_swap _ _ hq hq' (same_multiplier o.swapped h i j)

/-- Exact equality of the omitted axes, even though the original
right remainder used the original common c²d pivot. -/
theorem right_axis_is_swapped_left {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0) (h : Fin 2) :
    rightMatrix b v l m h 1=leftMatrix b v m l h 0 := by
  ext i j
  change fiveVector (rightReduced b v l m h i j) 1=
    fiveVector (leftReduced b v m l h i j) 0
  rw [rightReduced_swap o hp h i j]
  rfl

end Brent.Paper2.Nonlinear.Receiving.CrossCommonPivotSwap
