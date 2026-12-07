import Brent.Paper2.Nonlinear.SingularPhysicalSource
import Brent.Paper2.Nonlinear.CubicChartData

/-! Singular physical resolvents have zero original reference directions.
Every nonconstant chart coefficient therefore vanishes, including at
singular reference Gram matrices. The original compatibility statements
are retained without importing adjugate or pure-polarization proofs. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
open PhysicalSource CubicBalance ActualCubic CubicHomogeneousPolarization
open ActualAffineInverse SourceAffineBinding SourceAlternating
open PhysicalReference (refU weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]


theorem reference_direction_factor (b : GraphBase K) (l m c d : K) :
    c • (-refU b l)+d • refU b m=
      ((-c) • inv (Lfull b l)+d • inv (Lfull b m))*weightedZ b := by
  simp only [refU,cache_eq,Lfull,Matrix.add_mul,Matrix.smul_mul,
    neg_smul,smul_neg]

/-- Both original reference directions vanish on the singular resolvent
locus, so their cubic polarization needs no Gram determinant premise. -/
theorem mixed_polarization_zero_of_singular (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (l m c d : K)
    (A : M8 (K:=K)) (g : Fin 2) :
    homogeneous (block A g) (block (c • (-refU b l)+d • refU b m) g)=0 := by
  have hzero : block (0 : M8 (K:=K)) g=0 := rfl
  simp only [SingularPhysicalResolvent.reference_direction_zero b u hd hc hr hQ l,
    SingularPhysicalResolvent.reference_direction_zero b u hd hc hr hQ m,
    neg_zero,smul_zero,add_zero,hzero,homogeneous,coeff_zero_directions]

/-- All nine original nonconstant coefficients vanish, without either
Gram unit, a root equation, or a root-separation premise. -/
theorem chart_coefficients_zero (b : GraphBase K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) (hQ : (Q b).det=0)
    (l m : K) :
    chartCoeff b l m=⟨0,0,0,0,0,0,0,0,0⟩ := by
  have hzero (g : Fin 2) : block (0 : M8 (K:=K)) g=0 := rfl
  simp only [chartCoeff,
    SingularPhysicalResolvent.reference_direction_zero b u hd hc hr hQ l,
    SingularPhysicalResolvent.reference_direction_zero b u hd hc hr hQ m,
    neg_zero,hzero,coeff_zero_directions,difference,sub_self]

/-- Every original two-root direction has zero cubic polarization when Q
is singular. The existing Gram-unit arguments are retained for callers. -/
theorem mixed_polarization_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (l m c d : K)
    (hl : (Lfull b l).det≠0) (hm : (Lfull b m).det≠0)
    (A : M8 (K:=K)) (g : Fin 2) :
    homogeneous (block A g) (block (c • (-refU b l)+d • refU b m) g)=0 :=
  mixed_polarization_zero_of_singular b u hd hc hr hQ l m c d A g

/-- On the singular resolvent locus all four original homogeneous cubic
coefficients vanish. This compatibility statement follows from the
stronger nine-coefficient identity without using its Gram-unit arguments. -/
theorem chart_cubic_coefficients_zero (b : GraphBase K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) (hQ : (Q b).det=0)
    (l m : K) (hl : (Lfull b l).det≠0) (hm : (Lfull b m).det≠0) :
    (chartCoeff b l m).ccc=0 ∧ (chartCoeff b l m).ccd=0 ∧
      (chartCoeff b l m).cdd=0 ∧ (chartCoeff b l m).ddd=0 := by
  rw [chart_coefficients_zero b u hd hc hr hQ l m]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
