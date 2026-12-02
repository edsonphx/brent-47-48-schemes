import Brent.Paper2.Nonlinear.Agent73CubicRulingClosureRemainder
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA

/-! Factor the actual scalar ruling discriminant before expanding the
odd matrix words. This is a characteristic-zero polynomial calculation
in the entries of BN, with no graph-root specialization. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource GraphReflection DonorDivisionBoundary
open RulingDeterminant SourceAlternating ActualDonorCancellation
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem graph_cg_entry (b : GraphBase K) (o : GraphOpen b) :
    cg b.physical*xN b.physical =
      BN b.physical 0 0-BN b.physical 1 1 := by
  have hx := xN_ne b o
  have hd := ActualRulingRatio.cgDen_ne b o
  rw [ActualRulingRatio.cg_binding]
  have hn : xN b.physical = -cgDen b.physical := by
    exact DonorDivisionActualCoefficients.xN_cgDen _
  rw [hn]
  field_simp [hd]
  simp [cgNum,BN,PhysicalSource.L] <;> ring

/-- Keep the graph matrix entries opaque in the discriminant
calculation. This avoids expanding the four physical graph variables
in the square of the boundary scalar. -/
theorem discriminant_identity (A u v t z : K) :
    let h := u+v
    let d := u*v-A*t*t
    let f := 4*d*(z+1)^2-h*h*z*(z+2)
    let l := (z+1)*(f-4*d*(z+1)*(z+2))+z^2*h*h*(z+2)
    let a := f-2*d*(z+1)*(z+2)
    let e := h*z*(z+2)
    let n := 2*(-(a*u+e*d))*(z+1)+z*h*(a+e*v)
    let q := A*(l+f*(z+1))
    t^2*q^2-(u-v)*n*q-A*n^2 = -A*z^2*d*f^2 := by
  dsimp
  ring

/-- Actual discriminant factor. The ratio denominator is the
original RulingDeterminant.ratioDen, not a fitted scalar. -/
theorem physical_discriminant (b : GraphBase K) (o : GraphOpen b) :
    (ratioDen b.physical)^2-
      cg b.physical*ratioNum b.physical*ratioDen b.physical-
      b.A*(ratioNum b.physical)^2 =
      -b.A*b.z^2*dn b.physical*(GraphReflection.F b.physical)^2 := by
  let p := b.physical
  have hcg : cg p*xN p=BN p 0 0-BN p 1 1 := graph_cg_entry b o
  have hh : hn p=BN p 0 0+BN p 1 1 := rfl
  have hd : dn p=BN p 0 0*BN p 1 1-p.A*xN p*xN p := by
    unfold dn det
    rw [BN01_relation]
    rfl
  have he := discriminant_identity p.A (BN p 0 0) (BN p 1 1)
    (xN p) p.z
  dsimp only at he
  change (ratioDen p)^2-cg p*ratioNum p*ratioDen p-p.A*(ratioNum p)^2=
    -p.A*p.z^2*dn p*(GraphReflection.F p)^2
  unfold ratioDen ratioNum
  rw [show cg p*ellN p*(p.A*xN p*(lvN p+GraphReflection.F p*(p.z+1)))=
      (cg p*xN p)*ellN p*(p.A*(lvN p+GraphReflection.F p*(p.z+1))) by ring,
    hcg]
  simp only [ellN,alphaN,betaN,aN,bN,lvN,GraphReflection.F,hh,hd] at *
  linear_combination he

/-- The actual graph scalar denominator has the same units as
the physical c-boundary scalar, once xN and lvN are units. -/
theorem physical_boundary_scalars (b : GraphBase K) (o : GraphOpen b) :
    Ea b=ratioNum b.physical/(xN b.physical*lvN b.physical) ∧
    Ec b= -ratioDen b.physical/(xN b.physical*lvN b.physical) := by
  constructor
  · rw [Ea,boundary_a b o]
    rfl
  · rw [Ec,boundary_b b o]
    change -b.A*(1+(gauge b).lv)/(gauge b).lv=_
    rw [gauge_lv b o]
    unfold ratioDen
    field_simp [xN_ne b o,o.oddScalar,o.refl,o.physical.z1] <;> ring

theorem physical_ratio (b : GraphBase K) (o : GraphOpen b)
    (hdelta : DonorAlgebra.delta b.physical≠0)
    (hm : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hec : Ec b≠0) :
    ratioDen b.physical≠0 ∧
      PhysicalReference.rulingRatio b=ratioNum b.physical/ratioDen b.physical := by
  obtain ⟨ha,hc⟩ := physical_boundary_scalars b o
  have hd : ratioDen b.physical≠0 := by
    intro hz
    apply hec
    rw [hc,hz,neg_zero,zero_div]
  have h := actual_boundary_ratio b o hdelta hm h0
  rw [ha,hc] at h
  refine ⟨hd,?_⟩
  apply (eq_div_iff hd).2
  field_simp [xN_ne b o,o.oddScalar] at h
  linear_combination -h

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
