import Brent.Paper2.Nonlinear.Agent89LeftScalar6Off

/-! Exact graph discriminant factorization for the physical ruling
prefactor. The calculation keeps the three entries of BN independent;
no evaluation or modular vanishing is used. -/
namespace Brent.Paper2.Nonlinear.Agent89LeftScalar6Off
open PhysicalSource Receiving
open Receiving.GraphReflection Receiving.DonorDivisionBoundary
open Receiving.RulingDeterminant Receiving.ActualDonorCancellation
open Receiving.ActualCrossReduction
open PhysicalReference (rulingRatio)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

section General
variable {L : Type*} [CommRing L]

theorem discriminant_identity (A u v x z : L) :
    let h := u+v
    let d := u*v-A*x^2
    let f := 4*d*(z+1)^2-h*h*z*(z+2)
    let a := f-2*d*(z+1)*(z+2)
    let b := h*z*(z+2)
    let alpha := -(a*u+b*d)
    let beta := a+b*v
    let E := 2*alpha*(z+1)+z*h*beta
    let lv := (z+1)*(f-4*d*(z+1)*(z+2))+z^2*h*h*(z+2)
    let D := A*x*(lv+f*(z+1))
    A*E^2*x+E*D*(u-v)-D^2*x=A*x*z^2*d*f^2 := by
  dsimp only
  ring

end General

section Physical
variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]

theorem physical_discriminant (b : Base L) :
    b.A*(ratioNum b)^2*xN b+
      ratioNum b*ratioDen b*(BN b 0 0-BN b 1 1)-
      (ratioDen b)^2*xN b =
      b.A*xN b*b.z^2*dn b*(GraphReflection.F b)^2 := by
  have hd : dn b=BN b 0 0*BN b 1 1-b.A*(xN b)^2 := by
    unfold dn Receiving.det
    rw [BN01_relation]
    change BN b 0 0*BN b 1 1-b.A*xN b*xN b=_
    ring
  have ht : hn b=BN b 0 0+BN b 1 1 := rfl
  simpa only [ratioNum,ratioDen,ellN,alphaN,betaN,aN,bN,lvN,
    GraphReflection.F,hd,ht] using
      (discriminant_identity b.A (BN b 0 0) (BN b 1 1) (xN b) b.z)

theorem graph_difference (b : GraphBase L) (o : GraphOpen b) :
    xN b.physical*cg b.physical=BN b.physical 0 0-BN b.physical 1 1 := by
  have h : BN b.physical 0 0-BN b.physical 1 1=
      -SourceAlternating.cgNum b.physical := by
    simp [BN,SourceAlternating.cgNum,PhysicalSource.L] <;> ring
  rw [h,Receiving.DonorDivisionActualCoefficients.xN_cgDen,
    ActualRulingRatio.cg_binding]
  field_simp [ActualRulingRatio.cgDen_ne b o] <;> ring

theorem Ea_cleared (b : GraphBase L) (u : GraphOpen b) :
    Ea b=ratioNum b.physical/(xN b.physical*lvN b.physical) := by
  unfold Ea
  rw [boundary_a b u]
  rfl

theorem Ec_cleared (b : GraphBase L) (u : GraphOpen b) :
    Ec b= -(ratioDen b.physical)/(xN b.physical*lvN b.physical) := by
  unfold Ec
  rw [boundary_b b u,gauge_lv b u]
  simp only [Matrix.cons_val_zero]
  unfold ratioDen
  field_simp [xN_ne b u,u.oddScalar,u.refl,u.physical.z1] <;> ring

theorem ratio_binding {b : GraphBase L} {v : Input L} {l m : L}
    (o : OpenChart b v l m) :
    rulingRatio b*ratioDen b.physical=ratioNum b.physical := by
  have h := actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  rw [Ea_cleared b o.graph,Ec_cleared b o.graph] at h
  field_simp [xN_ne b o.graph,o.graph.oddScalar] at h
  linear_combination -h

theorem ratioDen_ne {b : GraphBase L} {v : Input L} {l m : L}
    (o : OpenChart b v l m) : ratioDen b.physical≠0 := by
  intro h
  apply o.ec
  rw [Ec_cleared b o.graph,h,neg_zero,zero_div]

/-- Actual Mobius prefactor without expanding the graph ruling
matrix inverse. -/
theorem mobius_square {b : GraphBase L} {v : Input L} {l m : L}
    (o : OpenChart b v l m) :
    (ratioDen b.physical)^2 *
      (rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1)=
      b.A*b.z^2*dn b.physical*(GraphReflection.F b.physical)^2 := by
  have h := physical_discriminant b.physical
  rw [← ratio_binding o,← graph_difference b o.graph] at h
  apply mul_left_cancel₀ (xN_ne b o.graph)
  linear_combination h

theorem receiver_prefactor {b : GraphBase L} {v : Input L} {l m : L}
    (o : OpenChart b v l m) :
    (rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1)*Ec b=
      -(b.A*b.z^2*dn b.physical*(GraphReflection.F b.physical)^2)/
        (ratioDen b.physical*xN b.physical*lvN b.physical) := by
  rw [Ec_cleared b o.graph,← mobius_square o]
  field_simp [ratioDen_ne o,xN_ne b o.graph,o.graph.oddScalar] <;> ring

end Physical
end
end Brent.Paper2.Nonlinear.Agent89LeftScalar6Off
