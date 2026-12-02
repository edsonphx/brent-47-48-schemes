import Brent.Paper2.Nonlinear.Agent102TangentClosureLinear

/-! Agent 66: first-order evaluation in any square-zero extension
and exact Pfaffian clearance of both physical odd linear slots. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure

open PhysicalSource ActualNumerators ActualCrossReduction
open ActualDonorCancellation ActualOddRulingDegree ActualAffineInverse
open ActualCubic SourceAffineBinding Agent87LeftScalar3
open PhysicalReference (refR refJ0 refJ1 weightedZ rulingRatio)

noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]
variable {A : Type*} [CommRing A]

/-- Evaluation at c=a*epsilon, d=b*epsilon in the dual-number
    algebra (indeed in any ring with a square-zero epsilon). -/
theorem square_zero_eval (f : F →+* A) (n : CubicReduction.Coeff F)
    (a b : F) (e : A) (he : e*e=0) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) (f a*e) (f b*e) =
      f (n.c*a+n.d*b)*e := by
  have hc : (f a*e)^2=0 := by
    calc
      _ = (f a*f a)*(e*e) := by ring
      _ = 0 := by rw [he,mul_zero]
  have hd : (f b*e)^2=0 := by
    calc
      _ = (f b*f b)*(e*e) := by ring
      _ = 0 := by rw [he,mul_zero]
  have hcd : (f a*e)*(f b*e)=0 := by
    calc
      _ = (f a*f b)*(e*e) := by ring
      _ = 0 := by rw [he,mul_zero]
  have hc3 : (f a*e)^3=0 := by rw [show (3:Nat)=2+1 by decide,pow_succ,hc,zero_mul]
  have hd3 : (f b*e)^3=0 := by rw [show (3:Nat)=2+1 by decide,pow_succ,hd,zero_mul]
  unfold CubicReduction.eval CubicReduction.mapCoeff
  simp only [hc,hd,hc3,hd3,mul_zero,zero_mul,add_zero,map_add,map_mul]
  have hm : f n.cd*(f a*e)*(f b*e)=0 := by rw [mul_assoc,hcd,mul_zero]
  rw [hm]
  ring

/-- The actual determinant cubic, not a replacement curve, vanishes
    on the explicit first-order ruling direction. -/
theorem cubic_square_zero {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (hd : (D b.physical 1).det ≠ 0)
    (hc : SourceAlternating.cgDen b.physical ≠ 0)
    (hq : (chartCoeff b l m).ccd ≠ 0)
    (f : F →+* A) (e : A) (he : e*e=0) :
    CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m))
      (f (pg b l*rulingD (rulingRatio b) m)*e)
      (f (pg b m*rulingD (rulingRatio b) l)*e)=0 := by
  rw [square_zero_eval f _ _ _ e he,
    physical_cubic_tangent o hR hO hd hc hq,map_zero,zero_mul]

theorem bracket_middle_smul (a : F) (J U V : M8 (K:=F)) :
    bracket (a • J) U V = a • bracket J U V := by
  simp only [bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem polar_middle_smul (a : F) (J : M8 (K:=F)) (U V : Fin 2 → M8 (K:=F)) :
    polar (a • J) U V = a • polar J U V := by
  simp only [polar,bracket_middle_smul,smul_add]

/-- Both raw odd slopes after clearing the Pfaffian denominator.
    The derivative of the affine inverse is present in the c-slot. -/
theorem physical_linear_pfaffian {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (hd : (D b.physical 1).det ≠ 0)
    (hc : SourceAlternating.cgDen b.physical ≠ 0)
    (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    let U := receiverPart s
    let P := padj (Gfull b l)*Lfull b l
    let Z := padj (weightedZ b)*Lfull b l
    pg b l*n.c = (bracket Z (U 0) (U 1) +
      polar P U (donorPart s v (mixLeft s l m))) i j ∧
    pg b l*n.d = (polar P U (donorPart s v (mixRight s l m))) i j := by
  dsimp only
  have h0 := full_J0 b o.graph.physical l o.refL
  have h1 := full_J1 b o.graph.physical l hd hc o.r o.refL o.gramL
  have h := physical_linear_donor o hR hO i j
  dsimp only at h
  rw [← h0,← h1,bracket_middle_smul,polar_middle_smul,polar_middle_smul,
    ← smul_add]
  simpa only [Matrix.smul_apply,smul_eq_mul,h.1,h.2]

end
end Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure
