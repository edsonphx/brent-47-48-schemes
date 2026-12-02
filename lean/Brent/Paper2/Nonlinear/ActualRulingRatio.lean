import Brent.Paper2.Nonlinear.DonorReferenceAlgebra
import Brent.Paper2.Nonlinear.RulingDeterminant
import Brent.Paper2.Nonlinear.CubicBalance

/-! Actual full-field binding of the graph-only ruling direction.
The quartic remainder is taken from Receiving.X, and the direction
is precisely Receiving.ruling, not a newly chosen proportional pair. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualRulingRatio
open scoped BigOperators
open PhysicalSource SourceAlternating
open CubicBalance ActualAffineInverse
open GraphReflection DonorDivisionBoundary RulingGraphNumerator RulingDeterminant
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cg_binding (p : Base K) : cg p=cgNum p/cgDen p := rfl

theorem cgDen_ne (b : GraphBase K) (u : GraphOpen b) : cgDen b.physical≠0 := by
  simp [cgDen,u.physical.w,u.minus,u.Tp,u.physical.wz,u.physical.z2]

/-- The normalization of the actual four-dimensional donor pencil
does not change the characteristic polynomial except for its
reference determinant. -/
theorem coeffP_actual (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (i : Fin 5) :
    coeffP b.physical i=DonorAlgebra.delta b.physical*
      SmallDet.coeff (-block (X b) 0) i.val := by
  let p := b.physical
  let A := donor p 0
  let B := donor p 1
  let E := block (X b) 0
  let L := Matrix.diagonal (DonorPolynomial.rowScale p)
  let R := Matrix.diagonal (DonorPolynomial.colScale p)
  let d := (DonorPolynomial.denominator p)⁻¹
  let t := d^4*L.det*R.det
  have hd := donorRefUnit b u hδ
  have hx : E*B=A := by
    have h := congrArg (fun M : M8 => block M 0)
      (Brent.Paper2.Nonlinear.Receiving.donor_zero b hd)
    rw [block_mul _ _ (even_X b hd),
      (block_donor p 1 (by decide)).1,(block_donor p 0 (by decide)).1] at h
    exact h
  have hA : A=d • (L*DonorPolynomial.P p 0*R) :=
    SourceEvenDet.donor_factor p u 0
  have hB : B=d • (L*DonorPolynomial.P p 1*R) :=
    SourceEvenDet.donor_factor p u 1
  have ht : t≠0 := by
    unfold t d L R
    simp [Matrix.det_diagonal,Finset.prod_ne_zero_iff,
      DonorPolynomial.denominator_ne p u,DonorPolynomial.rowScale_ne p u,
      DonorPolynomial.colScale_ne p u]
  have hBd : B.det=t*DonorAlgebra.delta p := by
    rw [hB,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Fintype.card_fin]
    unfold t DonorAlgebra.delta
    ring
  let F : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
    A.map (Polynomial.C : K →+* Polynomial K)+
      (Polynomial.X : Polynomial K) • B.map (Polynomial.C : K →+* Polynomial K)
  have hF1 : F=Polynomial.C d •
      (L.map Polynomial.C*
        ((DonorPolynomial.P p 0).map Polynomial.C+
          Polynomial.X • (DonorPolynomial.P p 1).map Polynomial.C)*
        R.map Polynomial.C) := by
    unfold F
    rw [hA,hB]
    simp only [Matrix.map_smul,Matrix.map_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    module
  have hcm : (-E).charmatrix=Polynomial.X •
      (1 : Matrix (Fin 4) (Fin 4) (Polynomial K))+E.map Polynomial.C := by
    ext i j
    by_cases hij : i=j <;>
      simp [Matrix.charmatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hij]
  have hF2 : F=(-E).charmatrix*B.map Polynomial.C := by
    rw [hcm,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,← Matrix.map_mul,hx]
    unfold F
    abel
  have h1 : F.det=Polynomial.C t*polynomialP p := by
    rw [hF1,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Fintype.card_fin,
      ← RingHom.mapMatrix_apply,← RingHom.map_det,
      ← RingHom.mapMatrix_apply,← RingHom.map_det]
    unfold polynomialP t
    rw [SmallDet.det4_eq]
    simp only [map_mul,map_pow]
    ring
  have h2 : F.det=(-E).charpoly*Polynomial.C (B.det) := by
    rw [hF2,Matrix.det_mul,← RingHom.mapMatrix_apply,← RingHom.map_det]
    rfl
  have hp : polynomialP p=Polynomial.C (DonorAlgebra.delta p)*(-E).charpoly := by
    apply mul_left_cancel₀ (show Polynomial.C t≠0 from by simp [ht])
    rw [← h1,h2,hBd,map_mul]
    ring
  have hc := congrArg (fun q : Polynomial K => q.coeff i.val) hp
  rw [polynomialP_coeff,Polynomial.coeff_C_mul] at hc
  rw [SmallDet.coeff_eq]
  exact hc

theorem remainder_actual0 (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hc : cgDen b.physical≠0) :
    remainder0 b.physical=
      (cgDen b.physical)^3*DonorAlgebra.delta b.physical*quarticRemainder b 0 := by
  unfold remainder0 quarticRemainder
  simp only [coeffP_actual b u hδ,Fin.sum_univ_succ,powers,Fin.val_zero,
    Fin.val_succ,if_pos rfl,cg_binding]
  field_simp [hc]
  ring

theorem remainder_actual1 (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hc : cgDen b.physical≠0) :
    remainder1 b.physical=
      (cgDen b.physical)^3*DonorAlgebra.delta b.physical*quarticRemainder b 1 := by
  unfold remainder1 quarticRemainder
  simp only [coeffP_actual b u hδ,Fin.sum_univ_succ,powers,Fin.val_zero,
    Fin.val_succ,show (1 : Fin 2)≠0 by decide,if_false,cg_binding]
  field_simp [hc]
  ring

def rulingMatrix (b : GraphBase K) : M2 (K:=K) :=
  let t := (gauge b).tg 1 1
  let e := -(gauge b).tg 1 0
  !![t,b.A*e;e,t-cg b.physical*e]

theorem ruling_vector (b : GraphBase K) (h : (rulingMatrix b).det≠0) :
    (rulingMatrix b).mulVec (ruling b (gauge b))=quarticRemainder b := by
  change (rulingMatrix b).mulVec
    ((inv (rulingMatrix b)).mulVec (quarticRemainder b))=_
  rw [← Matrix.mulVec_mulVec,inv_right _ h,Matrix.one_mulVec]

theorem boundary_weighted (b : GraphBase K) (u : GraphOpen b) (a c : K)
    (h : ratioDen b.physical*c=ratioNum b.physical*a) :
    boundaryRow b (gauge b) 0 0*a+boundaryRow b (gauge b) 2 0*c=0 := by
  rw [boundary_a b u,boundary_b b u,gauge_lv b u]
  simp only [Matrix.cons_val_zero]
  have hx := xN_ne b u
  unfold ratioDen ratioNum at h
  field_simp [hx,u.oddScalar,u.refl,u.physical.z1]
  linear_combination -h

/-- Actual graph scalar relation Ea*p0 + Ec*p1=0.
Only the ordinary invertibility of the defining ruling matrix and
the original donor reference are needed. -/
theorem boundary_ruling (b : GraphBase K) (u : GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hM : (rulingMatrix b).det≠0) :
    boundaryRow b (gauge b) 0 0*ruling b (gauge b) 0+
      boundaryRow b (gauge b) 2 0*ruling b (gauge b) 1=0 := by
  let p := b.physical
  let a := ruling b (gauge b) 0
  let c := ruling b (gauge b) 1
  let n := ratioNum p
  let d := ratioDen p
  let t := (gauge b).tg 1 1
  let e := -(gauge b).tg 1 0
  let m := -(b.z+2)/tgDen p
  have hc := cgDen_ne b u
  have hh := actual_pencil_remainder p
  rw [remainder_actual0 b u.physical hδ hc,
    remainder_actual1 b u.physical hδ hc] at hh
  have hr : quarticRemainder b 0*v1 p=quarticRemainder b 1*v0 p := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hc) hδ)
    simpa only [mul_assoc] using hh
  have hv := ruling_vector b hM
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  change t*a+b.A*e*c=quarticRemainder b 0 at h0
  change e*a+(t-cg p*e)*c=quarticRemainder b 1 at h1
  have ht : t=m*RulingGraphNumerator.b0 p := (row_formula b u).1
  have he : e=m*RulingGraphNumerator.b1 p := (row_formula b u).2
  have hV0 : m*v0 p=cgDen p*(t*d+b.A*e*n) := by
    unfold v0 d n
    rw [ht,he]
    ring
  have hV1 : m*v1 p=cgDen p*(e*d+(t-cg p*e)*n) := by
    unfold v1 d n
    rw [ht,he,cg_binding]
    field_simp [hc]
    ring
  have hs := congrArg (fun x : K => m*x) hr
  have hs' : quarticRemainder b 0*(m*v1 p)=
      quarticRemainder b 1*(m*v0 p) := by
    simpa only [mul_left_comm] using hs
  rw [hV1,hV0,← h0,← h1] at hs'
  have hz : (t*a+b.A*e*c)*(e*d+(t-cg p*e)*n)=
      (e*a+(t-cg p*e)*c)*(t*d+b.A*e*n) := by
    apply mul_left_cancel₀ hc
    linear_combination hs'
  have hm : t*(t-cg p*e)-b.A*e*e≠0 := by
    rw [Matrix.det_fin_two] at hM
    simpa [rulingMatrix,t,e] using hM
  have hp : d*c=n*a := by
    apply mul_left_cancel₀ hm
    linear_combination -hz
  exact boundary_weighted b u a c hp

end Brent.Paper2.Nonlinear.Receiving.ActualRulingRatio
