import Brent.Paper2.Nonlinear.DonorDivisionActualCoefficients

/-! Undo the actual common diagonal donor gauge. Only a four-by-four
reference inverse is used; the reduced Pfaffian numerator is reused
without expanding any rational matrix entries. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionDescent
open PhysicalSource SourceAlternating SourceAffineBinding
open DonorDivisionWords DonorDivisionPolynomial DonorDivisionActualCoefficients
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rawMix (p : Base K) (M : M2 (K:=K)) (h : Fin 2) : M4 (K:=K) :=
  M h 0 • donor p 2+M h 1 • donor p 3

def weightedMix (p : Base K) (Ba Bc : M2 (K:=K)) (h : Fin 2) : M4 (K:=K) :=
  ((p0 p).transpose*rd p)*mix p Ba h+
  ((p1 p).transpose*rd p)*mix p Bc h

theorem raw_mix_binding (p : Base K) (u : UnitOpen p) (M : M2) (h : Fin 2) :
    rawMix p M h=(donDen p)⁻¹ • (don p*mix p M h*col p) := by
  unfold rawMix mix
  rw [SourceEvenDet.donor_factor p u 2,SourceEvenDet.donor_factor p u 3]
  change _ = (DonorPolynomial.denominator p)⁻¹ • _
  simp only [don,col,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,smul_add]
  module

theorem raw_cross_mix (p : Base K) (u : UnitOpen p)
    (M : M2) (h i : Fin 2) :
    gram (receiver p (Fin.castLE (by decide : 2≤4) i)) (omega p) (rawMix p M h)=
      (rdFactor p/(recDen p*donDen p)) •
        (col p*((if i=0 then p0 p else p1 p).transpose*rd p*mix p M h)*col p) := by
  have hl (a o X Y : M4) (c d : K) :
      gram a o (c • X+d • Y)=c • gram a o X+d • gram a o Y := by
    simp [gram,Matrix.mul_add,Matrix.mul_smul]
  rw [rawMix,hl,raw_cross p u 2 i,raw_cross p u 3 i]
  simp only [gram,mix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,smul_add]
  module

def colInverse (p : Base K) : M4 (K:=K) :=
  Matrix.diagonal (fun i => (DonorPolynomial.colScale p i)⁻¹)

theorem col_right (p : Base K) (u : UnitOpen p) :
    col p*colInverse p=1 := by
  rw [col,colInverse,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,DonorPolynomial.colScale_ne p u]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

theorem normalized_left (p : Base K) (u : UnitOpen p)
    (B : M4) (hB : B*donor p 1=1) :
    col p*B*don p*DonorPolynomial.P p 1=donDen p • (1 : M4) := by
  have hD : don p*DonorPolynomial.P p 1*col p=donDen p • donor p 1 := by
    rw [SourceEvenDet.donor_factor p u 1]
    simp only [donDen,don,col,smul_smul]
    rw [mul_inv_cancel₀ (DonorPolynomial.denominator_ne p u),one_smul]
  calc
    _ = (col p*B*(don p*DonorPolynomial.P p 1*col p))*colInverse p := by
      rw [show (col p*B*(don p*DonorPolynomial.P p 1*col p))*colInverse p=
        (col p*B*don p*DonorPolynomial.P p 1)*(col p*colInverse p) by noncomm_ring,
        col_right p u,mul_one]
    _ = _ := by
      rw [hD,Matrix.mul_smul,mul_assoc (col p) B,hB,mul_one,
        Matrix.smul_mul,col_right p u]

theorem raw_weighted_division (p : Base K) (u : UnitOpen p)
    (hr : p.r≠0) (hc : cgDen p≠0)
    (B : M4) (hB : B*donor p 1=1) (Ba Bc E : M2) (h : Fin 2)
    (cert : cgDen p • ((DonorPolynomial.P p 1*tinyAdj p)*weightedMix p Ba Bc h)=
      (zScale p*pf (tiny p)) • mix p E h) :
    rawZ p*B*rawMix p E h=
      gram (receiver p 0) (omega p) (rawMix p Ba h)+
      gram (receiver p 1) (omega p) (rawMix p Bc h) := by
  let U:=weightedMix p Ba Bc h
  let V:=mix p E h
  let N:=col p*B*don p
  have hN : N*DonorPolynomial.P p 1=donDen p • (1 : M4) :=
    normalized_left p u B hB
  have hp : pf (tiny p)≠0 := by
    rw [tiny_pf_factor]
    simp [srUnit,u.A,u.T,hr,u.sr,u.sr1]
  have hraw : (donDen p*cgDen p*pf (tiny p)) • U=
      (zScale p*pf (tiny p)) • (tiny p*(N*V)) := by
    calc
      _ = tiny p*(N*(cgDen p • ((DonorPolynomial.P p 1*tinyAdj p)*U))) := by
        simp only [Matrix.mul_smul]
        rw [show N*((DonorPolynomial.P p 1*tinyAdj p)*U)=
          (N*DonorPolynomial.P p 1)*(tinyAdj p*U) by noncomm_ring,
          hN,Matrix.smul_mul,one_mul,Matrix.mul_smul,
          ← mul_assoc (tiny p),tiny_inverse_numerator_right,Matrix.smul_mul,one_mul]
        simp only [smul_smul]
        module
      _ = _ := by
        change tiny p*(N*(cgDen p • ((DonorPolynomial.P p 1*tinyAdj p)*weightedMix p Ba Bc h)))=_
        rw [cert]
        simp only [Matrix.mul_smul]
        rfl
  have hs : (donDen p*cgDen p) • U=zScale p • (tiny p*(N*V)) := by
    ext i j
    have hh:=congrArg (fun M : M4 => M i j) hraw
    simp only [Matrix.smul_apply,smul_eq_mul] at hh ⊢
    apply mul_left_cancel₀ hp
    linear_combination hh
  have hz : zScale p • (tiny p*(N*V))=(donDen p*cgDen p) • U := hs.symm
  have ht0 := raw_cross_mix p u Ba h 0
  have ht1 := raw_cross_mix p u Bc h 1
  simp only [Fin.isValue,if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false] at ht0 ht1
  rw [ht0,ht1,← smul_add,← Matrix.mul_add,← Matrix.add_mul]
  change rawZ p*B*rawMix p E h=
    (rdFactor p/(recDen p*donDen p)) • (col p*U*col p)
  rw [raw_z_binding p u hc,z_factor p hr,raw_mix_binding p u E h]
  calc
    _ = (zWeight p*(donDen p)⁻¹) •
        (col p*(zScale p • (tiny p*(N*V)))*col p) := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      congr 1
      unfold N V
      noncomm_ring
    _ = _ := by
      rw [hz]
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      congr 1
      unfold zWeight
      field_simp [recDen_ne p u,donDen_ne p u,hc] <;> ring

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionDescent
