import Brent.Paper2.Nonlinear.CubicSourceBinding
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Arithmetic irreducibility witness for the original receiving
cubic. The specialization is the *actual* u=0 determinant at the
rank-84 graph base and a=1. This avoids needing a projective
intersection theorem for rational irreducibility. It does not
assert geometric irreducibility over an algebraic closure. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicIrreducibilityWitness
open Polynomial

def P : Polynomial Int :=
  C (-29168357274225) * X^3 + C 143930914813413 * X^2 +
    C 9384030492228 * X + C (-258601896800)

abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def reduction : Polynomial F := C 6 * X^3+C 5

theorem map_P : P.map (Int.castRingHom F)=reduction := by
  simp [P,reduction,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X] <;> norm_num

theorem P_degree : P.natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    have h3 : n≠3 := by omega
    simp [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,h0,h1,h2,h3,
      Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  · norm_num [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem reduction_degree : reduction.natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n≠0 := by omega
    have h3 : n≠3 := by omega
    simp [reduction,coeff_C_mul,coeff_X_pow,coeff_C,h0,h3,Ne.symm h0,Ne.symm h3]
  · norm_num [reduction,coeff_C_mul,coeff_X_pow,coeff_C]

theorem P_lc : P.leadingCoeff= -29168357274225 := by
  rw [leadingCoeff,P_degree]
  norm_num [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem P_lc_mod : (Int.castRingHom F) P.leadingCoeff≠0 := by
  rw [P_lc]
  decide

theorem no_root_values : ∀ b : F, 6*b^3+5≠0 := by decide

theorem no_root (b : F) : reduction.eval b≠0 := by
  simpa [reduction] using no_root_values b

theorem reduction_irreducible : Irreducible reduction := by
  have hne : reduction≠0 := by
    intro h
    have hh := reduction_degree
    rw [h,natDegree_zero] at hh
    omega
  refine ⟨?_,?_⟩
  · intro hu
    have hd := isUnit_iff_degree_eq_zero.mp hu
    rw [degree_eq_natDegree hne,reduction_degree] at hd
    norm_num at hd
  · intro a b h
    have ha : a≠0 := by intro hz; exact hne (by rw [h,hz,zero_mul])
    have hb : b≠0 := by intro hz; exact hne (by rw [h,hz,mul_zero])
    have hd : a.natDegree+b.natDegree=3 := by
      rw [← natDegree_mul ha hb,← h,reduction_degree]
    by_cases h0 : a.natDegree=0
    · left
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree ha,h0]
      rfl
    by_cases h1 : b.natDegree=0
    · right
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hb,h1]
      rfl
    exfalso
    have hh : a.natDegree=1 ∨ b.natDegree=1 := by omega
    rcases hh with hh|hh
    · obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one
        ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1)).mpr hh)
      exact no_root x (by rw [h,eval_mul,show a.eval x=0 from hx,zero_mul])
    · obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one
        ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1)).mpr hh)
      exact no_root x (by rw [h,eval_mul,show b.eval x=0 from hx,mul_zero])

/-- The displayed integer polynomial is primitive. The proof is
an exact Bezout certificate using its first three coefficients. -/
theorem P_primitive : P.IsPrimitive := by
  intro d hd
  have hc := C_dvd_iff_dvd_coeff.mp hd
  have h0 : d ∣ (-258601896800 : Int) := by
    simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hc 0
  have h1 : d ∣ (9384030492228 : Int) := by
    simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hc 1
  have h2 : d ∣ (143930914813413 : Int) := by
    simpa [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using hc 2
  have h4 : d ∣ (-4 : Int) := by
    have h := dvd_add
      (dvd_mul_of_dvd_right h0 (518872922654 : Int))
      (dvd_mul_of_dvd_right h1 (14298922207 : Int))
    norm_num at h
    exact h
  have h13 : d ∣ (13 : Int) := by
    have h := dvd_add
      (dvd_mul_of_dvd_right h0 (2852904979264 : Int))
      (dvd_mul_of_dvd_right h2 (5125838601 : Int))
    norm_num at h
    exact h
  apply isUnit_iff_dvd_one.mpr
  have h := dvd_add (dvd_mul_of_dvd_right h4 (3 : Int)) h13
  norm_num at h
  exact h

theorem P_irreducible : Irreducible P := by
  refine ⟨?_,?_⟩
  · intro hu
    exact reduction_irreducible.not_isUnit (by
      rw [← map_P]
      exact hu.map (mapRingHom (Int.castRingHom F)))
  · intro a b h
    let f : Int →+* F := Int.castRingHom F
    have hab : f a.leadingCoeff * f b.leadingCoeff≠0 := by
      rw [← map_mul,← leadingCoeff_mul,← h]
      exact P_lc_mod
    have ha := (natDegree_map_eq_iff (f:=f) (p:=a)).mpr
      (Or.inl (fun hz => hab (by rw [hz,zero_mul])))
    have hb := (natDegree_map_eq_iff (f:=f) (p:=b)).mpr
      (Or.inl (fun hz => hab (by rw [hz,mul_zero])))
    have hmod : reduction=a.map f*b.map f := by
      rw [← map_P,h,map_mul]
    rcases reduction_irreducible.isUnit_or_isUnit hmod with hu|hu
    · left
      have hn : a.natDegree=0 := by
        rw [← ha]
        exact natDegree_eq_zero_iff_degree_le_zero.mpr
          (isUnit_iff_degree_eq_zero.mp hu).le
      have hc := eq_C_of_natDegree_eq_zero hn
      have hd : C (a.coeff 0) ∣ P := ⟨b,by rw [h,← hc]⟩
      rw [hc]
      exact isUnit_C.mpr (P_primitive _ hd)
    · right
      have hn : b.natDegree=0 := by
        rw [← hb]
        exact natDegree_eq_zero_iff_degree_le_zero.mpr
          (isUnit_iff_degree_eq_zero.mp hu).le
      have hc := eq_C_of_natDegree_eq_zero hn
      have hd : C (b.coeff 0) ∣ P := ⟨a,by rw [h,← hc,mul_comm]⟩
      rw [hc]
      exact isUnit_C.mpr (P_primitive _ hd)

theorem rational_irreducible : Irreducible (P.map (Int.castRingHom Rat)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast P_primitive).mp P_irreducible

theorem eval_P (b : Rat) :
    (P.map (Int.castRingHom Rat)).eval b=CubicSmooth.cubic 1 b 1 := by
  simp [P,CubicSmooth.cubic] <;> ring

/-- The irreducible witness is not fitted to sampled values: the
whole specialized determinant is bound as a polynomial. -/
theorem actual_specialization (b : Rat) :
    SmallDet.det4 (block (PhysicalSource.R anchorBase.physical 1+
      b • PhysicalSource.D anchorBase.physical 0-
      PhysicalSource.D anchorBase.physical 1) 0)-
    SmallDet.det4 (block (PhysicalSource.R anchorBase.physical 1+
      b • PhysicalSource.D anchorBase.physical 0-
      PhysicalSource.D anchorBase.physical 1) 1)=
      (7/17580209587200000)*(P.map (Int.castRingHom Rat)).eval b := by
  rw [eval_P]
  simpa using actual_reduced_cubic (1:Rat) b

end Brent.Paper2.Nonlinear.Receiving.CubicIrreducibilityWitness
