import Brent.Paper2.Spectral.QuadricOperatorFamily

/-! Normalize the moving operators over a commutative ring by units,
and construct their complete joint spectral projectors. The formulas
specialize through any coefficient map; no eigenvector choices enter. -/
namespace Brent.Paper2.Spectral.FormalJointProjectors
open scoped BigOperators
open GraphTransport JointProjectors
open QuadricOperatorFamily (M BM scalar scalarHom scalarUnit)
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def blockScalar (r : R) : BM I R := r • (1 : BM I R)

theorem scalar_diag (r : R) :
    blockScalar (I:=I) r=diag (scalar r) (scalar r) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [blockScalar,scalar,diag,block,Matrix.one_apply,Matrix.smul_apply]

theorem scalar_left (r : R) (P : BM I R) :
    blockScalar r*P=r • P := by simp [blockScalar,Matrix.smul_mul]
theorem scalar_right (r : R) (P : BM I R) :
    P*blockScalar r=r • P := by simp [blockScalar,Matrix.mul_smul]
theorem central (r : R) (P : BM I R) :
    Commute (blockScalar r) P :=
  (scalar_left r P).trans (scalar_right r P).symm

def norm (P : BM I R) (l : Rˣ) := (↑l⁻¹ : R) • P

theorem norm_square (P : BM I R) (l : Rˣ)
    (h : P*P=blockScalar ((l : R)*(l : R))) :
    norm P l*norm P l=1 := by
  simp only [norm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,blockScalar]
  rw [smul_smul]
  have hh : (↑l⁻¹ : R)*↑l⁻¹*((l : R)*(l : R))=1 := by
    calc
      _ = ((↑l⁻¹ : R)*(l : R))*((↑l⁻¹ : R)*(l : R)) := by ring
      _ = 1 := by simp
  rw [hh,one_smul]

theorem norm_commute (S J : BM I R) (l m : Rˣ) (h : Commute S J) :
    Commute (norm S l) (norm J m) := by
  show norm S l*norm J m=norm J m*norm S l
  simp only [norm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.eq]
  rw [mul_comm (↑l⁻¹ : R) ↑m⁻¹]

def projectors (h : R) (S J : BM I R) (l m : Rˣ) (i : Label) : BM I R :=
  JointProjectors.P (positive (blockScalar h) (norm S l))
    (positive (blockScalar h) (norm J m)) i

def signed (i : Bool) (r : R) : R := if i then r else -r

theorem half_double (h : R) (hh : h+h=1) :
    blockScalar (I:=I) h+blockScalar h=1 := by
  rw [blockScalar,blockScalar,← add_smul,hh,one_smul]

theorem scale_norm (P : BM I R) (l : Rˣ) :
    (l : R) • norm P l=P := by simp [norm,smul_smul]

theorem side_eigen_scalar (P : BM I R) (l : Rˣ) (h : R)
    (hh : h+h=1)
    (hP : P*P=blockScalar ((l : R)*(l : R))) (i : Bool) :
    P*side (positive (blockScalar h) (norm P l)) i=
      signed i (l : R) • side (positive (blockScalar h) (norm P l)) i := by
  have hn := norm_square P l hP
  have hs := side_eigen (blockScalar h) (norm P l) (half_double h hh)
    (central h _) hn i
  have he := congrArg (fun x : BM I R => (l : R) • x) hs
  rw [← Matrix.smul_mul,scale_norm] at he
  cases i <;> simpa [signed,neg_smul,smul_neg] using he

theorem properties (h : R) (hh : h+h=1) (S J : BM I R) (l m : Rˣ)
    (hs : S*S=blockScalar ((l : R)*(l : R)))
    (hj : J*J=blockScalar ((m : R)*(m : R)))
    (hc : Commute S J) :
    (∀ i j, projectors h S J l m i*projectors h S J l m j=
      if i=j then projectors h S J l m i else 0) ∧
    (∑ i, projectors h S J l m i)=1 ∧
    (∀ i, S*projectors h S J l m i=signed i.1 (l : R) • projectors h S J l m i) ∧
    (∀ i, J*projectors h S J l m i=signed i.2 (m : R) • projectors h S J l m i) := by
  let p := positive (blockScalar h) (norm S l)
  let q := positive (blockScalar h) (norm J m)
  have hp : p*p=p := positive_idempotent _ _ (half_double h hh)
    (central h _) (norm_square S l hs)
  have hq : q*q=q := positive_idempotent _ _ (half_double h hh)
    (central h _) (norm_square J m hj)
  have hpq : Commute p q := positive_commute _ _ _ (central h _)
    (central h _) (norm_commute S J l m hc)
  refine ⟨orthogonal p q hp hq hpq,complete p q,?_,?_⟩
  · intro i
    change S*(side p i.1*side q i.2)=_
    rw [← mul_assoc,side_eigen_scalar S l h hh hs,Matrix.smul_mul]
    rfl
  · intro i
    have hJ : Commute J p := by
      unfold p positive
      apply Commute.mul_right
      · exact (central h J).symm
      · apply Commute.add_right (Commute.one_right J)
        show J*norm S l=norm S l*J
        rw [norm,Matrix.mul_smul,Matrix.smul_mul,hc.eq]
    have hJs : Commute J (side p i.1) := by
      cases i.1
      · simpa [side] using (Commute.one_right J).sub_right hJ
      · simpa [side] using hJ
    change J*(side p i.1*side q i.2)=_
    rw [← mul_assoc,hJs.eq,mul_assoc,side_eigen_scalar J m h hh hj,
      Matrix.mul_smul]
    rfl

section Map
variable {R' : Type*} [CommRing R']
open BlockCoefficientMap

theorem map_scalar (f : R →+* R') (r : R) :
    map f (blockScalar (I:=I) r)=blockScalar (f r) := by
  ext i j : 1
  ext a b
  simp [map,blockScalar,Matrix.smul_apply,smul_eq_mul,_root_.map_mul,
    Matrix.one_apply,apply_ite]

theorem map_norm (f : R →+* R') (P : BM I R) (l : Rˣ) :
    map f (norm P l)=norm (map f P) (Units.map f.toMonoidHom l) := by
  ext i j : 1
  ext a b
  simp [map,norm,Matrix.smul_apply,smul_eq_mul,_root_.map_mul]

theorem map_projectors (f : R →+* R') (h : R) (S J : BM I R)
    (l m : Rˣ) (i : Label) :
    map f (projectors h S J l m i)=
      projectors (f h) (map f S) (map f J)
        (Units.map f.toMonoidHom l) (Units.map f.toMonoidHom m) i := by
  unfold projectors JointProjectors.P positive
  rw [BlockCoefficientMap.map_mul]
  have hs (P : BM I R) (u : Rˣ) (j : Bool) :
      map f (side (blockScalar h*(1+norm P u)) j)=
        side (blockScalar (f h)*(1+norm (map f P) (Units.map f.toMonoidHom u))) j := by
    change hom f (side (blockScalar h*(1+norm P u)) j)=_
    cases j <;> simp only [side,if_true,if_false,Bool.false_eq_true,
      map_sub,map_one,map_add,map_mul] <;>
      change _ = _ <;> simp [hom,map_scalar,map_norm]
  rw [hs,hs]

end Map
end Brent.Paper2.Spectral.FormalJointProjectors
