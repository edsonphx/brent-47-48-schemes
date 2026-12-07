import Brent.Paper2.Spectral.ActualMovingGraph
import Brent.Paper2.Spectral.TransferFromGraph

/-! The common quadric supplies the two commuting graph operators
over a commutative coefficient ring, not just over a field.
Scalar inverses are units, so this construction applies to the
complete local parameter ring and its finite Artin quotients. -/
namespace Brent.Paper2.Spectral.QuadricOperatorFamily
open GraphTransport GraphOperators
open scoped BigOperators

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
abbrev M (I R : Type*) := Matrix I I R
abbrev BM (I R : Type*) := B (A:=M I R)

def scalar (r : R) : M I R := r • (1 : M I R)

def scalarHom : R →+* M I R where
  toFun := scalar
  map_one' := by simp [scalar]
  map_zero' := by simp [scalar]
  map_add' := by intro x y; simp [scalar,add_smul]
  map_mul' := by
    intro x y
    simp [scalar,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

def scalarUnit (u : Rˣ) : (M I R)ˣ :=
  Units.map scalarHom.toMonoidHom u

theorem scalar_mul_left (r : R) (x : M I R) :
    scalar r*x=r • x := by simp [scalar,Matrix.smul_mul]

theorem scalar_mul_right (r : R) (x : M I R) :
    x*scalar r=r • x := by simp [scalar,Matrix.mul_smul]

theorem scalar_central (r : R) (x : M I R) : Commute (scalar r) x :=
  (scalar_mul_left r x).trans (scalar_mul_right r x).symm

theorem scalarUnit_val (u : Rˣ) :
    (scalarUnit (I:=I) u : M I R)=scalar (u : R) := rfl

theorem scalarUnit_inv (u : Rˣ) :
    (↑(scalarUnit (I:=I) u)⁻¹ : M I R)=scalar (↑u⁻¹ : R) := rfl

def um (a b c : M I R) (alpha delta eps : R) :=
  a+scalar alpha-eps • (c+delta • b)
def up (a b c : M I R) (alpha delta eps : R) :=
  a+scalar alpha+eps • (c+delta • b)

/-- The two shifted polynomials commute with each other and b,
as consequences of pairwise target commutation. -/
theorem shifted_commutes (a b c : M I R) (alpha delta eps : R)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) :
    Commute b (um a b c alpha delta eps) ∧
    Commute b (up a b c alpha delta eps) ∧
    Commute (um a b c alpha delta eps) (up a b c alpha delta eps) := by
  have h₁ : Commute b (a+scalar alpha) :=
    hab.symm.add_right (scalar_central alpha b).symm
  have h₂ : Commute b (c+delta • b) :=
    hbc.add_right (by
      show b*(delta • b)=(delta • b)*b
      rw [Matrix.mul_smul,Matrix.smul_mul])
  have h₃ : Commute (a+scalar alpha) (c+delta • b) := by
    apply Commute.add_left
    · apply hac.add_right
      show a*(delta • b)=(delta • b)*a
      rw [Matrix.mul_smul,Matrix.smul_mul,hab.eq]
    · exact scalar_central alpha _
  have h₄ : Commute b (eps • (c+delta • b)) := by
    show b*(eps • (c+delta • b))=(eps • (c+delta • b))*b
    rw [Matrix.mul_smul,Matrix.smul_mul,h₂.eq]
  have h₅ : Commute (a+scalar alpha) (eps • (c+delta • b)) := by
    show (a+scalar alpha)*(eps • (c+delta • b))=
      (eps • (c+delta • b))*(a+scalar alpha)
    rw [Matrix.mul_smul,Matrix.smul_mul,h₃.eq]
  refine ⟨h₁.sub_right h₄,h₁.add_right h₄,?_⟩
  unfold um up
  show (a+scalar alpha-eps • (c+delta • b))*
      (a+scalar alpha+eps • (c+delta • b))=
    (a+scalar alpha+eps • (c+delta • b))*
      (a+scalar alpha-eps • (c+delta • b))
  generalize a+scalar alpha = x at *
  generalize eps • (c+delta • b) = y at *
  calc
    _ = x*x-y*y+(x*y-y*x) := by noncomm_ring
    _ = _ := by rw [h₅.eq]; noncomm_ring

/-- Completion of the square in the actual target quadric.
The relation eta=-eps^2 is the only square-root equation used. -/
theorem product_quadric (a b c : M I R)
    (alpha delta eps eta chi k : R)
    (hac : Commute a c) (hab : Commute a b) (hbc : Commute b c)
    (he : eps*eps= -eta)
    (hq : a*a+(2*alpha) • a+(alpha*alpha-chi) • (1 : M I R)+
      eta • (c*c)+(2*eta*delta) • (b*c)+
      (eta*delta*delta-k) • (b*b)=0) :
    um a b c alpha delta eps*up a b c alpha delta eps=
      scalar chi+scalar k*b*b := by
  have h₀ : Commute (a+scalar alpha) (c+delta • b) := by
    apply Commute.add_left
    · apply hac.add_right
      show a*(delta • b)=(delta • b)*a
      rw [Matrix.mul_smul,Matrix.smul_mul,hab.eq]
    · exact scalar_central alpha _
  have h₁ : Commute (a+scalar alpha) (eps • (c+delta • b)) := by
    show (a+scalar alpha)*(eps • (c+delta • b))=
      (eps • (c+delta • b))*(a+scalar alpha)
    rw [Matrix.mul_smul,Matrix.smul_mul,h₀.eq]
  have h₂ : um a b c alpha delta eps*up a b c alpha delta eps=
      (a+scalar alpha)*(a+scalar alpha)+eta • ((c+delta • b)*(c+delta • b)) := by
    unfold um up
    calc
      _ = (a+scalar alpha)*(a+scalar alpha)-
          (eps • (c+delta • b))*(eps • (c+delta • b)) := by
        rw [sub_mul,Matrix.mul_add,Matrix.mul_add,← h₁.eq]
        abel
      _ = _ := by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,neg_smul,sub_neg_eq_add]
  rw [h₂]
  have h₃ : (a+scalar alpha)*(a+scalar alpha)+
      eta • ((c+delta • b)*(c+delta • b))-
      (scalar chi+scalar k*b*b)=
      a*a+(2*alpha) • a+(alpha*alpha-chi) • (1 : M I R)+
      eta • (c*c)+(2*eta*delta) • (b*c)+
      (eta*delta*delta-k) • (b*b) := by
    simp only [scalar,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,one_mul,mul_one,smul_add,smul_smul,sub_smul,
      two_mul,add_mul,add_smul,mul_assoc,← hbc.eq]
    abel
  exact sub_eq_zero.mp (h₃.trans hq)

theorem shifted_parity (a b c gamma : M I R) (alpha delta eps : R)
    (ha : gamma*a=a*gamma) (hb : gamma*b= -b*gamma)
    (hc : gamma*c= -c*gamma) :
    gamma*up a b c alpha delta eps=um a b c alpha delta eps*gamma ∧
    gamma*um a b c alpha delta eps=up a b c alpha delta eps*gamma := by
  have hs : gamma*scalar alpha=scalar alpha*gamma :=
    (scalar_central alpha gamma).eq.symm
  constructor <;>
    simp only [up,um,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,ha,hb,hc,hs,
      neg_mul,smul_neg] <;> abel

def S (a b c : M I R) (alpha delta : R) (eps k : Rˣ) : BM I R :=
  GraphOperators.S (scalarUnit k) b
    (um a b c alpha delta eps) (up a b c alpha delta eps)
def J (gamma : M I R) (k : Rˣ) : BM I R :=
  GraphOperators.J (scalarUnit k) gamma

theorem squares_and_commute (a b c gamma : M I R)
    (alpha delta eta chi : R) (eps k : Rˣ)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (ha : gamma*a=a*gamma) (hb : gamma*b= -b*gamma)
    (hc : gamma*c= -c*gamma) (hg : gamma*gamma=1)
    (he : (eps : R)*(eps : R)= -eta)
    (hq : a*a+(2*alpha) • a+(alpha*alpha-chi) • (1 : M I R)+
      eta • (c*c)+(2*eta*delta) • (b*c)+
      (eta*delta*delta-(k : R)) • (b*b)=0) :
    S a b c alpha delta eps k*S a b c alpha delta eps k=
      diag (scalar (-(↑k⁻¹ : R)*chi)) (scalar (-(↑k⁻¹ : R)*chi)) ∧
    J gamma k*J gamma k=diag (scalar (-(k : R))) (scalar (-(k : R))) ∧
    Commute (S a b c alpha delta eps k) (J gamma k) := by
  obtain ⟨h0,h1,h2⟩ := shifted_commutes a b c alpha delta (eps : R) hab hac hbc
  obtain ⟨hp,hp'⟩ := shifted_parity a b c gamma alpha delta (eps : R) ha hb hc
  have hu := product_quadric a b c alpha delta (eps : R) eta chi (k : R)
    hac hab hbc he hq
  have hk : ∀ x : M I R, Commute (scalarUnit k : M I R) x :=
    scalar_central (k : R)
  have hki : ∀ x : M I R, Commute (↑(scalarUnit k)⁻¹ : M I R) x :=
    scalar_central (↑k⁻¹ : R)
  refine ⟨?_,?_,?_⟩
  · have h := GraphOperators.S_square (scalarUnit k) (scalar chi) b
      (um a b c alpha delta eps) (up a b c alpha delta eps)
      hk hki h0 h1 h2 hu
    change S a b c alpha delta eps k*S a b c alpha delta eps k=_ at h
    simpa [scalarUnit_inv,scalar,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,neg_smul,neg_mul] using h
  · have h := GraphOperators.J_square (scalarUnit k) gamma hg hk
    simpa [J,scalarUnit_val,scalar,neg_smul] using h
  · exact GraphOperators.commute_SJ (scalarUnit k) b _ _ gamma hk hki hb hp hp'

end Brent.Paper2.Spectral.QuadricOperatorFamily
