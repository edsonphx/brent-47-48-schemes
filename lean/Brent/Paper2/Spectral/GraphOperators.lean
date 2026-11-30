import Brent.Paper2.Spectral.GraphTransport
import Brent.Paper2.Spectral.RiccatiExact

/-! The two operators of the actual relative spectral construction,
and their graph equations. Scalars are central elements of the matrix
ring. The two equations recovered here are exactly the Riccati and
grading identities in section 3 of the relative-closure certificate. -/
namespace Brent.Paper2.Spectral.GraphOperators
open GraphTransport
variable {A : Type*} [Ring A]

def S (k : Aˣ) (b Um Up : A) : B :=
  block (-b) ((↑k⁻¹ : A)*Um) (-Up) b
def J (k : Aˣ) (Γ : A) : B :=
  block 0 Γ (-(k : A)*Γ) 0

theorem J_square (k : Aˣ) (Γ : A) (hΓ : Γ*Γ=1)
    (hk : ∀ x : A, Commute (k : A) x) :
    J k Γ*J k Γ=diag (-(k : A)) (-(k : A)) := by
  have h := (hk Γ).eq
  simp only [J,diag,block_mul,mul_zero,zero_mul,zero_add,add_zero]
  congr 1
  · rw [← mul_assoc,show Γ*(-(k : A))=-(k : A)*Γ by
      rw [mul_neg,neg_mul,← h],mul_assoc,hΓ,mul_one]
  · rw [mul_assoc,hΓ,mul_one]

theorem S_square (k : Aˣ) (chi b Um Up : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (hki : ∀ x : A, Commute (↑k⁻¹ : A) x)
    (hb0 : Commute b Um) (hb1 : Commute b Up)
    (hU : Commute Um Up)
    (hquad : Um*Up=chi+(k : A)*b*b) :
    S k b Um Up*S k b Um Up=
      diag (-(↑k⁻¹ : A)*chi) (-(↑k⁻¹ : A)*chi) := by
  simp only [S,diag,block_mul]
  have hu : (↑k⁻¹ : A)*(Um*Up)= (↑k⁻¹ : A)*chi+b*b := by
    rw [hquad,mul_add,← mul_assoc (↑k⁻¹ : A) ((k : A)*b) b,
      ← mul_assoc (↑k⁻¹ : A) (k : A) b,Units.inv_mul,one_mul]
  congr 1
  · calc
      _ = b*b-(↑k⁻¹ : A)*(Um*Up) := by noncomm_ring
      _ = _ := by rw [hu]; noncomm_ring
  · calc
      _ = (↑k⁻¹ : A)*(-b*Um+Um*b) := by
        simp only [neg_mul,mul_assoc]
        rw [← mul_assoc b (↑k⁻¹ : A) Um,(hki b).eq.symm]
        noncomm_ring
      _ = 0 := by rw [show -b*Um+Um*b=0 by rw [neg_mul,hb0.eq]; abel,mul_zero]
  · rw [neg_mul,neg_mul,hb1.eq]
    abel
  · calc
      _ = -(↑k⁻¹ : A)*(Um*Up)+b*b := by
        rw [show Up*(↑k⁻¹ : A)=(↑k⁻¹ : A)*Up from (hki Up).eq.symm]
        rw [← hU.eq]
        noncomm_ring
      _ = _ := by
        rw [neg_mul,hu]
        noncomm_ring

theorem commute_SJ (k : Aˣ) (b Um Up Γ : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (hki : ∀ x : A, Commute (↑k⁻¹ : A) x)
    (hb : Γ*b= -b*Γ)
    (hu : Γ*Up=Um*Γ) (hv : Γ*Um=Up*Γ) :
    Commute (S k b Um Up) (J k Γ) := by
  show S k b Um Up*J k Γ=J k Γ*S k b Um Up
  simp only [S,J,block_mul,mul_zero,zero_mul,zero_add,add_zero]
  congr 1
  · calc
      _ = -((↑k⁻¹ : A)*(k : A))*(Um*Γ) := by
        rw [show Um*(-(k : A))=-(k : A)*Um by rw [mul_neg,neg_mul,(hk Um).eq]]
        noncomm_ring
      _ = _ := by rw [Units.inv_mul,hu,neg_one_mul,← neg_mul,mul_neg]
  · rw [hb,neg_mul]
  · calc
      _ = (k : A)*(Γ*b) := by
        rw [show b*(-(k : A))=-(k : A)*b by rw [mul_neg,neg_mul,(hk b).eq],hb]
        noncomm_ring
      _ = _ := by noncomm_ring
  · calc
      _ = -(Up*Γ) := by noncomm_ring
      _ = -((k : A)*(↑k⁻¹ : A))*(Γ*Um) := by rw [Units.mul_inv,hv,neg_one_mul]
      _ = _ := by
        rw [show Γ*(↑k⁻¹ : A)=(↑k⁻¹ : A)*Γ from (hki Γ).eq.symm]
        noncomm_ring

theorem J_graph (k : Aˣ) (Γ T : A)
    (h : invariant (J k Γ) T) : T*Γ*T= -(k : A)*Γ := by
  simpa [invariant,bottom,top,J,block,← mul_assoc] using h.symm

theorem S_graph (k : Aˣ) (b Um Up T : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (h : invariant (S k b Um Up) T) :
    T*Um*T-(k : A)*(T*b+b*T)+(k : A)*Up=0 := by
  have h₀ : -Up+b*T=T*(-b+(↑k⁻¹ : A)*Um*T) := by
    simpa [invariant,bottom,top,S,block] using h
  have h₁ := congrArg (fun x : A => (k : A)*x) h₀
  have hh : (k : A)*(T*((↑k⁻¹ : A)*Um*T))=T*Um*T := by
    calc
      _ = ((k : A)*T)*(↑k⁻¹ : A)*Um*T := by noncomm_ring
      _ = _ := by rw [(hk T).eq,mul_assoc,Units.mul_inv,mul_one]
  apply sub_eq_zero.mp
  calc
    _ = (k : A)*(T*(-b+(↑k⁻¹ : A)*Um*T))- (k : A)*(-Up+b*T) := by
      rw [mul_add,mul_add,hh]
      noncomm_ring
    _ = 0 := by rw [← h₁,sub_self]

/-- Recover the inverse graph from the involutory grading. -/
theorem grading_inverse (k : Aˣ) (Γ T : A) (hΓ : Γ*Γ=1)
    (hk : ∀ x : A, Commute (k : A) x)
    (h : invariant (J k Γ) T) :
    let W := -(Γ*T*Γ)
    T*W=(k : A) ∧ W*T=(k : A) := by
  have hJ := J_graph k Γ T h
  constructor
  · calc
      _ = -(T*Γ*T)*Γ := by noncomm_ring
      _ = _ := by rw [hJ,neg_mul,neg_neg,mul_assoc,hΓ,mul_one]
  · calc
      _ = -Γ*(T*Γ*T) := by noncomm_ring
      _ = _ := by rw [hJ,(hk Γ).eq]; simp [mul_assoc,hΓ]

end Brent.Paper2.Spectral.GraphOperators
