import Brent.Paper2.Spectral.GraphTransport
import Brent.Paper2.Spectral.RiccatiExact

/-! The two operators of the actual relative spectral construction,
and their graph equations. Scalars are central elements of the matrix
ring. The two equations recovered here are exactly the Riccati and
grading identities in section 3 of the relative-closure certificate. -/
namespace Brent.Paper2.Spectral.GraphOperators
open GraphTransport
variable {A : Type*} [Ring A]

def S (k : Aˣ) (b Um Up : A) : B (A := A) :=
  block (-b) ((↑k⁻¹ : A)*Um) (-Up) b
def J (k : Aˣ) (Γ : A) : B (A := A) :=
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
  · simp only [neg_mul,mul_neg,neg_neg,hb1.eq]
    abel
  · have hswap : Up*((↑k⁻¹ : A)*Um)=(↑k⁻¹ : A)*(Um*Up) := by
      rw [← mul_assoc,(hki Up).eq.symm,mul_assoc,← hU.eq]
    rw [neg_mul,hswap,hu]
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
      _ = -((↑k⁻¹ : A)*(Um*(k : A))*Γ) := by noncomm_ring
      _ = -((↑k⁻¹ : A)*((k : A)*Um)*Γ) := by rw [(hk Um).eq.symm]
      _ = -(Um*Γ) := by
        rw [← mul_assoc (↑k⁻¹ : A) (k : A) Um,Units.inv_mul,one_mul]
      _ = _ := by rw [mul_neg,hu]
  · exact hb.symm
  · calc
      _ = -(b*(k : A))*Γ := by noncomm_ring
      _ = -((k : A)*b)*Γ := by rw [(hk b).eq.symm]
      _ = (k : A)*(Γ*b) := by rw [hb]; noncomm_ring
      _ = _ := by noncomm_ring
  · have hswap : Γ*((↑k⁻¹ : A)*Um)=(↑k⁻¹ : A)*(Γ*Um) := by
      rw [← mul_assoc,(hki Γ).eq.symm,mul_assoc]
    calc
      _ = -(Γ*Um) := by rw [neg_mul,hv]
      _ = -((k : A)*((↑k⁻¹ : A)*(Γ*Um))) := by
        rw [← mul_assoc,Units.mul_inv,one_mul]
      _ = _ := by rw [← hswap]; noncomm_ring

theorem J_graph (k : Aˣ) (Γ T : A)
    (h : invariant (J k Γ) T) : T*Γ*T= -(k : A)*Γ := by
  simpa [invariant,bottom,top,J,block,← mul_assoc] using h.symm

theorem S_graph (k : Aˣ) (b Um Up T : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (h : invariant (S k b Um Up) T) :
    T*Um*T-(k : A)*(T*b+b*T)+(k : A)*Up=0 := by
  have h₀ : -Up+b*T=T*(-b+(↑k⁻¹ : A)*Um*T) := by
    simpa [invariant,bottom,top,S,block] using h
  have h₁ : (k : A)*(-Up+b*T)=
      (k : A)*(T*(-b+(↑k⁻¹ : A)*Um*T)) :=
    congrArg (fun x : A => (k : A)*x) h₀
  have hh : (k : A)*(T*((↑k⁻¹ : A)*Um*T))=T*Um*T := by
    calc
      _ = ((k : A)*T)*((↑k⁻¹ : A)*(Um*T)) := by noncomm_ring
      _ = T*((k : A)*(↑k⁻¹ : A))*(Um*T) := by
        rw [(hk T).eq]
        noncomm_ring
      _ = _ := by rw [Units.mul_inv,mul_one]; noncomm_ring
  calc
    _ = (k : A)*(T*(-b+(↑k⁻¹ : A)*Um*T))- (k : A)*(-Up+b*T) := by
      simp only [mul_add,mul_neg]
      rw [hh]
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
      _ = (k : A)*(Γ*Γ) := by rw [hJ]; noncomm_ring
      _ = _ := by rw [hΓ,mul_one]
  · calc
      _ = -Γ*(T*Γ*T) := by noncomm_ring
      _ = Γ*((k : A)*Γ) := by rw [hJ]; noncomm_ring
      _ = (k : A)*(Γ*Γ) := by rw [← mul_assoc,(hk Γ).eq.symm,mul_assoc]
      _ = _ := by rw [hΓ,mul_one]

end Brent.Paper2.Spectral.GraphOperators
