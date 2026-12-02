import Brent.Paper2.Spectral.GraphOperators
import Brent.Paper2.Spectral.QuadricRecovery

/-! Invariant graphs give the physical transfer variables, their
parities, the common transfer quadric and both spectral equations.
The construction uses scalar units, so it is valid over the
complete local ring and over all its Artin quotients. -/
namespace Brent.Paper2.Spectral.TransferFromGraph
open GraphOperators GraphTransport
variable {A : Type*} [Ring A]

def conjugate (Γ T : A) : A := Γ*T*Γ
def opposite (Γ T : A) : A := -conjugate Γ T
def transferX (half Γ T : A) : A := half*(T+opposite Γ T)
def transferZ (half einv Γ T d : A) : A :=
  half*einv*(T-opposite Γ T)-d

theorem conjugate_involution (Γ T : A) (hΓ : Γ*Γ=1) :
    conjugate Γ (conjugate Γ T)=T := by
  unfold conjugate
  calc
    _ = (Γ*Γ)*T*(Γ*Γ) := by noncomm_ring
    _ = _ := by rw [hΓ,one_mul,mul_one]

theorem opposite_involution (Γ T : A) (hΓ : Γ*Γ=1) :
    opposite Γ (opposite Γ T)=T := by
  unfold opposite
  simp only [conjugate,mul_neg,neg_mul,neg_neg]
  calc
    _ = (Γ*Γ)*T*(Γ*Γ) := by noncomm_ring
    _ = _ := by rw [hΓ,one_mul,mul_one]

theorem X_odd (half Γ T : A) (hΓ : Γ*Γ=1)
    (hh : ∀ x : A, Commute half x) :
    conjugate Γ (transferX half Γ T)=-transferX half Γ T := by
  have h := (hh Γ).eq
  unfold transferX opposite conjugate
  calc
    _ = half*(Γ*T*Γ-(Γ*Γ)*T*(Γ*Γ)) := by
      calc
        _ = (Γ*half)*(T-Γ*T*Γ)*Γ := by noncomm_ring
        _ = _ := by rw [← h]; noncomm_ring
    _ = _ := by rw [hΓ,one_mul,mul_one]; noncomm_ring

theorem Z_even (half einv Γ T d : A) (hΓ : Γ*Γ=1)
    (hh : ∀ x : A, Commute half x)
    (he : ∀ x : A, Commute einv x)
    (hd : ∀ x : A, Commute d x) :
    conjugate Γ (transferZ half einv Γ T d)=transferZ half einv Γ T d := by
  have hc : Commute (half*einv) Γ := (hh Γ).mul_left (he Γ)
  unfold transferZ opposite conjugate
  calc
    _ = half*einv*(Γ*T*Γ+(Γ*Γ)*T*(Γ*Γ))-d*(Γ*Γ) := by
      rw [mul_sub,sub_mul,← mul_assoc Γ (half*einv),← hc.eq,
        ← (hd Γ).eq]
      noncomm_ring
    _ = _ := by rw [hΓ,one_mul,mul_one]; noncomm_ring

theorem recover_T (half : A) (eps : Aˣ) (Γ T d : A)
    (hh : half+half=1) (hc : ∀ x : A, Commute half x)
    (he : ∀ x : A, Commute (eps : A) x) :
    transferX half Γ T+(eps : A)*
      (transferZ half (↑eps⁻¹ : A) Γ T d+d)=T := by
  unfold transferX transferZ
  rw [sub_add_cancel]
  have h : (eps : A)*(half*(↑eps⁻¹ : A))=half := by
    rw [← mul_assoc,← (hc (eps : A)).eq,mul_assoc,Units.mul_inv,mul_one]
  calc
    _ = half*(T+opposite Γ T)+
        ((eps : A)*(half*(↑eps⁻¹ : A)))*(T-opposite Γ T) := by noncomm_ring
    _ = (half+half)*T := by rw [h]; noncomm_ring
    _ = T := by rw [hh,one_mul]

theorem transfer_quadric (half : A) (eps k : Aˣ) (Γ T d eta : A)
    (hh : half+half=1)
    (hc : ∀ x : A, Commute half x)
    (he : ∀ x : A, Commute (eps : A) x)
    (hei : ∀ x : A, Commute (↑eps⁻¹ : A) x)
    (heta : eta= -((eps : A)*(eps : A)))
    (hΓ : Γ*Γ=1) (hk : ∀ x : A, Commute (k : A) x)
    (hJ : invariant (J k Γ) T) :
    let X := transferX half Γ T
    let Z := transferZ half (↑eps⁻¹ : A) Γ T d
    X*X+eta*((Z+d)*(Z+d))=(k : A) := by
  obtain ⟨hTW,hWT⟩ := grading_inverse k Γ T hΓ hk hJ
  let W := opposite Γ T
  change T*W=(k : A) at hTW
  change W*T=(k : A) at hWT
  let X := transferX half Γ T
  let Z := transferZ half (↑eps⁻¹ : A) Γ T d
  have hx : X=half*(T+W) := rfl
  have hz : Z+d=half*(↑eps⁻¹ : A)*(T-W) := by
    simp [Z,transferZ,W]
  have hhc : half*half+half*half+half*half+half*half=1 := by
    calc
      _ = (half+half)*(half+half) := by noncomm_ring
      _ = 1 := by rw [hh,mul_one]
  have hsq (x y : A) (h : Commute x y) : (x*y)*(x*y)=x*x*(y*y) := by
    calc
      _ = x*(y*x)*y := by noncomm_ring
      _ = _ := by rw [← h.eq]; noncomm_ring
  have h1 := hsq half (T+W) (hc (T+W))
  have h2 := hsq (half*(↑eps⁻¹ : A)) (T-W)
    ((hc (T-W)).mul_left (hei (T-W)))
  have h3 : ((eps : A)*(eps : A))*
      ((half*(↑eps⁻¹ : A))*(half*(↑eps⁻¹ : A)))=half*half := by
    have hcomm : Commute (eps : A) (half*(↑eps⁻¹ : A)) := by
      apply (hc (eps : A)).symm.mul_right
      exact (hei (eps : A)).symm
    have hm : (eps : A)*(half*(↑eps⁻¹ : A))=half := by
      rw [← mul_assoc,← (hc (eps : A)).eq,mul_assoc,Units.mul_inv,mul_one]
    calc
      _ = (eps : A)*((eps : A)*(half*(↑eps⁻¹ : A)))*(half*(↑eps⁻¹ : A)) := by noncomm_ring
      _ = (eps : A)*half*(half*(↑eps⁻¹ : A)) := by rw [hm]
      _ = half*((eps : A)*(half*(↑eps⁻¹ : A))) := by
        rw [← (hc (eps : A)).eq]
        noncomm_ring
      _ = _ := by rw [hm]
  change X*X+eta*((Z+d)*(Z+d))=(k : A)
  rw [hx,hz,h1,h2,heta,neg_mul,
    ← mul_assoc ((eps : A)*(eps : A))
      ((half*(↑eps⁻¹ : A))*(half*(↑eps⁻¹ : A))) ((T-W)*(T-W)),h3]
  calc
    _ = (half*half+half*half)*(T*W+W*T) := by noncomm_ring
    _ = (half*half+half*half+half*half+half*half)*(k : A) := by
      rw [hTW,hWT]
      noncomm_ring
    _ = _ := by rw [hhc,one_mul]

/-- Graph invariance, not an extra spectral hypothesis, supplies
both matrix equations. -/
theorem spectral (two eps k : Aˣ) (chi d alpha a b c Γ T Um Up : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (he : ∀ x : A, Commute (eps : A) x)
    (hei : ∀ x : A, Commute (↑eps⁻¹ : A) x)
    (htwo : (two : A)=1+1)
    (hh : ∀ x : A, Commute (↑two⁻¹ : A) x)
    (hd : ∀ x : A, Commute d x)
    (ha : ∀ x : A, Commute alpha x)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hU : Commute Um Up) (hb0 : Commute b Um) (hb1 : Commute b Up)
    (hquad : Um*Up=chi+(k : A)*b*b)
    (hΓ : Γ*Γ=1)
    (hUm : Um=a+alpha-(eps : A)*(c+d*b))
    (hUp : Up=a+alpha+(eps : A)*(c+d*b))
    (hS : invariant (S k b Um Up) T)
    (hJ : invariant (J k Γ) T) :
    let X := transferX (↑two⁻¹ : A) Γ T
    let Z := transferZ (↑two⁻¹ : A) (↑eps⁻¹ : A) Γ T d
    bracket X Z=0 ∧ bracket a Z+bracket X c+Z*b*X-X*b*Z=0 := by
  obtain ⟨hTW,hWT⟩ := grading_inverse k Γ T hΓ hk hJ
  let W := opposite Γ T
  let X := transferX (↑two⁻¹ : A) Γ T
  let Z := transferZ (↑two⁻¹ : A) (↑eps⁻¹ : A) Γ T d
  have hX : (two : A)*X=T+W := by
    change (two : A)*((↑two⁻¹ : A)*(T+W))=_
    rw [← mul_assoc,Units.mul_inv,one_mul]
  have hZ : (two : A)*(eps : A)*(Z+d)=T-W := by
    have hz : Z+d=(↑two⁻¹ : A)*(↑eps⁻¹ : A)*(T-W) := by
      simp [Z,transferZ,W]
    rw [hz]
    calc
      _ = ((two : A)*(↑two⁻¹ : A))*((eps : A)*(↑eps⁻¹ : A))*(T-W) := by
        calc
          _ = (two : A)*((eps : A)*(↑two⁻¹ : A))*(↑eps⁻¹ : A)*(T-W) := by noncomm_ring
          _ = _ := by rw [← (hh (eps : A)).eq]; noncomm_ring
      _ = _ := by rw [Units.mul_inv,Units.mul_inv,one_mul,one_mul]
  exact graph_spectral k eps two chi d alpha a b c X Z T W Um Up
    hk he htwo hd ha hab hac hbc hU hb0 hb1 hquad hTW hWT hX hZ hUm hUp
    (S_graph k b Um Up T hk hS)

end Brent.Paper2.Spectral.TransferFromGraph
