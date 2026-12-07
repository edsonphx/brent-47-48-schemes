import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Symbolic root-free identities from even/euclid190.py. These
are the actual generic ruling equations, not sampled identities. -/
namespace Brent.Paper2.Nonlinear.RulingEuclid
variable {R : Type*} [CommRing R]

def Q (A c m : R) := m*m+c*m-A
def P (p₀ p₁ m : R) := p₀+p₁*m
def J (j₀ j₁ m : R) := m*m-j₁*m-j₀
def f (A c p₀ p₁ j₀ j₁ b e m : R) :=
  Q A c m*J j₀ j₁ m+P p₀ p₁ m*(b+e*m)

def T₀ (A c b e m : R) := b*(m+c)+A*e
def T₁ (b e m : R) := b+e*m
def U₀ (A c p₁ j₁ b e m : R) := (m-j₁)*Q A c m+p₁*T₁ b e m
def U₁ (A c m : R) := Q A c m

theorem T_identity (A c b e m l : R) :
    (l-m)*(T₀ A c b e m+l*T₁ b e m)=
      (-b-e*l)*Q A c m+Q A c l*T₁ b e m := by
  unfold T₀ T₁ Q
  ring

theorem U_identity (A c p₀ p₁ j₀ j₁ b e m l : R) :
    (l-m)*(U₀ A c p₁ j₁ b e m+l*U₁ A c m)=
      J j₀ j₁ l*Q A c m+P p₀ p₁ l*T₁ b e m-
        f A c p₀ p₁ j₀ j₁ b e m := by
  unfold U₀ U₁ f J Q P T₁
  ring

theorem ruling_identity (A c p₀ p₁ j₀ j₁ b e m l u : R)
    (hf : f A c p₀ p₁ j₀ j₁ b e m=0) :
    (l-m)*(T₀ A c b e m+l*T₁ b e m+
      u*(U₀ A c p₁ j₁ b e m+l*U₁ A c m))=
      (-b-e*l+u*J j₀ j₁ l)*Q A c m+
      (Q A c l+u*P p₀ p₁ l)*T₁ b e m := by
  rw [mul_add,← mul_assoc, mul_comm (l-m) u,mul_assoc,T_identity,U_identity,hf,sub_zero]
  ring

def B₀ (A c β d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![d,-A*β;-β,d+c*β]
def B₁ (p₀ p₁ β : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-β*p₁,β*p₀;0,0]
def pb (B : Matrix (Fin 2) (Fin 2) R) (l : R) :=
  B 0 1+(B 1 1-B 0 0)*l-B 1 0*l*l

theorem multiplier (A c β d p₀ p₁ u l : R) :
    pb (B₀ A c β d+u • B₁ p₀ p₁ β) l=
      β*(Q A c l+u*P p₀ p₁ l) := by
  simp [pb,B₀,B₁,Q,P]
  ring

theorem row_multiplier (B : Matrix (Fin 2) (Fin 2) R) (l z₀ z₁ : R) :
    (B 0 0*z₀+B 0 1*z₁)+l*(B 1 0*z₀+B 1 1*z₁)=
      (B 0 0+l*B 1 0)*(z₀+l*z₁)+pb B l*z₁ := by
  unfold pb
  ring

end Brent.Paper2.Nonlinear.RulingEuclid
