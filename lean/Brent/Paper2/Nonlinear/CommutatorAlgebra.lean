import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Universal full-matrix identities supplying the nonlinear
coefficient rows. These are valid over the cubic quotient itself
and do not require simultaneous diagonalization. -/
namespace Brent.Paper2.Nonlinear.CommutatorIdentities

section Ring
variable {S : Type*} [Ring S]

def bracket (a b : S) := a*b-b*a

def cross (H J N : S) := H*J*N-N*J*H

theorem root_swap (Hl Hm Jl Jm N q r : S)
    (hq : ∀ x : S, Commute q x) (hr : ∀ x : S, Commute r x)
    (h1 : Jl*Hl=q) (h2 : Hl*Jl=q)
    (h3 : Hm*Jm=r) (h4 : Jm*Hm=r) :
    (Hm*Jl)*cross Hl Jm N*(Jl*Hm)= -(q*r)*cross Hm Jl N := by
  have hleft : Hm*Jl*Hl*Jm*N*Jl*Hm=q*r*N*Jl*Hm := by
    calc
      _ = Hm*(Jl*Hl)*Jm*N*Jl*Hm := by noncomm_ring
      _ = q*(Hm*Jm)*N*Jl*Hm := by rw [h1,← (hq Hm).eq]; noncomm_ring
      _ = _ := by rw [h3]
  have hright : Hm*Jl*N*Jm*Hl*Jl*Hm=q*r*Hm*Jl*N := by
    calc
      _ = Hm*Jl*N*Jm*(Hl*Jl)*Hm := by noncomm_ring
      _ = q*(Hm*Jl*N)*(Jm*Hm) := by
        rw [h2]
        calc
          _ = (Hm*Jl*N*Jm)*q*Hm := by noncomm_ring
          _ = _ := by rw [← (hq (Hm*Jl*N*Jm)).eq]; noncomm_ring
      _ = _ := by rw [h4,mul_assoc q,← (hr (Hm*Jl*N)).eq]; noncomm_ring
  unfold cross
  calc
    _ = Hm*Jl*Hl*Jm*N*Jl*Hm-Hm*Jl*N*Jm*Hl*Jl*Hm := by noncomm_ring
    _ = _ := by rw [hleft,hright]; noncomm_ring

theorem cross_normalized (H J N : S) :
    cross H J N*J=bracket (H*J) (N*J) := by
  unfold cross bracket
  noncomm_ring

def odd (N2 N3 J : S) := N2*J*N3-N3*J*N2

theorem odd_normalized (N2 N3 J : S) :
    odd N2 N3 J*J=bracket (N2*J) (N3*J) := by
  unfold odd bracket
  noncomm_ring

theorem commutes_bracket (A B C : S) (hB : Commute A B) (hC : Commute A C) :
    Commute A (bracket B C) :=
  (hB.mul_right hC).sub_right (hC.mul_right hB)

/-- Swap row of the odd coefficient operator: no division other than
the chosen unit reference A=Hm*Jl. -/
theorem odd_swap (N2 N3 Jl Jm Hm r : S) (a : Sˣ)
    (ha : (a : S)=Hm*Jl) (hr : ∀ x : S, Commute r x)
    (hJ : Jm*Hm=r)
    (h2 : Commute (a : S) (N2*Jl))
    (h3 : Commute (a : S) (N3*Jl)) :
    r*odd N2 N3 Jl=(a : S)*odd N2 N3 Jm := by
  have hJa : Jm*(a : S)=r*Jl := by rw [ha,← mul_assoc,hJ]
  have hj : Jm=r*Jl*(↑a⁻¹ : S) := by
    rw [← hJa,mul_assoc,Units.mul_inv,mul_one]
  have hprod (N M : S) (hN : Commute (a : S) (N*Jl)) :
      (a : S)*(N*Jm*M)=r*(N*Jl*M) := by
    rw [hj]
    calc
      _ = ((a : S)*N)*r*Jl*(↑a⁻¹ : S)*M := by noncomm_ring
      _ = r*((a : S)*(N*Jl))*(↑a⁻¹ : S)*M := by
        rw [← (hr ((a : S)*N)).eq]
        noncomm_ring
      _ = r*(N*Jl)*((a : S)*(↑a⁻¹ : S))*M := by rw [hN.eq]; noncomm_ring
      _ = _ := by rw [Units.mul_inv,mul_one]; noncomm_ring
  unfold odd
  rw [mul_sub,mul_sub,hprod N2 N3 h2,hprod N3 N2 h3]

/-- Common donor multiplier at infinity. The middle inverse belongs
to the commuting donor algebra, so the cubic leading commutator is
zero without a modular test. -/
theorem donor_infinity (D2 D3 E M : S)
    (h23 : Commute D2 D3) (h2 : Commute D2 E) (h3 : Commute D3 E) :
    D2*E*D3*M=D3*E*D2*M := by
  calc
    _ = E*(D2*D3)*M := by rw [h2.eq]; noncomm_ring
    _ = E*(D3*D2)*M := by rw [h23.eq]
    _ = _ := by rw [h3.eq]; noncomm_ring

end Ring

section Matrix
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

theorem trace_row (A B C : Matrix n n K) (h : Commute A B) (i : Nat) :
    Matrix.trace (A^i*bracket B C)=0 := by
  unfold bracket
  rw [Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero]
  calc
    _ = Matrix.trace (B*(A^i*C)) := by
      rw [← Matrix.mul_assoc,(h.pow_left i).eq,Matrix.mul_assoc]
    _ = Matrix.trace ((A^i*C)*B) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

end Matrix
end Brent.Paper2.Nonlinear.CommutatorIdentities
