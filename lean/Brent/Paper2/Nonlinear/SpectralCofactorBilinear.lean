import Brent.Paper2.Nonlinear.ActualSpectralReferenceDet

/-! Exact cofactor compression for the outstanding spectral trace.
A symmetric bidegree-(3,3) polynomial with zero diagonal has a
symmetric bilinear quotient after removing (x-y)^2. The proof
extracts all seven coefficients of the diagonal polynomial.
It requires neither irreducibility nor a modular sample. -/
namespace Brent.Paper2.Nonlinear.SpectralCofactorBilinear
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

abbrev Coeff := Matrix (Fin 4) (Fin 4) K

def evaluate (B : Coeff (K:=K)) (x y : K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, B i j*x^i.val*y^j.val

def diagonal (B : Coeff (K:=K)) : Polynomial K :=
  ∑ i : Fin 4, ∑ j : Fin 4, Polynomial.C (B i j)*Polynomial.X^(i.val+j.val)

theorem diagonal_eval (B : Coeff (K:=K)) (x : K) :
    (diagonal B).eval x=evaluate B x x := by
  simp [diagonal,evaluate,Polynomial.eval_finset_sum,pow_add,mul_assoc]

theorem diagonal_zero (B : Coeff (K:=K)) (h : ∀ x : K, evaluate B x x=0) :
    diagonal B=0 := by
  apply Polynomial.eq_zero_of_infinite_eval_zero
  intro x
  rw [diagonal_eval,h]

theorem diagonal_coeff (B : Coeff (K:=K)) (n : Nat) :
    (diagonal B).coeff n=
      ∑ i : Fin 4, ∑ j : Fin 4,
        if i.val+j.val=n then B i j else 0 := by
  simp [diagonal,Polynomial.coeff_sum,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,eq_comm]

theorem symmetric_factor (B : Coeff (K:=K))
    (hs : ∀ i j, B i j=B j i) (hz : diagonal B=0) (x y : K) :
    evaluate B x y=(x-y)^2*(B 0 2+B 0 3*(x+y)+B 1 3*x*y) := by
  have h (n : Nat) := congrArg (fun p : Polynomial K => p.coeff n) hz
  simp only [diagonal_coeff,Polynomial.coeff_zero] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  norm_num [Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
  have a10 := hs 1 0
  have a20 := hs 2 0
  have a30 := hs 3 0
  have a21 := hs 2 1
  have a31 := hs 3 1
  have a32 := hs 3 2
  have h01 : B 0 1=0 := by linear_combination (h1-a10)/2
  have h11 : B 1 1= -2*B 0 2 := by linear_combination h2-a20
  have h12 : B 1 2= -B 0 3 := by linear_combination (h3-a21-a30)/2
  have h22 : B 2 2= -2*B 1 3 := by linear_combination h4-a31
  have h23 : B 2 3=0 := by linear_combination (h5-a32)/2
  simp only [evaluate,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    pow_zero,one_mul,mul_one,a10,a20,a30,a21,a31,a32,h0,h01,
    h11,h12,h22,h23,h6,zero_mul,mul_zero,zero_add,add_zero]
  ring

/-- A single graph ratio specifies the two necessary coefficient
equalities for the entire two-root trace. No evaluation rank is
used. The bilinear quotient must be proportional to the actual
Mobius relation x+y+g+p(xy+a). -/
theorem vanishes_on_ruling (B : Coeff (K:=K))
    (hs : ∀ i j, B i j=B j i) (hz : diagonal B=0)
    (a g p x y : K) (h0 : B 0 2=(g+p*a)*B 0 3)
    (h1 : B 1 3=p*B 0 3)
    (hr : x+y+g+p*(x*y+a)=0) :
    evaluate B x y=0 := by
  rw [symmetric_factor B hs hz,h0,h1]
  have hb : (g+p*a)*B 0 3+B 0 3*(x+y)+p*B 0 3*x*y=
      B 0 3*(x+y+g+p*(x*y+a)) := by ring
  rw [hb,hr,mul_zero,mul_zero]

/-- Two explicit coefficients are sufficient to test the
proportionality; the remaining thirteen are forced by symmetry
and the seven diagonal coefficient equations. -/
theorem ruling_factor (B : Coeff (K:=K))
    (hs : ∀ i j, B i j=B j i) (hz : diagonal B=0)
    (a g p x y : K) (h0 : B 0 2=(g+p*a)*B 0 3)
    (h1 : B 1 3=p*B 0 3) :
    evaluate B x y=(x-y)^2*B 0 3*(x+y+g+p*(x*y+a)) := by
  rw [symmetric_factor B hs hz,h0,h1]
  ring

end Brent.Paper2.Nonlinear.SpectralCofactorBilinear
