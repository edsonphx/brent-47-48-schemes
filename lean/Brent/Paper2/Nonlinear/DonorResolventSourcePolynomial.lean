import Brent.Paper2.Nonlinear.DonorResolventWordData
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! A division-free source factor of the original weighted resolvent.
The constant and leading coefficient products vanish by their matrix
zero patterns, while every graph coefficient remains unrestricted. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorResolventSourcePolynomial
open PhysicalSource DonorDivisionWords
variable {K : Type*} [Field K] [CharZero K]

def quadratic (c : Fin 3 → M4 (K:=K)) (x : K) : M4 (K:=K) :=
  c 0+x • c 1+x^2 • c 2

def productQuotient (c d : Fin 3 → M4 (K:=K)) (x : K) : M4 (K:=K) :=
  c 0*d 1+c 1*d 0+
    x • (c 0*d 2+c 1*d 1+c 2*d 0)+
    x^2 • (c 1*d 2+c 2*d 1)

theorem quadratic_product (c d : Fin 3 → M4 (K:=K)) (x : K)
    (h0 : c 0*d 0=0) (h2 : c 2*d 2=0) :
    quadratic c x*quadratic d x=x • productQuotient c d x := by
  simp only [quadratic,productQuotient,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,h0,h2,smul_zero]
  module

def jCoefficient (p : Base K) (n : Fin 3) : M4 (K:=K) :=
  let A := p.A
  let T := p.T
  let s := p.s
  let z := p.z
  let w := p.w
  let j5 := (A-T)*z-2*T
  let j6 := (A-T)*z+2*A
  let j12 := (T+1)*z+2
  let j13 := (T+1)*z+2*T
  let jU := PhysicalSource.L p+2*A*(T+1)*w
  let jV := PhysicalSource.L p+2*A*T*(T+1)*w
  let jC := z*PhysicalSource.L p-2*A*T*(T+1)*w*(z+2)
  let jD := z*PhysicalSource.L p-2*A*(T+1)*w*(z+2)
  let jB := (A-T)*(w+z)
  let jE := jB*(z+2)
  ![!![0, 0, 0, 0;
      0, 0, 0, -2*s*(z+w)*(A-T);
      0, 0, 0, 0;
      0, -2*s*jC, 0, 0],
    !![0, (1+T)*(z+w)*j5*j6, 2*A*T*j12*jU, -2*(1+T)*(z+w)*(A+T*s)*j5*j6;
      -(z+w)*(A-T), 0, -2*(T*(jB+2*A)+A*(jB-2*T)*s), -2*s*T*(z+w)*(A-T);
      2*T*j12*(z+w)*(z+2)*A*(A-T), -2*(1+T)*(z+w)*(z+2)*(T*j6+A*j5*s), 0, 4*(1+T)*s*z*(z+w)*(z+2)*(A-T)*(1+A)*(k p);
      -2*(A*j5*(jE+2*T*z)+T*(jE-2*A*z)*j6*s), -2*s*T*jD, -4*s*z*(1+A)*(k p)*(PhysicalSource.L p), 0],
    !![0, 0, 2*A*j13*jV, 0;
      0, 0, 0, 0;
      2*j13*(z+w)*(z+2)*A*(A-T), 0, 0, 0;
      0, 0, 0, 0]] n

def l0Coefficient (p : Base K) (n : Fin 3) : M4 (K:=K) :=
  let A := p.A
  let T := p.T
  let s := p.s
  let z := p.z
  let w := p.w
  let j5 := (A-T)*z-2*T
  let j6 := (A-T)*z+2*A
  let j12 := (T+1)*z+2
  let j13 := (T+1)*z+2*T
  let v0 := -2*z*w-z^2*w-4*T*w-6*T*z*w-2*T*z^2-2*T*z^2*w-
    2*T^2*z*w-T^2*z^2*w+4*A*w+4*A*z+2*A*z*w+2*A*z^2
  let v1 := -4*T^2*w-4*T^2*z-2*T^2*z*w-2*T^2*z^2+2*A*z*w+A*z^2*w+
    4*A*T*w+6*A*T*z*w+2*A*T*z^2+2*A*T*z^2*w+2*A*T^2*z*w+A*T^2*z^2*w
  let v2 := -2*T^2*w-2*T^2*z-2*A*w-A*z*w+4*A*T-2*A*T*w+2*A*T*z-
    2*A*T*z*w-2*A*T^2*w-A*T^2*z*w
  let v3 := 2*w+z*w-4*T+2*T*w-2*T*z+2*T*z*w+2*T^2*w+T^2*z*w+2*A*w+2*A*z
  ![!![0, 0, -s*(2*w+2*z+z*w+2*T*w+T*z*w)*(G p), 0;
      0, 0, 0, 0;
      s*z*j13*(z+w)*(z+2)*(A-T), 0, 0, 0;
      0, 0, 0, 0],
    !![0, -4*(1+T)*s*z*(z+w)*(z+2)*(1+A)*(k p)*(G p), -s*(2*w+z*w+2*T*w+2*T*z+T*z*w)*(G p), (1+T)*(s-1)*(z+w)*(z+2)*(G p);
      4*s*z*(z+w)*(z+2)*(A-T)*(1+A)*(k p), 0, A*j5*v0+j6*v1*s, j12*(z+w)*(z+2)*j13*A*(A-T);
      s*z*j12*(z+w)*(z+2)*(A-T), (1+T)*z*(z+w)*(z+2)*(2*T+T*z-A*z+j6*s)*(G p), 0, 0;
      z*(z+2)*(v2+A*v3*s), -z*(z+2)*j12*(w-2*T+T*w)*A*(G p), z*(G p), 0],
    !![0, 0, 0, 0;
      0, 0, 0, j12*(z+w)*(z+2)*j13*A*(A-T);
      0, 0, 0, 0;
      0, -z*(z+2)*j13*(-2+w+T*w)*A*(G p), 0, 0]] n

def l1Coefficient (p : Base K) (n : Fin 3) : M4 (K:=K) :=
  let A := p.A
  let T := p.T
  let s := p.s
  let z := p.z
  let w := p.w
  let j5 := (A-T)*z-2*T
  let j6 := (A-T)*z+2*A
  let j12 := (T+1)*z+2
  let j13 := (T+1)*z+2*T
  let jU := PhysicalSource.L p+2*A*(T+1)*w
  let jV := PhysicalSource.L p+2*A*T*(T+1)*w
  let jC := z*PhysicalSource.L p-2*A*T*(T+1)*w*(z+2)
  let jD := z*PhysicalSource.L p-2*A*(T+1)*w*(z+2)
  let jB := (A-T)*(w+z)
  let jE := jB*(z+2)
  ![!![0, 0, s*(z+2)*w*(A-T)*(G p), 0;
      0, 0, 0, 0;
      -s*z*(z+2)*jU, 0, 0, 0;
      0, 0, 0, 0],
    !![0, 4*s*z*(z+2)*w*(A-T)*(1+A)*(k p)*(G p), s*(z+2)*w*(A-T)*(G p), -(2*T*w+T*z*w+T*z^2-2*A*w-2*A*z-A*z*w-A*z^2+(jE-2*A*z)*s)*(G p);
      4*(1+T)*s*z*(z+2)*w*A*(1+A)*(k p), 0, -(1+T)*(s-1)*(z+2)*w*A*j5*j6, -A*j12*jC;
      -s*z*(z+2)*jV, -z*(z+2)*(G p)*(-j5*(jB+2*A)+(jB-2*T)*j6*s), 0, -z*(G p);
      -(1+T)*z*(z+2)*w*A*(T*z-2*A-A*z+j5*s), z*(z+2)*j12*w*A*(A-T)*(G p), 0, 0],
    !![0, 0, 0, 0;
      0, 0, 0, -A*j13*jD;
      0, 0, 0, 0;
      0, z*(z+2)*j13*w*A*(A-T)*(G p), 0, 0]] n

def lCoefficient (p : Base K) (d : Fin 2) (n : Fin 3) : M4 (K:=K) :=
  if d=0 then l0Coefficient p n else l1Coefficient p n

def lWord (p : Base K) (d : Fin 2) : M4 (K:=K) :=
  if d=0 then L0Red p else L1Red p

theorem j_evaluation (p : Base K) : JRed p=quadratic (jCoefficient p) p.r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JRed,jCoefficient,quadratic,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;> ring

theorem l0_evaluation (p : Base K) :
    L0Red p=quadratic (l0Coefficient p) p.r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L0Red,l0Coefficient,quadratic,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;> ring

theorem l1_evaluation (p : Base K) :
    L1Red p=quadratic (l1Coefficient p) p.r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L1Red,l1Coefficient,quadratic,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;> ring

theorem l_evaluation (p : Base K) (d : Fin 2) :
    lWord p d=quadratic (lCoefficient p d) p.r := by
  fin_cases d
  · simpa [lWord,lCoefficient] using l0_evaluation p
  · simpa [lWord,lCoefficient] using l1_evaluation p

theorem constant_product_zero (p : Base K) (d : Fin 2) :
    jCoefficient p 0*lCoefficient p d 0=0 := by
  ext i j
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      Matrix.mul_apply,Fin.sum_univ_four]

theorem leading_product_zero (p : Base K) (d : Fin 2) :
    jCoefficient p 2*lCoefficient p d 2=0 := by
  ext i j
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      Matrix.mul_apply,Fin.sum_univ_four]

def quotient (p : Base K) (d : Fin 2) : M4 (K:=K) :=
  productQuotient (jCoefficient p) (lCoefficient p d) p.r

theorem product_factor (p : Base K) (d : Fin 2) :
    JRed p*lWord p d=p.r • quotient p d := by
  rw [j_evaluation,l_evaluation]
  exact quadratic_product _ _ _ (constant_product_zero p d) (leading_product_zero p d)

theorem weighted_product_factor (p : Base K) (D N : K) :
    JRed p*(D • L1Red p-N • L0Red p)=
      p.r • (D • quotient p 1-N • quotient p 0) := by
  have h0 := product_factor p 0
  have h1 := product_factor p 1
  change JRed p*L0Red p=p.r • quotient p 0 at h0
  change JRed p*L1Red p=p.r • quotient p 1 at h1
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,h1,h0]
  module

theorem weighted_word_factor (p : Base K) (D N : K) (B : M4 (K:=K)) :
    JRed p*(D • L1Red p-N • L0Red p)*B=
      p.r • ((D • quotient p 1-N • quotient p 0)*B) := by
  rw [weighted_product_factor,Matrix.smul_mul]

end Brent.Paper2.Nonlinear.Receiving.DonorResolventSourcePolynomial
