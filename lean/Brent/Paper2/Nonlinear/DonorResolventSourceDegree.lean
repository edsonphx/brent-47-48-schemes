import Brent.Paper2.Nonlinear.DonorResolventSourcePolynomial

/-! Explicit quadratic source representations of the original resolvent
quotient. The graph coordinates stay fixed in both representations. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorResolventSourceDegree
open PhysicalSource DonorResolventSourcePolynomial
variable {K : Type*} [Field K] [CharZero K]

def sourceAt (p : Base K) (s r : K) : Base K := {p with s:=s,r:=r}

@[simp] theorem sourceAt_self (p : Base K) : sourceAt p p.s p.r=p := by
  cases p
  rfl

private theorem graph_G (p : Base K) (s r : K) : G (sourceAt p s r)=G p := rfl
private theorem graph_k (p : Base K) (s r : K) : k (sourceAt p s r)=k p := rfl
private theorem graph_L (p : Base K) (s r : K) :
    PhysicalSource.L (sourceAt p s r)=PhysicalSource.L p := rfl

theorem jCoefficient_second_constant (p : Base K) (r : K) (n : Fin 3) :
    jCoefficient (sourceAt p p.s r) n=jCoefficient p n := rfl

theorem lCoefficient_second_constant (p : Base K) (r : K) (d : Fin 2) (n : Fin 3) :
    lCoefficient (sourceAt p p.s r) d n=lCoefficient p d n := rfl

-- Keep the graph parameters opaque until their exact invariance equations
-- have been applied; unfolding sourceAt first hides those redexes.
set_option maxHeartbeats 2000000 in
theorem jCoefficient_first_affine (p : Base K) (s : K) (n : Fin 3) :
    jCoefficient (sourceAt p s p.r) n=
      jCoefficient (sourceAt p 0 p.r) n+
        s • (jCoefficient (sourceAt p 1 p.r) n-jCoefficient (sourceAt p 0 p.r) n) := by
  fin_cases n
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [jCoefficient,graph_G,graph_k,graph_L] <;>
      simp [sourceAt,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 2000000 in
theorem lCoefficient_first_affine (p : Base K) (s : K) (d : Fin 2) (n : Fin 3) :
    lCoefficient (sourceAt p s p.r) d n=
      lCoefficient (sourceAt p 0 p.r) d n+
        s • (lCoefficient (sourceAt p 1 p.r) d n-lCoefficient (sourceAt p 0 p.r) d n) := by
  fin_cases d
  · change l0Coefficient (sourceAt p s p.r) n =
        l0Coefficient (sourceAt p 0 p.r) n +
          s • (l0Coefficient (sourceAt p 1 p.r) n - l0Coefficient (sourceAt p 0 p.r) n)
    fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [l0Coefficient,graph_G,graph_k,graph_L] <;>
      simp [sourceAt,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
  · change l1Coefficient (sourceAt p s p.r) n =
        l1Coefficient (sourceAt p 0 p.r) n +
          s • (l1Coefficient (sourceAt p 1 p.r) n - l1Coefficient (sourceAt p 0 p.r) n)
    fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [l1Coefficient,graph_G,graph_k,graph_L] <;>
      simp [sourceAt,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- Bilinearity of the explicit quotient in its two coefficient vectors. -/
theorem productQuotient_affine (c c' d d' : Fin 3 → M4 (K:=K)) (r s : K) :
    productQuotient (fun n => c n+s • c' n) (fun n => d n+s • d' n) r=
      productQuotient c d r+
        s • (productQuotient c d' r+productQuotient c' d r)+
        s^2 • productQuotient c' d' r := by
  simp only [productQuotient,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

def firstCoefficients (p : Base K) (d : Fin 2) : Fin 3 → M4 (K:=K) :=
  let c0 := jCoefficient (sourceAt p 0 p.r)
  let c1 := fun n => jCoefficient (sourceAt p 1 p.r) n-c0 n
  let d0 := lCoefficient (sourceAt p 0 p.r) d
  let d1 := fun n => lCoefficient (sourceAt p 1 p.r) d n-d0 n
  ![productQuotient c0 d0 p.r,
    productQuotient c0 d1 p.r+productQuotient c1 d0 p.r,
    productQuotient c1 d1 p.r]

def secondCoefficients (p : Base K) (d : Fin 2) : Fin 3 → M4 (K:=K) :=
  let c := jCoefficient p
  let e := lCoefficient p d
  ![c 0*e 1+c 1*e 0,c 0*e 2+c 1*e 1+c 2*e 0,c 1*e 2+c 2*e 1]

theorem quotient_first (p : Base K) (d : Fin 2) (s : K) :
    quotient (sourceAt p s p.r) d=quadratic (firstCoefficients p d) s := by
  have hc : jCoefficient (sourceAt p s p.r)=fun n =>
      jCoefficient (sourceAt p 0 p.r) n+
        s • (jCoefficient (sourceAt p 1 p.r) n-jCoefficient (sourceAt p 0 p.r) n) := by
    funext n
    exact jCoefficient_first_affine p s n
  have hd : lCoefficient (sourceAt p s p.r) d=fun n =>
      lCoefficient (sourceAt p 0 p.r) d n+
        s • (lCoefficient (sourceAt p 1 p.r) d n-lCoefficient (sourceAt p 0 p.r) d n) := by
    funext n
    exact lCoefficient_first_affine p s d n
  change productQuotient (jCoefficient (sourceAt p s p.r))
    (lCoefficient (sourceAt p s p.r) d) p.r=_
  rw [hc,hd]
  exact productQuotient_affine _ _ _ _ _ _

theorem quotient_second (p : Base K) (d : Fin 2) (r : K) :
    quotient (sourceAt p p.s r) d=quadratic (secondCoefficients p d) r := by
  rfl

end Brent.Paper2.Nonlinear.Receiving.DonorResolventSourceDegree
