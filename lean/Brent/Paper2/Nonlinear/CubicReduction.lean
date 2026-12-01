import Brent.Paper2.Nonlinear.OddJetCoefficient

/-! Exact degree-three normal form in the two ruling coordinates.
The two charts use the same leading mixed monomial c²d, and the
opposite pure cubic has to be eliminated by an exact identity.
The reduction identity is a ring identity, not a test on points. -/
namespace Brent.Paper2.Nonlinear.CubicReduction

open scoped BigOperators

structure Coeff (R : Type*) where
  c : R
  d : R
  cc : R
  cd : R
  dd : R
  ccc : R
  ccd : R
  cdd : R
  ddd : R

variable {R : Type*} [CommRing R]

def eval (n : Coeff R) (c d : R) : R :=
  n.c*c+n.d*d+n.cc*c^2+n.cd*c*d+n.dd*d^2+
    n.ccc*c^3+n.ccd*c^2*d+n.cdd*c*d^2+n.ddd*d^3

def subtractMultiple (n q : Coeff R) (k : R) : Coeff R :=
  ⟨n.c-k*q.c,n.d-k*q.d,n.cc-k*q.cc,n.cd-k*q.cd,n.dd-k*q.dd,
    n.ccc-k*q.ccc,n.ccd-k*q.ccd,n.cdd-k*q.cdd,n.ddd-k*q.ddd⟩

theorem exact_reduction (n q : Coeff R) (k c d : R) :
    eval n c d=k*eval q c d+eval (subtractMultiple n q k) c d := by
  unfold eval subtractMultiple
  ring

theorem on_cubic (n q : Coeff R) (k c d : R) (hq : eval q c d=0) :
    eval n c d=eval (subtractMultiple n q k) c d := by
  rw [exact_reduction n q k c d,hq,mul_zero,zero_add]

def mapCoeff {S : Type*} [CommRing S] (f : R →+* S) (n : Coeff R) : Coeff S :=
  ⟨f n.c,f n.d,f n.cc,f n.cd,f n.dd,f n.ccc,f n.ccd,f n.cdd,f n.ddd⟩

theorem map_eval {S : Type*} [CommRing S] (f : R →+* S)
    (n : Coeff R) (c d : R) :
    f (eval n c d)=eval (mapCoeff f n) (f c) (f d) := by
  simp [eval,mapCoeff]

theorem map_reduction {S : Type*} [CommRing S] (f : R →+* S)
    (n q : Coeff R) (k : R) :
    mapCoeff f (subtractMultiple n q k)=
      subtractMultiple (mapCoeff f n) (mapCoeff f q) (f k) := by
  cases n; cases q
  simp [mapCoeff,subtractMultiple]

def vector (n : Coeff R) (ch : Nat) : Fin 7 → R :=
  ![n.c,n.d,n.cc,n.cd,n.dd,if ch=0 then n.ccc else n.ddd,n.cdd]

theorem left_basis (n : Coeff R) (c d : R) (hm : n.ccd=0)
    (ho : n.ddd=0) :
    eval n c d=∑ k : Fin 7, vector n 0 k*OddJetCoefficient.mon c d 0 k := by
  simp [eval,vector,OddJetCoefficient.mon,Fin.sum_univ_succ,hm,ho] <;> ring

theorem right_basis (n : Coeff R) (c d : R) (hm : n.ccd=0)
    (ho : n.ccc=0) :
    eval n c d=∑ k : Fin 7, vector n 1 k*OddJetCoefficient.mon c d 1 k := by
  simp [eval,vector,OddJetCoefficient.mon,Fin.sum_univ_succ,hm,ho] <;> ring

section Field
variable {K : Type*} [Field K]

def reduce (n q : Coeff K) : Coeff K :=
  subtractMultiple n q (n.ccd/q.ccd)

theorem leading_zero (n q : Coeff K) (hq : q.ccd≠0) :
    (reduce n q).ccd=0 := by
  change n.ccd-(n.ccd/q.ccd)*q.ccd=0
  rw [div_mul_cancel₀ _ hq,sub_self]

theorem eval_reduce (n q : Coeff K) (c d : K) (hq : eval q c d=0) :
    eval n c d=eval (reduce n q) c d :=
  on_cubic n q (n.ccd/q.ccd) c d hq

theorem left_reduced_zero (n q : Coeff K) (c d : K)
    (hunit : q.ccd≠0) (hq : eval q c d=0)
    (ho : (reduce n q).ddd=0) (hz : vector (reduce n q) 0=0) :
    eval n c d=0 := by
  rw [eval_reduce n q c d hq,left_basis _ _ _ (leading_zero n q hunit) ho,hz]
  simp

theorem right_reduced_zero (n q : Coeff K) (c d : K)
    (hunit : q.ccd≠0) (hq : eval q c d=0)
    (ho : (reduce n q).ccc=0) (hz : vector (reduce n q) 1=0) :
    eval n c d=0 := by
  rw [eval_reduce n q c d hq,right_basis _ _ _ (leading_zero n q hunit) ho,hz]
  simp

end Field
end Brent.Paper2.Nonlinear.CubicReduction
