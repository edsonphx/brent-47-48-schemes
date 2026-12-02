import Brent.Paper2.Nonlinear.ActualNumerators
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! Actual donor-only leading equation (C195-I, section 2).
The proof works over the full characteristic-zero source field.
It binds the common donor multiplier and affine reference inverse
before using the universal donor commutator identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddInfinity
open PhysicalSource ActualNumerators
open DonorCompatibility (normD commute_smul commute_one commute_inverse commute_L)
open PhysicalReference (refU refR refA refJ0 refJ1 refS refB)
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def donorMix (s : Source K) (p : Fin 4 → K) (h : Fin 2) : M8 (K:=K) :=
  if h=0 then p 1 • normD s 2+p 2 • normD s 3
  else p 3 • normD s 2-p 1 • normD s 3

theorem commute_mix (s : Source K) (p : Fin 4 → K) (h : Fin 2)
    (A : M8 (K:=K))
    (h2 : Commute A (normD s 2)) (h3 : Commute A (normD s 3)) :
    Commute A (donorMix s p h) := by
  fin_cases h
  · simpa [donorMix] using
      (commute_smul A _ (p 1) h2).add_right
        (commute_smul A _ (p 2) h3)
  · simpa [donorMix] using
      (commute_smul A _ (p 3) h2).sub_right
        (commute_smul A _ (p 1) h3)

theorem donorMix_binding (s : Source K) (p : Fin 4 → K) (h : Fin 2)
    (hd : (D s.base.physical 1).det≠0) :
    donorMix s p h*D s.base.physical 1=
      (if h=0 then p 1 • D s.base.physical 2+p 2 • D s.base.physical 3
       else p 3 • D s.base.physical 2-p 1 • D s.base.physical 3) := by
  fin_cases h <;>
    simp [donorMix,normD,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
      mul_assoc,inv_left _ hd]

/-- The pure leading odd matrix after imposing the homogeneous
scalar equation. No finite-chart value of the odd denominator is
assumed nonzero here. -/
def leading (s : Source K) (v : Input K) (l m c d : K) (h : Fin 2) : M8 (K:=K) :=
  c • oddCoefficient s v (mixLeft s l m) h+
    d • oddCoefficient s v (mixRight s l m) h

def combined (s : Source K) (l m c d : K) (j : Fin 4) : K :=
  c*mixLeft s l m j+d*mixRight s l m j

def leadingNorm (s : Source K) (v : Input K) (l m c d : K) (h : Fin 2) : M8 (K:=K) :=
  L s v*donorMix s (combined s l m c d) h

theorem leading_binding (s : Source K) (v : Input K) (l m c d : K)
    (h : Fin 2) (hd : (D s.base.physical 1).det≠0)
    (hq : combined s l m c d 0=0) :
    leading s v l m c d h=
      leadingNorm s v l m c d h*D s.base.physical 1 := by
  have hsplit :
      leading s v l m c d h=
        combined s l m c d 0 • R s.base.physical (oddIndex h)+
        L s v*(donorMix s (combined s l m c d) h*D s.base.physical 1) := by
    rw [donorMix_binding _ _ _ hd]
    fin_cases h <;>
      simp only [leading,oddCoefficient,oddIndex,Fin.isValue,
        show (1 : Fin 2)≠0 by decide,if_true,if_false,combined,
        smul_add,smul_sub,smul_smul,Matrix.mul_add,Matrix.mul_sub,
        Matrix.mul_smul] <;> module
  rw [hsplit,hq,zero_smul,zero_add,leadingNorm,mul_assoc]

theorem normalized_commutes (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (l m c d : K) :
    Commute (leadingNorm s v l m c d 0) (leadingNorm s v l m c d 1) ∧
    ∀ h : Fin 2, Commute (leadingNorm s v l m c d h) (X s.base) := by
  let P := combined s l m c d
  let B := donorMix s P
  have hD (i j : Fin 4) : Commute (normD s i) (normD s j) :=
    DonorAlgebra.physical_commutes s.base.physical u hδ i j
  have hX : normD s 0=X s.base := by simp [normD,X,cache_eq]
  have hBX (h : Fin 2) : Commute (B h) (X s.base) := by
    rw [← hX]
    exact (commute_mix s P h _ (hD 0 2) (hD 0 3)).symm
  have hBL (h : Fin 2) : Commute (B h) (L s v) :=
    commute_L s v _ hS (hBX h)
  have hBB : Commute (B 0) (B 1) :=
    commute_mix s P 1 _
      (commute_mix s P 0 _ (hD 2 2) (hD 2 3)).symm
      (commute_mix s P 0 _ (hD 3 2) (hD 3 3)).symm
  have hLX : Commute (L s v) (X s.base) :=
    (commute_L s v _ hS (Commute.refl _)).symm
  constructor
  · change Commute (L s v*B 0) (L s v*B 1)
    exact (((Commute.refl (L s v)).mul_right (hBL 1).symm).symm.mul_right
      ((hBL 0).mul_right hBB).symm).symm
  · intro h
    change Commute (L s v*B h) (X s.base)
    exact (hLX.symm.mul_right (hBX h).symm).symm

def resolventNorm (b : GraphBase K) (x : K) : M8 (K:=K) :=
  Q b*inv (shift (X b) x)

theorem resolventNorm_commutes (b : GraphBase K) (x : K) (A : M8 (K:=K))
    (hs : (shift (X b) x).det≠0) (hX : Commute A (X b)) :
    Commute A (resolventNorm b x) := by
  have hQ : Commute A (Q b) := by
    rw [Q,cache_eq]
    exact ((hX.mul_right hX).sub_right
      (commute_smul A _ _ hX)).sub_right
      (commute_smul A 1 _ (commute_one A))
  have hshift : Commute A (shift (X b) x) := by
    unfold shift
    exact hX.add_right (commute_smul A 1 x (commute_one A))
  exact hQ.mul_right (commute_inverse A _ hs hshift)

theorem resolventNorm_unit (b : GraphBase K) (x : K)
    (hQ : (Q b).det≠0) (hs : (shift (X b) x).det≠0) :
    (resolventNorm b x).det≠0 := by
  have hi := congrArg Matrix.det (inv_right (shift (X b) x) hs)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  unfold resolventNorm
  rw [Matrix.det_mul]
  exact mul_ne_zero hQ (fun hz => by rw [hz,mul_zero] at hi; exact zero_ne_one hi)

theorem leading_inverse (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hQ : (Q b).det≠0) (hs : (shift (X b) x).det≠0) :
    D b.physical 1*refJ1 b x=refB b x • inv (resolventNorm b x) := by
  have hquad := ActualAffineInverse.actual_quadratic b u x hd hc hr hR hL
  have hj : refU b x*refJ1 b x=refB b x • (1 : M8) := by
    rw [refJ1,cache_eq,← mul_assoc]
    change refA b x*(refS b x • (1 : M8)-refA b x)=_
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,hquad]
    abel
  have hu : refU b x=resolventNorm b x*D b.physical 1 :=
    (PhysicalReference.resolvent_binding b u hd x hL hs).symm
  rw [hu,mul_assoc] at hj
  calc
    _ = inv (resolventNorm b x)*
        (resolventNorm b x*(D b.physical 1*refJ1 b x)) := by
      rw [← mul_assoc,inv_left _ (resolventNorm_unit b x hQ hs),one_mul]
    _ = _ := by rw [hj,Matrix.mul_smul,Matrix.mul_one]

/-- Actual cubic leading commutator at infinity, for either
reference x. The homogeneous scalar equation is the only condition
on (c,d); the cubic relation is used separately when reducing. -/
theorem actual_infinity (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (l m c d x : K)
    (hd : (D s.base.physical 1).det≠0) (hc : cgDen s.base.physical≠0)
    (hr : s.base.r≠0) (hR : (refR s.base x).det≠0)
    (hL : (ActualAffineInverse.Lfull s.base x).det≠0)
    (hQ : (Q s.base).det≠0) (hs : (shift (X s.base) x).det≠0)
    (hq : combined s l m c d 0=0) :
    leading s v l m c d 0*refJ1 s.base x*leading s v l m c d 1=
      leading s v l m c d 1*refJ1 s.base x*leading s v l m c d 0 := by
  let B := leadingNorm s v l m c d
  let E := inv (resolventNorm s.base x)
  let M := D s.base.physical 1
  have hB := normalized_commutes s v u hδ hS l m c d
  have hE (i : Fin 2) : Commute (B i) E :=
    commute_inverse _ _ (resolventNorm_unit s.base x hQ hs)
      (resolventNorm_commutes s.base x _ hs (hB.2 i))
  have hj : M*refJ1 s.base x=refB s.base x • E :=
    leading_inverse s.base u x hd hc hr hR hL hQ hs
  have hprod (i j : Fin 2) :
      leading s v l m c d i*refJ1 s.base x*leading s v l m c d j=
        refB s.base x • (B i*E*B j*M) := by
    rw [leading_binding s v l m c d i hd hq,leading_binding s v l m c d j hd hq]
    change (B i*M)*refJ1 s.base x*(B j*M)=_
    rw [mul_assoc (B i) M, hj, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    noncomm_ring
  rw [hprod 0 1,hprod 1 0,
    CommutatorIdentities.donor_infinity _ _ _ _ hB.1 (hE 0) (hE 1)]


/-- Degree-three part of the common nine-coefficient polynomial,
retaining the eliminated monomial until after reduction. -/
def top (n : CubicReduction.Coeff K) (c d : K) : K :=
  n.ccc*c^3+n.ccd*c^2*d+n.cdd*c*d^2+n.ddd*d^3

def lin (a : Fin 3 → M8 (K:=K)) (c d : K) : M8 (K:=K) :=
  c • a 1+d • a 2

theorem triple_top (A B C : Fin 3 → M8 (K:=K)) (c d : K) (i j : Fin 8) :
    (lin A c d*lin B c d*lin C c d) i j=
      top (tripleCoeff A B C i j) c d := by
  simp [lin,top,tripleCoeff,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul] <;> ring

theorem comm_top (A B C : Fin 3 → M8 (K:=K)) (c d : K) (i j : Fin 8) :
    (lin A c d*lin B c d*lin C c d-
      lin C c d*lin B c d*lin A c d) i j=
        top (commCoeff A B C i j) c d := by
  rw [Matrix.sub_apply,triple_top,triple_top]
  simp [top,commCoeff,ActualCubic.difference] <;> ring

theorem top_reduce (n q : CubicReduction.Coeff K) (c d : K)
    (hq : top q c d=0) :
    top (CubicReduction.reduce n q) c d=top n c d := by
  have h : top (CubicReduction.reduce n q) c d=
      top n c d-(n.ccd/q.ccd)*top q c d := by
    simp [top,CubicReduction.reduce,CubicReduction.subtractMultiple] <;> ring
  rw [h,hq,mul_zero,sub_zero]

/-- On a projective direction of the cubic, the donor-only leading
identity survives subtraction of the cubic. Both orders retain the
same eliminated monomial. This is the entrywise equation used for
the infinity rows of the odd coefficient operators. -/
theorem reduced_infinity (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (l m c d x : K) (right : Bool)
    (hd : (D s.base.physical 1).det≠0) (hc : cgDen s.base.physical≠0)
    (hr : s.base.r≠0) (hR : (refR s.base x).det≠0)
    (hL : (ActualAffineInverse.Lfull s.base x).det≠0)
    (hQ : (Q s.base).det≠0) (hs : (shift (X s.base) x).det≠0)
    (hq : combined s l m c d 0=0)
    (q : CubicReduction.Coeff K) (hC : top q c d=0) (i j : Fin 8) :
    top (CubicReduction.reduce
      (commCoeff (oddAffine s v l m 0) (inverseAffine s.base x right)
        (oddAffine s v l m 1) i j) q) c d=0 := by
  rw [top_reduce _ _ _ _ hC,← comm_top]
  have hA (h : Fin 2) : lin (oddAffine s v l m h) c d=
      leading s v l m c d h := by rfl
  have hJ : lin (inverseAffine s.base x right) c d=
      (if right then d else c) • refJ1 s.base x := by
    cases right <;> simp [lin,inverseAffine]
  rw [hA,hA,hJ,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,
    actual_infinity s v u hδ hS l m c d x hd hc hr hR hL hQ hs hq,
    sub_self,Matrix.zero_apply]

/-- The specific direction encoded in the two archived rank
operators automatically cancels the linear scalar denominator. -/
theorem infinity_direction (s : Source K) (l m : K) :
    combined s l m (mixRight s l m 0) (-mixLeft s l m 0) 0=0 := by
  unfold combined
  ring

theorem cubic_infinity_direction (q : CubicReduction.Coeff K) (a b : K)
    (h0 : q.ccc=0) (h1 : q.ddd=0)
    (h : q.ccd*b=q.cdd*a) : top q b (-a)=0 := by
  simp only [top,h0,h1,zero_mul,zero_add,add_zero]
  linear_combination -a*b*h

theorem left_top_row (n : CubicReduction.Coeff K) (c d : K)
    (hm : n.ccd=0) (ho : n.ddd=0) :
    top n c d=n.ccc*c^3+n.cdd*c*d^2 := by
  simp [top,hm,ho]

theorem right_top_row (n : CubicReduction.Coeff K) (c d : K)
    (hm : n.ccd=0) (ho : n.ccc=0) :
    top n c d=n.ddd*d^3+n.cdd*c*d^2 := by
  simp [top,hm,ho] <;> ring


end Brent.Paper2.Nonlinear.Receiving.ActualOddInfinity
