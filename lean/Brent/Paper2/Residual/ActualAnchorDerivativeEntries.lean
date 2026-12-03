import Brent.Algebra.LeftLinearRecurrence
import Brent.Paper2.Residual.ActualAnchorJacobianData

/-! Scalar entries of the original physical derivative recurrence.
The convolution retains the original wrapped power-basis argument at every
step, so the formula holds for every natural exponent. No witness entry,
physical matrix or selected index is replaced. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalDerivative
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian

/-- Expand the original cached recurrence with the multiplication order fixed. -/
theorem basisDerivative_closed_form (g : Fin 2) (dR dG : M) (n : Nat) :
    basisDerivative g dR dG n = (gen g)^n*dR +
      ∑ i ∈ Finset.range n,
        (gen g)^(n-1-i)*dG*powerBasis g (Fin.ofNat 8 i) := by
  exact Brent.Algebra.LeftLinearRecurrence.closed_form (gen g) dG dR
    (fun i => powerBasis g (Fin.ofNat 8 i)) (basisDerivative g dR dG)
    rfl (fun _ => cache_eq _) n

/-- A physical coordinate matrix selects one row entry on its right. -/
theorem mul_elementary_entry (A : M) (e : Nat) (k : Fin 32) (a b : I) :
    (A*(elementary e k : M)) a b = if b=col e k then A a (row k) else 0 := by
  by_cases hb : b=col e k <;>
    simp [Matrix.mul_apply, elementary, hb, mul_ite]

/-- The two sides of the coordinate matrix separate into two scalar entries. -/
theorem mul_elementary_mul_entry (A B : M) (e : Nat) (k : Fin 32) (a b : I) :
    (A*(elementary e k : M)*B) a b = A a (row k)*B (col e k) b := by
  change (∑ t : I, (A*(elementary e k : M)) a t*B t b)=_
  simp only [mul_elementary_entry, ite_mul, zero_mul]
  simp

theorem basisDerivative_reference_entry (g : Fin 2) (k : Fin 32)
    (n : Nat) (a b : I) :
    basisDerivative g (elementary 0 k) 0 n a b =
      if b=col 0 k then ((gen g)^n) a (row k) else 0 := by
  rw [basisDerivative_closed_form]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    mul_elementary_entry]

theorem basisDerivative_generator_entry (g : Fin 2) (k : Fin 32)
    (n : Nat) (a b : I) :
    basisDerivative g 0 (elementary 1 k) n a b =
      ∑ i ∈ Finset.range n,
        ((gen g)^(n-1-i)) a (row k)*
          powerBasis g (Fin.ofNat 8 i) (col 1 k) b := by
  rw [basisDerivative_closed_form]
  simp only [mul_zero, zero_add, Matrix.sum_apply, mul_elementary_mul_entry]

/-- The scalar reference or generator variation, in the original column order. -/
def variationEntry (g : Fin 2) (j : Fin 88) (n : Nat) (a b : I) : F :=
  if j.val<32 then
    if b=col 0 (Fin.ofNat 32 j.val) then
      ((gen g)^n) a (row (Fin.ofNat 32 j.val)) else 0
  else
    ∑ i ∈ Finset.range n,
      ((gen g)^(n-1-i)) a (row (Fin.ofNat 32 j.val))*
        powerBasis g (Fin.ofNat 8 i) (col 1 (Fin.ofNat 32 j.val)) b

theorem basisDerivative_variation_entry (g : Fin 2) (j : Fin 88)
    (n : Nat) (a b : I) :
    basisDerivative g
      (if j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0)
      (if j.val<32 then 0 else elementary 1 (Fin.ofNat 32 j.val)) n a b =
      variationEntry g j n a b := by
  by_cases hj : j.val<32 <;>
    simp [variationEntry, hj, basisDerivative_reference_entry,
      basisDerivative_generator_entry]

/-- The original coefficient contraction, followed by its retained coordinates. -/
def scalarEntry (g : Fin 2) (j : Fin 88) (k a b : I) : F :=
  if j.val<64 then
    ∑ l : Fin 4, coefficient g k l*variationEntry g j (2*l.val+parity k) a b
  else if k=retained (Fin.ofNat 6 ((j.val-64)/4)) then
    powerBasis g (Fin.ofNat 8 (2*((j.val-64)%4)+parity k)) a b
  else 0

theorem direction_entry (g : Fin 2) (j : Fin 88) (k a b : I) :
    direction g j k a b = scalarEntry g j k a b := by
  by_cases hj : j.val<64
  · simp only [direction, scalarEntry, if_pos hj, cache_eq, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, basisDerivative_variation_entry]
  · by_cases hk : k=retained (Fin.ofNat 6 ((j.val-64)/4))
    · simp only [direction, scalarEntry, if_neg hj, if_pos hk]
    · simp only [direction, scalarEntry, if_neg hj, if_neg hk, Matrix.zero_apply]

/-- Every entry of the unchanged physical Jacobian has the scalar formula. -/
theorem physical_entry (i : Fin 256) (j : Fin 176) :
    physicalJac i j =
      scalarEntry (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (i.val/32)) (row (Fin.ofNat 32 i.val))
        (col (parity (Fin.ofNat 8 (i.val/32))) (Fin.ofNat 32 i.val)) := by
  calc
    _ = direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (i.val/32)) (row (Fin.ofNat 32 i.val))
        (col (parity (Fin.ofNat 8 (i.val/32))) (Fin.ofNat 32 i.val)) := by
      exact physicalJac_entry i j
    _ = _ := direction_entry _ _ _ _ _

end Brent.Paper2.Residual.ActualAnchor.PhysicalDerivative
