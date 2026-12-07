import Brent.Paper2.RestrictedTangents.External.PackedLinear
import Brent.Paper2.RestrictedTangents.External.AmbientRank

/-! Check all 55 kernel equations simultaneously by storing the
transpose of the basis in 55-bit coordinate rows. A packed row
identity is interpreted by the existing F3 arithmetic theorems. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.PackedRank Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

abbrev CoordinateRows := Fin 2304 → Row

def transposeRow (B : Basis55) (x : Fin 2304) : Row :=
  pack 3 (SparseRow.ofIndexed fun j : Fin 55 =>
    (j.val, (valueNat (B j) x.val : Int)))

theorem transposeRow_value (B : Basis55) (x : Fin 2304) (j : Fin 55) :
    value 3 (transposeRow B x) j.val = value 3 (B j) x.val := by
  rw [transposeRow,value_pack (by decide),SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp [valueNat_cast]

def residueScalar (a : Int) : Fin 3 :=
  ⟨(a : F3).val, ZMod.val_lt _⟩

theorem residueScalar_cast (a : Int) :
    ((residueScalar a).val : F3) = (a : F3) :=
  ZMod.natCast_zmod_val _

def termRow (p : IntPoint) (C : CoordinateRows) (e : E)
    (s : Fin 48) (m : Mode) : Row :=
  scale 3 (residueScalar (equationCoefficient p e s m))
    (C (variableNumber 48 (s,m,equationCoordinate e m)))

theorem termRow_valid (p : IntPoint) (C : CoordinateRows)
    (hC : ∀ x, (C x).Valid) (e : E) (s : Fin 48) (m : Mode) :
    (termRow p C e s m).Valid :=
  valid_scale 3 _ (hC _)

theorem termRow_value (p : IntPoint) (C : CoordinateRows)
    (e : E) (s : Fin 48) (m : Mode) (j : Nat) :
    value 3 (termRow p C e s m) j =
      (equationCoefficient p e s m : F3) *
        value 3 (C (variableNumber 48 (s,m,equationCoordinate e m))) j := by
  rw [termRow,value_scale (by decide),residueScalar_cast]

def blockRow (p : IntPoint) (C : CoordinateRows) (e : E) (s : Fin 48) : Row :=
  add 3 (termRow p C e s .u)
    (add 3 (termRow p C e s .v) (termRow p C e s .w))

theorem blockRow_valid (p : IntPoint) (C : CoordinateRows)
    (hC : ∀ x, (C x).Valid) (e : E) (s : Fin 48) :
    (blockRow p C e s).Valid :=
  valid_add 3 (termRow_valid p C hC e s .u)
    (valid_add 3 (termRow_valid p C hC e s .v) (termRow_valid p C hC e s .w))

theorem blockRow_value (p : IntPoint) (C : CoordinateRows)
    (hC : ∀ x, (C x).Valid) (e : E) (s : Fin 48) (j : Nat) :
    value 3 (blockRow p C e s) j =
      value 3 (termRow p C e s .u) j +
        (value 3 (termRow p C e s .v) j + value 3 (termRow p C e s .w) j) := by
  rw [blockRow,value_add (by decide) (termRow_valid p C hC e s .u)
    (valid_add 3 (termRow_valid p C hC e s .v) (termRow_valid p C hC e s .w)),
    value_add (by decide) (termRow_valid p C hC e s .v) (termRow_valid p C hC e s .w)]

def productRow (p : IntPoint) (C : CoordinateRows) (e : E) : Row :=
  sumPacked (List.ofFn fun s : Fin 48 => blockRow p C e s)

def contraction (p : IntPoint) (v : Fin 2304 → F3) (e : E) : F3 :=
  ∑ s : Fin 48,
    (equationCoefficient p e s .u : F3) *
        v (variableNumber 48 (s,.u,equationCoordinate e .u)) +
    ((equationCoefficient p e s .v : F3) *
        v (variableNumber 48 (s,.v,equationCoordinate e .v)) +
     (equationCoefficient p e s .w : F3) *
        v (variableNumber 48 (s,.w,equationCoordinate e .w)))

theorem productRow_value (p : IntPoint) (C : CoordinateRows)
    (hC : ∀ x, (C x).Valid) (e : E) (j : Nat) :
    value 3 (productRow p C e) j =
      contraction p (fun x => value 3 (C x) j) e := by
  unfold productRow contraction
  rw [sumPacked_value]
  · rw [List.map_ofFn,Fin.sum_ofFn]
    apply Finset.sum_congr rfl
    intro s _
    simp only [blockRow_value p C hC,termRow_value]
  · rw [List.forall_mem_ofFn_iff]
    exact blockRow_valid p C hC e

private theorem sum_modes (f : Mode → F3) :
    (∑ m, f m) = f .u + f .v + f .w := by
  rw [show (Finset.univ : Finset Mode) = {.u,.v,.w} by decide]
  simp [add_assoc]

theorem contraction_actual (p : IntPoint) (v : Fin 2304 → F3) (e : E) :
    (((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin v)
      (equationNumber e) = contraction p v e := by
  change (∑ x : Fin 2304,
    (ambientJacobian p (equationNumber e) x : F3) * v x) = _
  rw [← (variableNumber 48).sum_comp
    (fun x : Fin 2304 => (ambientJacobian p (equationNumber e) x : F3) * v x)]
  simp only [ambientJacobian,Equiv.symm_apply_apply]
  change (∑ x : Fin 48 × (Mode × Entry),
    (p.jacobianColumn x e.1 e.2.1 e.2.2 : F3) * v (variableNumber 48 x)) = _
  rw [Fintype.sum_prod_type]
  unfold contraction
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,sum_modes]
  simp [Decomposition.jacobianColumn_eq,equationCoordinate,equationCoefficient,
    ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,add_assoc]

def basisVector (B : Basis55) (j : Fin 55) : Fin 2304 → F3 :=
  fun x => value 3 (B j) x.val

theorem basis_in_kernel (p : IntPoint) (B : Basis55) (C : CoordinateRows)
    (hC : ∀ x, transposeRow B x = C x)
    (hz : ∀ e, productRow p C e = zero) (j : Fin 55) :
    basisVector B j ∈ LinearMap.ker
      ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin := by
  have hv (x : Fin 2304) : (C x).Valid := by
    rw [← hC x]
    exact valid_pack 3 _
  have hb (x : Fin 2304) :
      value 3 (C x) j.val = basisVector B j x := by
    rw [← hC x,transposeRow_value] <;> rfl
  rw [LinearMap.mem_ker]
  funext e
  obtain ⟨abc,rfl⟩ := equationNumber.surjective e
  rw [contraction_actual]
  have h := productRow_value p C hv abc j.val
  rw [hz abc,value_zero] at h
  simpa only [hb] using h.symm

theorem basis_independent (B : Basis55) (free : Fin 55 → Fin 2304)
    (hd : ∀ i, basisVector B i (free i) ≠ 0)
    (hz : ∀ i j, j < i → basisVector B i (free j) = 0) :
    LinearIndependent F3 (basisVector B) :=
  Brent.linearIndependent_of_pivots _ free hd hz

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.basis_in_kernel
#print axioms Brent.Paper2.RestrictedTangents.External.basis_independent
