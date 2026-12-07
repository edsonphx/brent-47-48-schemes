import Brent.Paper2.Archive.Ambient.ForwardLift
import Brent.Paper2.Ambient.SliceIdeal

/-! Exact off-shell residual and its reverse on the moving
source. The proof is over an arbitrary commutative ring with
unit denominators. In particular the ideal equality is valid
before passing to reduced rings or taking points. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart BigOperators

variable {R : Type*} [CommRing R]

abbrev Large := Fin 16 × Fin 16 × Fin 16

def embedTensor (v : Fin 3 → Fin 16 → Fin 8 → R) (i : Large) (e : Equation) : R :=
  v 0 i.1 e.1 * v 1 i.2.1 e.2.1 * v 2 i.2.2 e.2.2

def pivotTensor (e : Equation) : Large :=
  (pivots 0 e.1,pivots 1 e.2.1,pivots 2 e.2.2)

theorem pivot_fractions (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (hv : ∀ m i a, E (denote (embDen m))*v m i a=E (denote (emb m i a)))
    (hu : ∀ m, IsUnit (E (denote (embDen m))))
    (m : Fin 3) (i j : Fin 8) :
    v m (pivots m i) j=if i=j then 1 else 0 := by
  apply cancel_unit (hu m)
  rw [hv,pivot_identity]
  split_ifs <;> simp

def ambientError (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (o : Fin 32 → Fin 3 → Fin 16 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R) (i : Large) : R :=
  (∑ q : Fin 32,o q 0 i.1*o q 1 i.2.1*o q 2 i.2.2)+
  (∑ q : Fin 16,mappedCore v z q 0 i.1*mappedCore v z q 1 i.2.1*
    mappedCore v z q 2 i.2.2)-E (denote (tensorEntry i.1 i.2.1 i.2.2))

def coreError (z : Fin 16 → Fin 3 → Fin 8 → R) (C : Equation → R) (e : Equation) : R :=
  coreAggregate z e-C e

theorem moving_offshell (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (o : Fin 32 → Fin 3 → Fin 16 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R) (C : Equation → R)
    (hv : ∀ m i a,E (denote (embDen m))*v m i a=E (denote (emb m i a)))
    (hu : ∀ m,IsUnit (E (denote (embDen m))))
    (ho : ∀ q m i,E (denote (outDen m))*o q m i=E (denote (outer q m i)))
    (hou : ∀ m,IsUnit (E (denote (outDen m))))
    (hc : ∀ e,E (denote (ActualTransport.actual.tensorDen e))*C e=
      E (denote (ActualTransport.actual.tensorNum e)))
    (hcu : ∀ e,IsUnit (E (denote (ActualTransport.actual.tensorDen e))))
    (i : Large) :
    ambientError E v o z i=(Matrix.of (embedTensor v)).mulVec (coreError z C) i := by
  let D := E (denote denominator)
  have hD : D=E (denote (outDen 0))*E (denote (outDen 1))*E (denote (outDen 2)) := by
    simp [D,denominator]
  have hunit : IsUnit D := by
    rw [hD]
    exact ((hou 0).mul (hou 1)).mul (hou 2)
  have hr := full_residual E v C hv hu hc hcu i.1 i.2.1 i.2.2
  have hout :
      E (denote (normal (sumFin fun q : Fin 32 =>
        outer q 0 i.1*outer q 1 i.2.1*outer q 2 i.2.2))) =
      D*∑ q : Fin 32,o q 0 i.1*o q 1 i.2.1*o q 2 i.2.2 := by
    simp only [denote_normal,denote_sumFin,denote_mulP,map_sum,map_mul,
      ← ho,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hD]
    ring
  have ht :
      E (denote (tensorEntry i.1 i.2.1 i.2.2))-
        (∑ q : Fin 32,o q 0 i.1*o q 1 i.2.1*o q 2 i.2.2) =
      ∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,
        v 0 i.1 a*v 1 i.2.1 b*v 2 i.2.2 c*C (a,b,c) := by
    apply cancel_unit hunit
    rw [mul_sub]
    simpa only [residual,denote_sub,denote_mulP,map_sub,map_mul,hout,D] using hr
  have hcore := core_contraction v z i.1 i.2.1 i.2.2
  unfold ambientError
  rw [← hcore]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,embedTensor,coreError,
    Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib]
  rw [← ht]
  ring

theorem pivot_error (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (o : Fin 32 → Fin 3 → Fin 16 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R) (C : Equation → R)
    (hp : ∀ m i j,v m (pivots m i) j=if i=j then 1 else 0)
    (h : ∀ i, ambientError E v o z i=(Matrix.of (embedTensor v)).mulVec (coreError z C) i)
    (e : Equation) :
    ambientError E v o z (pivotTensor e)=coreError z C e := by
  rw [h]
  obtain ⟨a,b,c⟩ := e
  simp [Matrix.mulVec,dotProduct,Matrix.of_apply,embedTensor,pivotTensor,hp,
    Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem restricted_ideal (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (o : Fin 32 → Fin 3 → Fin 16 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R) (C : Equation → R)
    (hp : ∀ m i j,v m (pivots m i) j=if i=j then 1 else 0)
    (h : ∀ i, ambientError E v o z i=(Matrix.of (embedTensor v)).mulVec (coreError z C) i) :
    Closure.equationsIdeal (ambientError E v o z)=Closure.equationsIdeal (coreError z C) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [h]
    exact Closure.matrix_combination_mem _ _ _ (Closure.mem_equationsIdeal _) i
  · apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← pivot_error E v o z C hp h e]
    exact Closure.mem_equationsIdeal _ _

end Brent.Paper2.Archive.AmbientChart
