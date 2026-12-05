import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Brent.Paper2.Residual.ActualCyclicBasis

/-! The original rational coefficient solve commutes with reduction.
The existing fixed modular coefficients are recovered from their original
slice identity and four small nonsingular pivots. No rational output
coefficient is used as an independent closed-computation premise. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem coefficient_pivot_binding (g e : Fin 2) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.basisPivot g e.val i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.basisPivot g e.val i j)=
        ActualCyclicBasis.pivot g e i j := by
  intro i j
  exact power_basis_binding g (Fin.ofNat 8 (2*j.val+e.val))
    (row (ActualCyclicBasis.rowIndex i)) (col e.val (ActualCyclicBasis.rowIndex i))

theorem coefficient_pivot_det_ne_zero (g e : Fin 2) :
    (RationalAnchor.basisPivot g e.val).det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ (coefficient_pivot_binding g e)
    (ActualCyclicBasis.det_ne_zero g e)

theorem coefficient_inverse_binding (g e : Fin 2) :
    ∀ i j,
      RationalReduction.good (p:=3943)
        (Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val) i j) ∧
      RationalReduction.red (p:=3943)
        (Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val) i j)=
        ((ActualCyclicBasis.pivot g e)⁻¹) i j := by
  have hi : Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val)=
      (RationalAnchor.basisPivot g e.val)⁻¹ := by
    rw [Nonlinear.Receiving.inv,Nonlinear.Receiving.cache_eq]
    exact InverseReplay.certified_eq_nonsing _ (coefficient_pivot_det_ne_zero g e)
  intro i j
  simp only [hi]
  exact RationalReduction.matrix_inv_binding _ _ (coefficient_pivot_binding g e)
    (ActualCyclicBasis.det_ne_zero g e) i j

theorem coefficient_binding (g : Fin 2) (k : Fin 8) (j : Fin 4) :
    RationalReduction.good (p:=3943) (RationalAnchor.coefficients g k j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.coefficients g k j)=
        ActualAnchor.coefficient g k j := by
  let e := ActualCyclicBasis.grade k
  let v : Fin 4 → Rat := fun i =>
    RationalAnchor.packed (RationalAnchor.parity k) (RationalAnchor.T g k)
      (RationalAnchor.firstRows i)
  let v' : Fin 4 → ActualAnchor.F := fun i =>
    ActualAnchor.T g k (row (ActualCyclicBasis.rowIndex i))
      (col (ActualAnchor.parity k) (ActualCyclicBasis.rowIndex i))
  have hv (i : Fin 4) :
      RationalReduction.good (p:=3943) (v i) ∧
        RationalReduction.red (p:=3943) (v i)=v' i :=
    slice_binding g k (row (ActualCyclicBasis.rowIndex i))
      (col (ActualAnchor.parity k) (ActualCyclicBasis.rowIndex i))
  have hi := coefficient_inverse_binding g e
  have hg (l : Fin 4) : RationalReduction.good (p:=3943)
      (Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val) j l*v l) :=
    RationalReduction.good_mul (hi j l).1 (hv l).1
  have hsum :
      RationalReduction.good (p:=3943)
        ((Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val)).mulVec v j) ∧
      RationalReduction.red (p:=3943)
        ((Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val)).mulVec v j)=
        ((ActualCyclicBasis.pivot g e)⁻¹).mulVec v' j := by
    change RationalReduction.good (p:=3943)
        (∑ l : Fin 4,Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val) j l*v l) ∧
      RationalReduction.red (p:=3943)
        (∑ l : Fin 4,Nonlinear.Receiving.inv (RationalAnchor.basisPivot g e.val) j l*v l)=
        ∑ l : Fin 4,((ActualCyclicBasis.pivot g e)⁻¹) j l*v' l
    refine ⟨RationalReduction.good_sum Finset.univ _ (fun l _ => hg l),?_⟩
    rw [RationalReduction.red_sum Finset.univ _ (fun l _ => hg l)]
    apply Finset.sum_congr rfl
    intro l _
    rw [RationalReduction.red_mul (hi j l).1 (hv l).1,(hi j l).2,(hv l).2]
  exact ⟨hsum.1,hsum.2.trans (congrFun (ActualCyclicBasis.inverse_coefficient g k) j)⟩

end Brent.Paper2.Residual.RationalAnchorReduction
