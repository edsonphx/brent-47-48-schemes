import Brent.Paper2.Residual.RationalNormalJacobian
import Brent.Paper2.Residual.ModularNormalModel
import Brent.Paper2.Residual.RationalCyclicCoefficientTransport
import Brent.Paper2.Residual.RationalCyclicPairTransport
import Brent.Paper2.Residual.RationalReductionVectorOperations

/-! Structural reduction of the original rational normal Jacobian.
Denominator admissibility follows through every original recurrence and
paired correction. A modular left inverse of the same selected pivot
then proves its rational nonsingularity without rational inverse replay. -/
namespace Brent.Paper2.Residual.RationalNormalReduction
open scoped BigOperators
open RationalReduction RationalAnchorReduction
open ActualAnchor (F I)
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem sign_binding (g : Fin 2) :
    good (p:=3943) (RationalAnchor.sign g) ∧
      red (p:=3943) (RationalAnchor.sign g)=ModularNormalModel.sign g := by
  by_cases h : g=0
  · simpa only [RationalAnchor.sign,ModularNormalModel.sign,if_pos h] using
      (And.intro (good_one (p:=3943)) (red_one (p:=3943)))
  · have hn : good (p:=3943) (-1 : Rat) ∧
        red (p:=3943) (-1 : Rat)=(-1 : F) := by
      refine ⟨good_neg good_one,?_⟩
      rw [red_neg good_one,red_one]
    simpa only [RationalAnchor.sign,ModularNormalModel.sign,if_neg h] using hn

theorem unpack_binding {v : Fin 32 → Rat} {w : Fin 32 → F}
    (hv : VectorBinding v w) (e : Nat) :
    MatrixBinding (RationalAnchor.unpack e v) (ModularNormalModel.unpack e w) := by
  intro i j
  by_cases h : (i.val/4+j.val/4)%2=e
  · simpa only [RationalAnchor.unpack,ModularNormalModel.unpack,if_pos h] using
      hv (Fin.ofNat 32 (4*i.val+j.val%4))
  · simpa only [RationalAnchor.unpack,ModularNormalModel.unpack,if_neg h] using
      (And.intro (good_zero (p:=3943)) (red_zero (p:=3943)))

theorem dRef_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) :
    MatrixBinding (RationalAnchor.dRef v) (ModularNormalModel.dRef w) :=
  unpack_binding (fun i => hv ⟨i.val,by omega⟩) 0

theorem dRawGen_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) :
    MatrixBinding (RationalAnchor.dRawGen v) (ModularNormalModel.dRawGen w) :=
  unpack_binding (fun i => hv ⟨32+i.val,by omega⟩) 1

theorem dGen_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) (g : Fin 2) :
    MatrixBinding (RationalAnchor.dGen v g) (ModularNormalModel.dGen w g) := by
  have hg : MatrixBinding (RationalAnchor.gen g) (ActualAnchor.gen g) :=
    generator_binding g
  have hi : MatrixBinding (Nonlinear.Receiving.inv (RationalAnchor.ref g))
      (ActualAnchor.inverse (ActualAnchor.ref g)) := reference_inverse_binding g
  have h := MatrixBinding.smul (sign_binding g)
    (((dRawGen_binding hv).sub (hg.mul (dRef_binding hv))).mul hi)
  simpa only [RationalAnchor.dGen,ModularNormalModel.dGen,
    Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq] using h

theorem dBasis_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) (g : Fin 2) (n : Nat) :
    MatrixBinding (RationalAnchor.dBasis v g n) (ModularNormalModel.dBasis w g n) := by
  induction n with
  | zero => exact MatrixBinding.smul (sign_binding g) (dRef_binding hv)
  | succ n ih =>
      have hg : MatrixBinding (RationalAnchor.gen g) (ActualAnchor.gen g) :=
        generator_binding g
      have hb : MatrixBinding (RationalAnchor.basis g (Fin.ofNat 8 n))
          (ActualAnchor.powerBasis g (Fin.ofNat 8 n)) :=
        power_basis_binding g (Fin.ofNat 8 n)
      have h := ((dGen_binding hv g).mul hb).add (hg.mul ih)
      simpa only [RationalAnchor.dBasis,ModularNormalModel.dBasis,
        Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq] using h

theorem rawVelocity_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) (g : Fin 2) (k : I) :
    MatrixBinding (RationalAnchor.rawVelocity v g k)
      (ModularNormalModel.rawVelocity w g k) := by
  have h := matrix_sum_smul_binding
    (RationalAnchor.coefficients g k) (ActualAnchor.coefficient g k)
    (fun j : Fin 4 => RationalAnchor.dBasis v g (2*j.val+RationalAnchor.parity k))
    (fun j : Fin 4 => ModularNormalModel.dBasis w g (2*j.val+ActualAnchor.parity k))
    (coefficient_binding g k)
    (fun j => dBasis_binding hv g (2*j.val+ActualAnchor.parity k))
  simpa only [RationalAnchor.rawVelocity,ModularNormalModel.rawVelocity,
    Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq] using h

theorem totalDelta_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) (k : I) :
    VectorBinding (RationalAnchor.totalDelta v k) (ModularNormalModel.totalDelta w k) := by
  have h := (rawVelocity_binding hv 0 k).add (rawVelocity_binding hv 1 k)
  exact fun i => h (row i) (col (ActualAnchor.parity k) i)

theorem pairBasis_binding (e : Nat) :
    MatrixBinding (RationalAnchor.pairBasis e) (ModularNormalModel.pairBasis e) :=
  fun i j => power_basis_binding (Fin.ofNat 2 (j.val/4))
    (Fin.ofNat 8 (2*(Fin.ofNat 4 j.val).val+e)) (row i) (col e i)

theorem pair_inverse_binding (k : I) :
    MatrixBinding (Nonlinear.Receiving.inv (RationalAnchor.pairPivot (RationalAnchor.parity k)))
      (ActualCyclicPair.leftInverse (ActualCyclicBasis.grade k)) := by
  have h := MatrixBinding.certified_inverse
    (pair_pivot_binding (ActualCyclicBasis.grade k))
    (ActualCyclicPair.left_inverse (ActualCyclicBasis.grade k))
  simpa only [Nonlinear.Receiving.inv,Nonlinear.Receiving.cache_eq] using h

theorem correction_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) (k : I) :
    VectorBinding (RationalAnchor.correction v k) (ModularNormalModel.correction w k) :=
  (pair_inverse_binding k).mulVec
    (((totalDelta_binding hv k).restrict RationalAnchor.pairRows).neg)

theorem residual_binding {v : Fin 64 → Rat} {w : Fin 64 → F}
    (hv : VectorBinding v w) :
    VectorBinding (RationalAnchor.residualOf v) (ModularNormalModel.residualOf w) := by
  intro i
  let k := ActualAnchor.retained (Fin.ofNat 6 (i.val/24))
  let j : Fin 32 := ⟨8+i.val%24,by omega⟩
  have hd := totalDelta_binding hv k
  have hc := (pairBasis_binding (ActualAnchor.parity k)).mulVec (correction_binding hv k)
  exact (hd.add hc) j

theorem coordinate_binding (j : Fin 64) :
    VectorBinding (RationalAnchor.coordinate j) (ModularNormalModel.coordinate j) := by
  intro i
  by_cases h : j=i
  · simpa only [RationalAnchor.coordinate,ModularNormalModel.coordinate,if_pos h] using
      (And.intro (good_one (p:=3943)) (red_one (p:=3943)))
  · simpa only [RationalAnchor.coordinate,ModularNormalModel.coordinate,if_neg h] using
      (And.intro (good_zero (p:=3943)) (red_zero (p:=3943)))

theorem jacobian_binding :
    MatrixBinding RationalAnchor.jacobian ModularNormalModel.jacobian := by
  intro i j
  simp only [RationalAnchor.jacobian_entry,ModularNormalModel.jacobian_entry]
  exact residual_binding (coordinate_binding j) i

theorem pivot_binding :
    MatrixBinding RationalAnchor.normalPivot ModularNormalModel.pivot := by
  have h := jacobian_binding.submatrix RationalAnchor.normalRows RationalAnchor.normalCols
  simpa only [RationalAnchor.normalPivot,ModularNormalModel.pivot,
    Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq] using h

theorem pivot_det_nonzero (L : Matrix (Fin 60) (Fin 60) F)
    (hL : L*ModularNormalModel.pivot=1) : RationalAnchor.normalPivot.det≠0 :=
  det_nonzero_of_binding _ _ pivot_binding (Matrix.det_ne_zero_of_left_inverse hL)

theorem pivot_inverse_left (L : Matrix (Fin 60) (Fin 60) F)
    (hL : L*ModularNormalModel.pivot=1) :
    Nonlinear.Receiving.inv RationalAnchor.normalPivot*RationalAnchor.normalPivot=1 :=
  Nonlinear.Receiving.inv_left _ (pivot_det_nonzero L hL)

end Brent.Paper2.Residual.RationalNormalReduction
