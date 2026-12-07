import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Brent.Paper2.Residual.RationalAnchorCoefficientReduction
import Brent.Paper2.Residual.RationalPhysicalJacobianData

/-! Structural reduction of every entry of the original physical Jacobian.
The two recurrences have exactly the same ordered matrix products and
wrapped power-basis indices. Denominator safety follows at each addition
and multiplication; the original coefficient certificate is reused. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

private theorem zero_binding :
    ∀ i j : Fin 8,
      RationalReduction.good (p:=3943) ((0 : RationalAnchor.M) i j) ∧
      RationalReduction.red (p:=3943) ((0 : RationalAnchor.M) i j)=
        (0 : ActualAnchor.M) i j := by
  intro i j
  exact ⟨RationalReduction.good_zero,RationalReduction.red_zero⟩

private theorem elementary_binding (e : Nat) (k : Fin 32) :
    ∀ i j : Fin 8,
      RationalReduction.good (p:=3943) ((elementary e k : RationalAnchor.M) i j) ∧
      RationalReduction.red (p:=3943) ((elementary e k : RationalAnchor.M) i j)=
        (elementary e k : ActualAnchor.M) i j := by
  intro i j
  by_cases h : i=row k ∧ j=col e k
  · simp only [elementary,if_pos h]
    exact ⟨RationalReduction.good_one,RationalReduction.red_one⟩
  · simp only [elementary,if_neg h]
    exact ⟨RationalReduction.good_zero,RationalReduction.red_zero⟩

theorem basis_derivative_binding (g : Fin 2) (dR dG : RationalAnchor.M)
    (dR' dG' : ActualAnchor.M)
    (hR : ∀ i j, RationalReduction.good (p:=3943) (dR i j) ∧
      RationalReduction.red (p:=3943) (dR i j)=dR' i j)
    (hG : ∀ i j, RationalReduction.good (p:=3943) (dG i j) ∧
      RationalReduction.red (p:=3943) (dG i j)=dG' i j) :
    ∀ n i j,
      RationalReduction.good (p:=3943) (RationalAnchor.basisDerivative g dR dG n i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.basisDerivative g dR dG n i j)=
        ActualAnchor.basisDerivative g dR' dG' n i j := by
  intro n
  induction n with
  | zero =>
    simpa only [RationalAnchor.basisDerivative,ActualAnchor.basisDerivative] using hR
  | succ n ih =>
    simp only [RationalAnchor.basisDerivative,ActualAnchor.basisDerivative,
      Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq]
    exact RationalReduction.matrix_add_binding _ _ _ _
      (RationalReduction.matrix_mul_binding _ _ _ _ hG
        (power_basis_binding g (Fin.ofNat 8 n)))
      (RationalReduction.matrix_mul_binding _ _ _ _ (generator_binding g) ih)

theorem direction_binding (g : Fin 2) (j : Fin 88) (k : Fin 8) :
    ∀ i l,
      RationalReduction.good (p:=3943) (RationalAnchor.direction g j k i l) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.direction g j k i l)=
        ActualAnchor.direction g j k i l := by
  by_cases hj : j.val<64
  · let dR : RationalAnchor.M := if j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0
    let dG : RationalAnchor.M := if j.val<32 then 0 else elementary 1 (Fin.ofNat 32 j.val)
    let dR' : ActualAnchor.M := if j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0
    let dG' : ActualAnchor.M := if j.val<32 then 0 else elementary 1 (Fin.ofNat 32 j.val)
    have hR : ∀ i l, RationalReduction.good (p:=3943) (dR i l) ∧
        RationalReduction.red (p:=3943) (dR i l)=dR' i l := by
      dsimp only [dR,dR']
      by_cases h : j.val<32
      · simpa only [if_pos h] using elementary_binding 0 (Fin.ofNat 32 j.val)
      · simpa only [if_neg h] using zero_binding
    have hG : ∀ i l, RationalReduction.good (p:=3943) (dG i l) ∧
        RationalReduction.red (p:=3943) (dG i l)=dG' i l := by
      dsimp only [dG,dG']
      by_cases h : j.val<32
      · simpa only [if_pos h] using zero_binding
      · simpa only [if_neg h] using elementary_binding 1 (Fin.ofNat 32 j.val)
    simp only [RationalAnchor.direction,ActualAnchor.direction,if_pos hj,
      Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq,RationalAnchor.parity]
    exact RationalReduction.matrix_sum_smul_binding _ _ _ _
      (RationalAnchor.coefficient_reduction g k)
      (fun l => basis_derivative_binding g dR dG dR' dG' hR hG
        (2*l.val+ActualAnchor.parity k))
  · by_cases hk : k=ActualAnchor.retained (Fin.ofNat 6 ((j.val-64)/4))
    · simpa only [RationalAnchor.direction,ActualAnchor.direction,if_neg hj,
        RationalAnchor.retained,RationalAnchor.parity,if_pos hk] using
        power_basis_binding g (Fin.ofNat 8 (2*((j.val-64)%4)+ActualAnchor.parity k))
    · simpa only [RationalAnchor.direction,ActualAnchor.direction,if_neg hj,
        RationalAnchor.retained,RationalAnchor.parity,if_neg hk] using zero_binding

private theorem rational_entry (i : Fin 256) (j : Fin 176) :
    RationalAnchor.physicalJac i j=
      RationalAnchor.direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (i.val/32)) (row (Fin.ofNat 32 i.val))
        (col (ActualAnchor.parity (Fin.ofNat 8 (i.val/32))) (Fin.ofNat 32 i.val)) := by
  simp [RationalAnchor.physicalJac,RationalAnchor.parity,Array.getD,Fin.isLt]

private theorem modular_entry (i : Fin 256) (j : Fin 176) :
    ActualAnchor.physicalJac i j=
      ActualAnchor.direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (i.val/32)) (row (Fin.ofNat 32 i.val))
        (col (ActualAnchor.parity (Fin.ofNat 8 (i.val/32))) (Fin.ofNat 32 i.val)) := by
  simp [ActualAnchor.physicalJac,Array.getD,Fin.isLt]

/-- All 45,056 original rational physical entries have good denominators
and reduce to the original modular physical Jacobian. -/
theorem physicalJac_binding (i : Fin 256) (j : Fin 176) :
    RationalReduction.good (p:=3943) (RationalAnchor.physicalJac i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.physicalJac i j)=
        ActualAnchor.physicalJac i j := by
  simp only [rational_entry,modular_entry]
  exact direction_binding _ _ _ _ _

theorem physicalMinor_binding (i j : Fin 172) :
    RationalReduction.good (p:=3943) (RationalAnchor.physicalMinor i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.physicalMinor i j)=
        ActualAnchor.physicalMinor i j := by
  simpa only [RationalAnchor.physicalMinor,ActualAnchor.physicalMinor,
    Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq,Matrix.submatrix_apply,
    RationalAnchor.physicalCols,ActualAnchor.physicalCols] using
    physicalJac_binding (ActualAnchor.selected i) (RationalAnchor.physicalCols j)

end Brent.Paper2.Residual.RationalAnchorReduction
