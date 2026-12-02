import Brent.Paper2.Nonlinear.Agent2RegularRootJet
import Brent.Paper2.Nonlinear.RegularMatrixTransport

/-! Exact transport on the selected moving graph component.
The two ordered roots and the original physical source are evaluated
through Agent2RegularRootJet.localJet, not through a homomorphism out
of the generic field. Base coefficients stay fixed. The companion
motion is forced by its original denominator-cleared rational relation.

These lemmas supply source and root naturality for the derivative route.
They do not assert vanishing of the mixed, diagonal, or archive tangents.
-/
namespace Brent.Paper2.Nonlinear.Agent2MovingTransport
open Receiving Receiving.Agent26CrossBoundary
open Agent27RankSource Agent27RankGraph
open Agent31GraphRankLocal (L)
open Agent49CrossRigidityFixedField
open Agent33MarkedDescentNaturality
open Agent2RegularRootJet (localJet value value_fixed value_first)
open ModularRegularAt

noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem first_transport :
    transport (ctx o) (localJet o) (first_regular o) =
      Agent31GraphRankJet.leftJet o :=
  value_first o

theorem fixed_A : intoK fixedBase.A = base.A := by
  exact congrArg (fun b : GraphBase K => b.A) fixedBase_map

theorem fixed_cg :
    intoK (PhysicalSource.cg fixedBase.physical) =
      PhysicalSource.cg base.physical := by
  rw [cg_map, physical_map, fixedBase_map]

theorem fixed_ratio :
    intoK (PhysicalReference.rulingRatio fixedBase) =
      PhysicalReference.rulingRatio base := by
  rw [ratio_map, fixedBase_map]

theorem A_transport :
    transport (ctx o) (localJet o) (Agent27RankPhysical.A_regular o) =
      Agent31GraphRankJet.c o (graphA o) := by
  change value o (Agent27RankPhysical.A_regular o) = _
  rw [value_fixed o _ fixedBase.A fixed_A.symm]
  change constantJet (baseFieldMap o (intoK fixedBase.A)) = _
  rw [fixed_A, ← Agent31GraphRankCross.A_physical o]
  rfl

theorem cg_transport :
    transport (ctx o) (localJet o) (Agent27RankPhysical.cg_regular o) =
      Agent31GraphRankJet.c o (graphCg o) := by
  change value o (Agent27RankPhysical.cg_regular o) = _
  rw [value_fixed o _ (PhysicalSource.cg fixedBase.physical) fixed_cg.symm]
  change constantJet (baseFieldMap o
    (intoK (PhysicalSource.cg fixedBase.physical))) = _
  rw [fixed_cg, ← Agent31GraphRankCross.cg_physical o]
  rfl

theorem ratio_transport :
    transport (ctx o) (localJet o) (Agent27RankReference.ratio_regular o) =
      Agent31GraphRankJet.c o (Agent31GraphRankJet.p o) := by
  change value o (Agent27RankReference.ratio_regular o) = _
  rw [value_fixed o _ (PhysicalReference.rulingRatio fixedBase) fixed_ratio.symm]
  change constantJet (baseFieldMap o
    (intoK (PhysicalReference.rulingRatio fixedBase))) = _
  rw [fixed_ratio, ← Agent31GraphRankCross.p_physical o]
  rfl

/-- The actual rational companion moves with the prescribed second
velocity, rather than being evaluated as a constant graph root. -/
theorem second_transport :
    transport (ctx o) (localJet o) (Agent27RankReference.second_regular o) =
      Agent31GraphRankJet.rightJet o := by
  let C := ctx o
  let f := localJet o
  let ha := Agent27RankPhysical.A_regular o
  let hc := Agent27RankPhysical.cg_regular o
  let hp := Agent27RankReference.ratio_regular o
  let hl := first_regular o
  let hm := Agent27RankReference.second_regular o
  let hd := ModularRegularAt.add C (one C) (ModularRegularAt.mul C hp hl)
  have hmark : 1+PhysicalReference.rulingRatio anchor*CrossRuling.ell o ≠ 0 := by
    fin_cases o <;> decide
  have hden : 1+PhysicalReference.rulingRatio base*firstRoot ≠ 0 :=
    regular_nonzero C hd hmark
  have heq : secondRoot*(1+PhysicalReference.rulingRatio base*firstRoot) =
      -(firstRoot+PhysicalSource.cg base.physical+
        base.A*PhysicalReference.rulingRatio base) := by
    unfold secondRoot companion
    exact div_mul_cancel₀ _ hden
  have ht := transport_congr C f (ModularRegularAt.mul C hm hd)
    (ModularRegularAt.neg C (ModularRegularAt.add C
      (ModularRegularAt.add C hl hc) (ModularRegularAt.mul C ha hp))) heq
  dsimp only [hd] at ht
  simp only [transport_add, transport_mul, transport_neg, transport_one] at ht
  change transport (ctx o) (localJet o) (Agent27RankReference.second_regular o) *
      (1 + transport (ctx o) (localJet o) (Agent27RankReference.ratio_regular o) *
        transport (ctx o) (localJet o) (first_regular o)) =
    -(transport (ctx o) (localJet o) (first_regular o) +
      transport (ctx o) (localJet o) (Agent27RankPhysical.cg_regular o) +
      transport (ctx o) (localJet o) (Agent27RankPhysical.A_regular o) *
        transport (ctx o) (localJet o) (Agent27RankReference.ratio_regular o)) at ht
  rw [first_transport, ratio_transport, cg_transport, A_transport] at ht
  let den := 1 + Agent31GraphRankJet.c o (Agent31GraphRankJet.p o) *
    Agent31GraphRankJet.leftJet o
  have hprod : transport (ctx o) (localJet o) (Agent27RankReference.second_regular o) *
      den = Agent31GraphRankJet.rightJet o * den := by
    dsimp only [den]
    rw [ht, Agent31GraphRankJet.companion_jet]
    ring
  have hcancel : den * Agent31GraphRankJet.companionDenInv o = 1 :=
    Agent31GraphRankJet.companion_den_cancel o
  have h := congrArg (fun x : DualNumber (L o) =>
    x * Agent31GraphRankJet.companionDenInv o) hprod
  dsimp only at h
  simpa only [mul_assoc, hcancel, mul_one] using h

/-- The normalized transverse parameter is the actual product of the
two moving roots plus the original physical A coefficient. -/
theorem normalized_transport :
    transport (ctx o) (localJet o)
      (ModularRegularAt.add (ctx o)
        (ModularRegularAt.mul (ctx o) (first_regular o)
          (Agent27RankReference.second_regular o))
        (Agent27RankPhysical.A_regular o)) =
      Agent31GraphRankJet.normalizedJet o := by
  rw [transport_add, transport_mul, first_transport, second_transport,
    A_transport, Agent31GraphRankJet.jet_product, sub_add_cancel]

/-- Any regular matrix defined over the six original base variables
is transported to its constant graph-field matrix, entry by entry. -/
theorem fixed_matrix {m n : Nat}
    {A : Matrix (Fin m) (Fin n) K} {B : Matrix (Fin m) (Fin n) E}
    (h : MatAt (ctx o) A B) (M : Matrix (Fin m) (Fin n) F6)
    (hM : M.map intoK = A) :
    transportMatrix (ctx o) (localJet o) h =
      (M.map (intoGraph o)).map constantJet := by
  ext i j
  change value o (h i j) = constantJet (intoGraph o (M i j))
  apply value_fixed
  exact (congrArg (fun N : Matrix (Fin m) (Fin n) K => N i j) hM).symm

/-- The actual physical receiver matrices are frozen by the chosen jet. -/
theorem receiver_transport (h : Fin 4) :
    transportMatrix (ctx o) (localJet o) (Agent27RankPhysical.receiver_regular o h) =
      (PhysicalSource.R (Agent31GraphRankPhysical.physicalBase o).physical h).map
        constantJet := by
  calc
    _ = ((PhysicalSource.R fixedBase.physical h).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [R_map, physical_map, fixedBase_map])
    _ = _ := by rw [R_map, physical_map, fixedBase_graph]

theorem donor_transport (h : Fin 4) :
    transportMatrix (ctx o) (localJet o) (Agent27RankPhysical.donor_regular o h) =
      (PhysicalSource.D (Agent31GraphRankPhysical.physicalBase o).physical h).map
        constantJet := by
  calc
    _ = ((PhysicalSource.D fixedBase.physical h).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [D_map, physical_map, fixedBase_map])
    _ = _ := by rw [D_map, physical_map, fixedBase_graph]

theorem omega_transport :
    transportMatrix (ctx o) (localJet o) (Agent27RankReference.om_regular o) =
      (PhysicalSource.Om (Agent31GraphRankPhysical.physicalBase o).physical).map
        constantJet := by
  calc
    _ = ((PhysicalSource.Om fixedBase.physical).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [Om_map, physical_map, fixedBase_map])
    _ = _ := by rw [Om_map, physical_map, fixedBase_graph]

theorem X_transport :
    transportMatrix (ctx o) (localJet o) (Agent27RankReference.x_regular o) =
      (Receiving.X (Agent31GraphRankPhysical.physicalBase o)).map constantJet := by
  calc
    _ = ((Receiving.X fixedBase).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [X_map, fixedBase_map])
    _ = _ := by rw [X_map, fixedBase_graph]

theorem Q_transport :
    transportMatrix (ctx o) (localJet o) (Agent27RankReference.q_regular o) =
      (Receiving.Q (Agent31GraphRankPhysical.physicalBase o)).map constantJet := by
  calc
    _ = ((Receiving.Q fixedBase).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [Q_map, fixedBase_map])
    _ = _ := by rw [Q_map, fixedBase_graph]

end
end Brent.Paper2.Nonlinear.Agent2MovingTransport
