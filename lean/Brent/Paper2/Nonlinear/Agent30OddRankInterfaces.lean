import Brent.Paper2.Nonlinear.Agent30OddRankMixing

/-! Concrete Agent 29 interfaces, over the actual ordered-root cover.
The middle mixing row is retained for all four donor components. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankInterfaces
open scoped BigOperators
open Agent30OddRankSource ModularRegularAt
open Agent30OddRankPhysical (donor_regular)
open Agent30OddRankReference (left_regular right_regular second_regular om_regular ratio_regular)
open Agent30OddRankMixing (mixing_binding)
open Receiving PhysicalReference
open Receiving.ActualNumerators
open Receiving.Agent29FinalBoundaryTransfer (ReferenceAt)
open Receiving.Agent29FinalBoundaryUnits (DonorAt donorWitness mixL mixR)
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
variable (o : Unit)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def leftMark (j : Fin 4) : E :=
  (OddRuling.mu*OddRuling.mix 0 j+OddRuling.mu^2*OddRuling.mix 1 j-
    OddRuling.mix 2 j)/(OddRuling.mu-OddRuling.ell)
def rightMark (j : Fin 4) : E :=
  (-OddRuling.ell*OddRuling.mix 0 j-OddRuling.ell^2*OddRuling.mix 1 j+
    OddRuling.mix 2 j)/(OddRuling.mu-OddRuling.ell)

theorem mix_left (j : Fin 4) :
    At (ctx o) (mixLeft (EtaArchive.actualSource base) firstRoot secondRoot j)
      (leftMark j) := by
  let C := ctx o
  have hl := first_regular o
  have hm := second_regular o
  have h := mixing_binding o
  unfold mixLeft leftMark
  exact ModularRegularAt.div C
    (ModularRegularAt.sub C
      (ModularRegularAt.add C (ModularRegularAt.mul C hm (h 0 j))
        (ModularRegularAt.mul C (ModularRegularAt.pow C hm 2) (h 1 j)))
      (h 2 j)) (ModularRegularAt.sub C hm hl) (by decide)

theorem mix_right (j : Fin 4) :
    At (ctx o) (mixRight (EtaArchive.actualSource base) firstRoot secondRoot j)
      (rightMark j) := by
  let C := ctx o
  have hl := first_regular o
  have hm := second_regular o
  have h := mixing_binding o
  unfold mixRight rightMark
  exact ModularRegularAt.div C
    (ModularRegularAt.add C
      (ModularRegularAt.sub C (ModularRegularAt.mul C (ModularRegularAt.neg C hl) (h 0 j))
        (ModularRegularAt.mul C (ModularRegularAt.pow C hl 2) (h 1 j)))
      (h 2 j)) (ModularRegularAt.sub C hm hl) (by decide)

theorem left0_binding : leftMark 0=OddRuling.el := by decide
theorem right0_binding : rightMark 0=OddRuling.em := by decide

theorem norm_regular (h : Fin 4) :
    MatAt (ctx o) (DonorCompatibility.normD (EtaArchive.actualSource base) h)
      (DonorCompatibility.normD (EtaArchive.actualSource anchor) h) := by
  unfold DonorCompatibility.normD
  exact matrix_mul (ctx o) (donor_regular o h)
    (matrix_inv (ctx o) (donor_regular o 1) (by decide))

theorem norm_binding : ∀ h : Fin 4, ∀ i j : Fin 8,
    DonorCompatibility.normD (EtaArchive.actualSource anchor) h i j=
      donorWitness h i j := by decide

theorem norm_archive (h : Fin 4) :
    MatAt (ctx o) (DonorCompatibility.normD (EtaArchive.actualSource base) h)
      (donorWitness h) := by
  intro i j
  rw [← norm_binding h i j]
  exact norm_regular o h i j

theorem X_binding : ∀ i j : Fin 8,
    Receiving.X anchor i j=BoundaryCentralizerRank.donorX i j := by decide

theorem referenceAt : ReferenceAt (ctx o) base firstRoot secondRoot := by
  have hl := left_regular o
  have hm := right_regular o
  have h := Agent30OddRankReference.anchor_ref_entries
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Agent30OddRankReference.leftR_archive o
  · intro i j; have z := hl.u i j; rw [(h 0 i j).2.1] at z; exact z
  · exact Agent30OddRankReference.rightR_archive o
  · intro i j; have z := hm.u i j; rw [(h 1 i j).2.1] at z; exact z
  · intro i j; have z := hl.j0 i j; rw [(h 0 i j).2.2.1] at z; exact z
  · intro i j; have z := hl.j1 i j; rw [(h 0 i j).2.2.2] at z; exact z
  · intro i j
    rw [← X_binding i j]
    exact Agent30OddRankReference.x_regular o i j
  · rw [← left0_binding]; exact mix_left o 0
  · rw [← right0_binding]; exact mix_right o 0

theorem donorAt : DonorAt (ctx o) base firstRoot secondRoot := by
  refine ⟨norm_archive o 2,norm_archive o 3,?_,?_,?_,?_⟩
  · exact mix_left o 1
  · exact mix_left o 3
  · exact mix_right o 1
  · exact mix_right o 3

end
end Brent.Paper2.Nonlinear.Agent30OddRankInterfaces
