import Brent.Paper2.Nonlinear.Agent51GraphBoundaryCubic
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryMixing

/-! The actual normalized odd donor denominator is a unit over
both graph boundary algebras. All four mixing entries are specialized
from the physical eta formulas, not taken as independent variables. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankBoundary (d0 d1)
open Receiving (mixing gauge inv)
open Receiving.ActualNumerators (mixLeft mixRight)
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def graphSource := Receiving.EtaArchive.actualSource (physicalBase o)

def witnessDonor (h : Fin 4) : CrossRuling.M 8 :=
  CrossRuling.cache ((CrossRuling.Om*CrossRuling.R h*
    CrossRuling.inv (CrossRuling.R 1)*CrossRuling.inv CrossRuling.Om).transpose)

def leftMix (j : Fin 4) : F :=
  (CrossRuling.mu o*OddJet.mix 0 j+(CrossRuling.mu o)^2*OddJet.mix 1 j-
    OddJet.mix 2 j)/(CrossRuling.mu o-CrossRuling.ell o)

def rightMix (j : Fin 4) : F :=
  (-CrossRuling.ell o*OddJet.mix 0 j-(CrossRuling.ell o)^2*OddJet.mix 1 j+
    OddJet.mix 2 j)/(CrossRuling.mu o-CrossRuling.ell o)

theorem graph_mixing_regular (i : Fin 3) (j : Fin 4) :
    At (context o)
      (mixing (physicalBase o) (gauge (physicalBase o))
        (Receiving.EtaArchive.correction (physicalBase o)) i j)
      (OddJet.mix i j) := by
  have h := Agent31GraphRankCross.transport_at o
    (Agent51GraphBoundaryMixing.mixing_binding o i j)
  have he := Agent33MarkedDescentPencils.mixing_map (baseFieldMap o) base
    (gauge base) (Receiving.EtaArchive.correction base) i j
  rw [Agent33MarkedDescentNaturality.gauge_map] at he
  have hc : (baseFieldMap o) ∘ Receiving.EtaArchive.correction base=
      Receiving.EtaArchive.correction (physicalBase o) := by
    funext j
    exact Agent33MarkedDescentPencils.correction_map (baseFieldMap o) base j
  change baseFieldMap o (mixing base (gauge base)
      (Receiving.EtaArchive.correction base) i j)=
    mixing (physicalBase o) (gauge (physicalBase o))
      ((baseFieldMap o) ∘ Receiving.EtaArchive.correction base) i j at he
  rw [hc] at he
  rw [he] at h
  exact h

theorem left_mix_regular (j : Fin 4) :
    At (context o) (mixLeft (graphSource o) (graphRoot o) (graphOther o) j)
      (leftMix o j) := by
  let C := context o
  have hl := root_regular o
  have hm := other_regular o
  have h := graph_mixing_regular o
  unfold mixLeft leftMix
  exact ModularRegularAt.div C
    (ModularRegularAt.sub C (ModularRegularAt.add C
      (ModularRegularAt.mul C hm (h 0 j))
      (ModularRegularAt.mul C (ModularRegularAt.pow C hm 2) (h 1 j))) (h 2 j))
    (ModularRegularAt.sub C hm hl)
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm)

theorem right_mix_regular (j : Fin 4) :
    At (context o) (mixRight (graphSource o) (graphRoot o) (graphOther o) j)
      (rightMix o j) := by
  let C := context o
  have hl := root_regular o
  have hm := other_regular o
  have h := graph_mixing_regular o
  unfold mixRight rightMix
  exact ModularRegularAt.div C
    (ModularRegularAt.add C (ModularRegularAt.sub C
      (ModularRegularAt.mul C (ModularRegularAt.neg C hl) (h 0 j))
      (ModularRegularAt.mul C (ModularRegularAt.pow C hl 2) (h 1 j))) (h 2 j))
    (ModularRegularAt.sub C hm hl)
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm)

theorem normD_regular (h : Fin 4) :
    MatAt (context o) (Receiving.DonorCompatibility.normD (graphSource o) h)
      (witnessDonor h) := by
  have ha := ModularRegularAt.matrix_mul (ctx o)
    (Agent27RankPhysical.donor_regular o h)
    (ModularRegularAt.matrix_inv (ctx o) (Agent27RankPhysical.donor_regular o 1) (by decide))
  have hb := Agent31GraphRankCross.transport_matrix o ha
  have hw : PhysicalSource.D anchor.physical h*inv (PhysicalSource.D anchor.physical 1)=
      witnessDonor h := by
    ext i j
    fin_cases h <;> fin_cases i <;> fin_cases j <;> decide
  rw [hw] at hb
  unfold Receiving.DonorCompatibility.normD
  change MatAt (context o) (PhysicalSource.D (physicalBase o).physical h*
      inv (PhysicalSource.D (physicalBase o).physical 1)) (witnessDonor h)
  rw [physicalBase,Agent31GraphRankPhysical.physical_map,
    Agent31GraphRankPhysical.donor_map,Agent31GraphRankPhysical.donor_map,
    Agent31GraphRankPhysical.inv_map _ _ (Agent31GraphRankPhysical.donor1_ne o),
    ← Matrix.map_mul]
  exact hb

def donorA : Matrix (Fin 8) (Fin 8) (L o) :=
  (d0 o*mixRight (graphSource o) (graphRoot o) (graphOther o) 3) •
      Receiving.DonorCompatibility.normD (graphSource o) 2-
    (d0 o*mixRight (graphSource o) (graphRoot o) (graphOther o) 1) •
      Receiving.DonorCompatibility.normD (graphSource o) 3

def donorB : Matrix (Fin 8) (Fin 8) (L o) :=
  (mixLeft (graphSource o) (graphRoot o) (graphOther o) 3+
      d1 o*mixRight (graphSource o) (graphRoot o) (graphOther o) 3) •
      Receiving.DonorCompatibility.normD (graphSource o) 2-
    (mixLeft (graphSource o) (graphRoot o) (graphOther o) 1+
      d1 o*mixRight (graphSource o) (graphRoot o) (graphOther o) 1) •
      Receiving.DonorCompatibility.normD (graphSource o) 3

def witnessDonorA : CrossRuling.M 8 :=
  ((-1/OddJet.em o)*rightMix o 3) • witnessDonor 2-
    ((-1/OddJet.em o)*rightMix o 1) • witnessDonor 3

def witnessDonorB : CrossRuling.M 8 :=
  (leftMix o 3+(-OddJet.el o/OddJet.em o)*rightMix o 3) • witnessDonor 2-
    (leftMix o 1+(-OddJet.el o/OddJet.em o)*rightMix o 1) • witnessDonor 3

theorem donorA_regular : MatAt (context o) (donorA o) (witnessDonorA o) := by
  let C := context o
  have hd := Agent31GraphRankBoundary.d0_regular o
  exact matrix_sub C
    (matrix_smul C (ModularRegularAt.mul C hd (right_mix_regular o 3)) (normD_regular o 2))
    (matrix_smul C (ModularRegularAt.mul C hd (right_mix_regular o 1)) (normD_regular o 3))

theorem donorB_regular : MatAt (context o) (donorB o) (witnessDonorB o) := by
  let C := context o
  have hd := Agent31GraphRankBoundary.d1_regular o
  exact matrix_sub C
    (matrix_smul C (ModularRegularAt.add C (left_mix_regular o 3)
      (ModularRegularAt.mul C hd (right_mix_regular o 3))) (normD_regular o 2))
    (matrix_smul C (ModularRegularAt.add C (left_mix_regular o 1)
      (ModularRegularAt.mul C hd (right_mix_regular o 1))) (normD_regular o 3))

def witnessDonorAt (i : Fin 2) : CrossRuling.M 8 :=
  witnessDonorA o+(OddJet.boundaryPoints o i).1 • witnessDonorB o

theorem donor_inverse_entries : ∀ i : Fin 2, ∀ a b : Fin 8,
    (CrossRuling.inv (CrossRuling.cache (witnessDonorAt o i))*
      witnessDonorAt o i) a b=(1 : CrossRuling.M 8) a b := by
  fin_cases o <;> decide

theorem donor_witness_ne (i : Fin 2) : (witnessDonorAt o i).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (donor_inverse_entries o i))
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

def graphDonor : Matrix (Fin 8) (Fin 8) (GraphBoundary o) :=
  (donorA o).map (ofGraph o)+graphZ o • (donorB o).map (ofGraph o)

theorem graphDonor_unit : IsUnit (graphDonor o) := by
  obtain ⟨A,hAj,hAm⟩ := matrix_lift (context o) (donorA_regular o)
  obtain ⟨B,hBj,hBm⟩ := matrix_lift (context o) (donorB_regular o)
  let N : Matrix (Fin 8) (Fin 8) (LocalBoundary o) :=
    A.map (ofLocal o)+z o • B.map (ofLocal o)
  have hr (i : Fin 2) : N.map (boundaryMark o i)=witnessDonorAt o i := by
    ext a b
    simp only [N,witnessDonorAt,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_mul,mark_of,mark_z]
    rw [← hAm,← hBm] <;> rfl
  have hg : N.map (boundaryMap o)=graphDonor o := by
    ext a b
    simp only [N,graphDonor,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_mul,map_of,map_z]
    rw [← hAj,← hBj] <;> rfl
  rw [← hg]
  exact graph_matrix_unit o N (fun i => by rw [hr]; exact donor_witness_ne o i)

/-- Bind the affine determinant certificate to the actual donor
mixture evaluated at the canonical boundary coordinates. -/
theorem graphDonor_binding :
    graphDonor o=
      (graphZ o*ofGraph o (mixLeft (graphSource o) (graphRoot o) (graphOther o) 3)+
        graphSecond o*ofGraph o (mixRight (graphSource o) (graphRoot o) (graphOther o) 3)) •
        (Receiving.DonorCompatibility.normD (graphSource o) 2).map (ofGraph o)-
      (graphZ o*ofGraph o (mixLeft (graphSource o) (graphRoot o) (graphOther o) 1)+
        graphSecond o*ofGraph o (mixRight (graphSource o) (graphRoot o) (graphOther o) 1)) •
        (Receiving.DonorCompatibility.normD (graphSource o) 3).map (ofGraph o) := by
  ext i j
  simp [graphDonor,donorA,donorB,graphSecond,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
