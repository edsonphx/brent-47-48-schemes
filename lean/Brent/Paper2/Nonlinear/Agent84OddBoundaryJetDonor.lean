import Brent.Paper2.Nonlinear.Agent84OddBoundaryJetNormalization
import Brent.Paper2.Nonlinear.Agent62BoundaryJetPhysicalRows
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryJetUnits
import Brent.Paper2.Nonlinear.Agent28OddJetSlotBinding

/-! Exact donor-only binding of the actual moving numerator. The
normalization by the donor reference is constant; the physical
multiplier epsL and the two moving root weights are retained. -/
namespace Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Agent62BoundaryJet
open Receiving PhysicalSource FirstJetPath
open Receiving.Agent26CrossBoundary (mixLeftJet mixRightJet mixLeftJet_fst mixRightJet_fst
  oddSlotJet movingOddAffine jetFst)
open Receiving.Agent28OddJetSlotBinding (constantHom moving_affine_binding)
open Receiving.Agent28OddJetCoefficients (physicalOddAffine)
open Receiving.Agent32OddInterior (jetAffine)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0

local notation "b" => physicalBase o
local notation "p" => Agent31GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "c" => actualFirst o
local notation "d" => actualSecond o
abbrev BM := Matrix (Fin 8) (Fin 8) (BJ o)

def fixedHom : L o →+* BJ o := (liftCoeffs o).comp constantHom
def frozen (A : Matrix (Fin 8) (Fin 8) (L o)) : BM o := A.map (fixedHom o)
def multiplier : BM o := (epsL b p).map (liftCoeffs o)
def weights (i : Fin 4) : BJ o :=
  c*liftCoeffs o (mixLeftJet b p l m i)+d*liftCoeffs o (mixRightJet b p l m i)
def rawMix (h : Fin 2) : BM o :=
  if h=0 then weights o 1 • frozen o (D b.physical 2)+
      weights o 2 • frozen o (D b.physical 3)
  else weights o 3 • frozen o (D b.physical 2)-
      weights o 1 • frozen o (D b.physical 3)
def normD (i : Fin 4) : BM o :=
  frozen o (DonorCompatibility.normD (graphSource o) i)
def donorMix (h : Fin 2) : BM o :=
  if h=0 then weights o 1 • normD o 2+weights o 2 • normD o 3
  else weights o 3 • normD o 2-weights o 1 • normD o 3
def donorFactor (h : Fin 2) : BM o := multiplier o*donorMix o h
def Dref : BM o := frozen o (D b.physical 1)
def movingN (h : Fin 2) : BM o :=
  jetAffine (liftCoeffs o) (physicalOddAffine b p l m h) c d

theorem map_dj_const (A : Matrix (Fin 8) (Fin 8) (L o)) :
    (dj A 0).map (liftCoeffs o)=frozen o A := by
  ext i j
  rfl

theorem weight_zero : 1+weights o 0=0 := by
  have h := (actual_boundary_equations o).2.2.1
  change 1+liftCoeffs o (mixLeftJet b p l m 0)*c+
    liftCoeffs o (mixRightJet b p l m 0)*d=0 at h
  unfold weights
  linear_combination h

/-- The full odd affine numerator reduces to the two donor slots
on the actual moving line. No cancellation of a singular matrix
or division by the vanishing scalar is used. -/
theorem numerator_raw (h : Fin 2) :
    movingN o h=multiplier o*rawMix o h := by
  have hs : movingN o h=(1+weights o 0) •
      frozen o (R b.physical (ActualNumerators.oddIndex h))+
      multiplier o*rawMix o h := by
    rw [movingN,← moving_affine_binding b p l m (distinct o)]
    fin_cases h <;>
      simp only [jetAffine,movingOddAffine,oddSlotJet,rawMix,weights,multiplier,
        Matrix.cons_val_zero,Matrix.cons_val_succ,show (1 : Fin 2)≠0 by decide,
        if_true,if_false,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,
        Matrix.map_smul,map_dj_const,Matrix.mul_add,Matrix.mul_sub,
        Matrix.mul_smul,smul_add,smul_sub,smul_smul,add_smul,one_smul] <;>
      module
  rw [hs,weight_zero,zero_smul,zero_add]

theorem normD_ref (i : Fin 4) :
    normD o i*Dref o=frozen o (D b.physical i) := by
  unfold normD Dref frozen
  rw [← Matrix.map_mul]
  congr 1
  change D b.physical i*inv (D b.physical 1)*D b.physical 1=D b.physical i
  rw [mul_assoc,inv_left _ (Receiving.Agent57GraphAxis.physical_graph_donor o),mul_one]

theorem donor_raw (h : Fin 2) :
    donorMix o h*Dref o=rawMix o h := by
  fin_cases h <;>
    simp [donorMix,rawMix,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,normD_ref]

theorem numerator_donor (h : Fin 2) :
    movingN o h=donorFactor o h*Dref o := by
  rw [numerator_raw,donorFactor,mul_assoc,donor_raw]

theorem frozen_value (A : Matrix (Fin 8) (Fin 8) (L o)) :
    (frozen o A).map valueHom=A.map (ofGraph o) := by
  ext i j
  rfl

theorem weight_value (i : Fin 4) :
    (weights o i).fst=
      graphZ o*ofGraph o (ActualNumerators.mixLeft (graphSource o) l m i)+
      graphSecond o*ofGraph o (ActualNumerators.mixRight (graphSource o) l m i) := by
  have hL := mixLeftJet_fst b p l m i
  have hR := mixRightJet_fst b p l m i
  change (mixLeftJet b p l m i).fst=_ at hL
  change (mixRightJet b p l m i).fst=_ at hR
  simp [weights,TrivSqZeroExt.fst_mul,liftCoeffs,Agent62BoundaryJet.dualMap,
    (actual_boundary_equations o).1,(actual_boundary_equations o).2.1,hL,hR,graphSource]

theorem multiplier_value : (multiplier o).map valueHom=1 := by
  ext i j
  change ofGraph o ((1 : Matrix (Fin 8) (Fin 8) (L o)) i j)=_
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem donorMix1_value : (donorMix o 1).map valueHom=graphDonor o := by
  rw [graphDonor_binding]
  simp only [donorMix,show (1 : Fin 2)≠0 by decide,if_false,
    Matrix.map_sub,Matrix.map_smul,normD,frozen_value]
  change (weights o 3).fst • _-(weights o 1).fst • _=_
  rw [weight_value,weight_value]

theorem donorFactor1_value : (donorFactor o 1).map valueHom=graphDonor o := by
  rw [donorFactor,Matrix.map_mul,multiplier_value,one_mul,donorMix1_value]

theorem donorFactor1_unit : IsUnit (donorFactor o 1) := by
  apply dual_matrix_unit
  rw [donorFactor1_value]
  exact graphDonor_unit o

theorem reference_unit : IsUnit (Dref o) := by
  apply dual_matrix_unit
  rw [Dref,frozen_value]
  exact graphD_unit o

theorem movingN1_unit : IsUnit (movingN o 1) := by
  rw [numerator_donor]
  exact (donorFactor1_unit o).mul (reference_unit o)

end
end Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
