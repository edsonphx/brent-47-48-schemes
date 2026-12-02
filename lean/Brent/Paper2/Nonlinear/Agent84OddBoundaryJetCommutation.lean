import Brent.Paper2.Nonlinear.Agent84OddBoundaryJetDonor

/-! The moving multiplier is a rational expression in the frozen
normalized donor X. Thus it commutes with the complete donor algebra,
including both intertwining blocks used by the graph unit certificate. -/
namespace Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Agent62BoundaryJet
open Receiving PhysicalSource FirstJetPath
open CrossProjectorBinding (Even8)
open Receiving.Agent32OddInterior (Odd8)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
local notation "b" => physicalBase o
local notation "p" => Agent31GraphRankJet.p o

theorem field_normX :
    DonorCompatibility.normD (graphSource o) 0=X b := by
  simp [DonorCompatibility.normD,graphSource,EtaArchive.actualSource,X,cache_eq]

theorem field_donor_commutes (i j : Fin 4) :
    Commute (DonorCompatibility.normD (graphSource o) i)
      (DonorCompatibility.normD (graphSource o) j) := by
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 0
  exact DonorAlgebra.physical_commutes b.physical op.graph.physical op.donor i j

theorem field_multiplier_commutes (i : Fin 4) :
    Commute (DonorCompatibility.normD (graphSource o) i)
      (-(inv (Q b)*dir b p)) := by
  let A := DonorCompatibility.normD (graphSource o) i
  have hx : Commute A (X b) := by
    rw [← field_normX o]
    exact field_donor_commutes o i 0
  have hq : Commute A (Q b) := by
    rw [Q,cache_eq]
    exact ((hx.mul_right hx).sub_right
      (DonorCompatibility.commute_smul _ _ _ hx)).sub_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hd : Commute A (dir b p) :=
    (DonorCompatibility.commute_one _).sub_right
      (DonorCompatibility.commute_smul _ _ _ hx)
  have hk := (DonorCompatibility.commute_inverse A (Q b)
    (Receiving.Agent57GraphAxis.physical_graph_Q o) hq).mul_right hd
  show A*(-(inv (Q b)*dir b p))=(-(inv (Q b)*dir b p))*A
  rw [Matrix.mul_neg,Matrix.neg_mul,hk.eq]

theorem normD_pair_commutes (i j : Fin 4) :
    Commute (normD o i) (normD o j) := by
  show normD o i*normD o j=normD o j*normD o i
  unfold normD frozen
  rw [← Matrix.map_mul,← Matrix.map_mul,(field_donor_commutes o i j).eq]

theorem multiplier_commutes (i : Fin 4) :
    Commute (normD o i) (multiplier o) := by
  show normD o i*multiplier o=multiplier o*normD o i
  rw [normD,← map_dj_const o,multiplier,← Matrix.map_mul,← Matrix.map_mul]
  congr 1
  simp only [epsL,dj_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add,(field_multiplier_commutes o i).eq]

private theorem commute_scalar (A B : BM o) (a : BJ o) (h : Commute A B) :
    Commute A (a • B) := by
  show A*(a • B)=(a • B)*A
  rw [Matrix.mul_smul,Matrix.smul_mul,h.eq]

theorem donorMix_commutes (i : Fin 4) (h : Fin 2) :
    Commute (normD o i) (donorMix o h) := by
  have h2 := normD_pair_commutes o i 2
  have h3 := normD_pair_commutes o i 3
  fin_cases h
  · simpa [donorMix] using
      (commute_scalar o _ _ (weights o 1) h2).add_right
        (commute_scalar o _ _ (weights o 2) h3)
  · simpa [donorMix] using
      (commute_scalar o _ _ (weights o 3) h2).sub_right
        (commute_scalar o _ _ (weights o 1) h3)

theorem donorFactor_commutes (i : Fin 4) (h : Fin 2) :
    Commute (normD o i) (donorFactor o h) :=
  (multiplier_commutes o i).mul_right (donorMix_commutes o i h)

theorem normD0_value : (normD o 0).map valueHom=graphX o := by
  rw [normD,field_normX,frozen_value,graphX]

theorem normD3_value : (normD o 3).map valueHom=graphY o := by
  rw [normD,frozen_value,graphY]

theorem normD0_even : Even8 (normD o 0) := by
  rw [normD,field_normX]
  intro i j hij
  change fixedHom o (X b i j)=0
  rw [CubicBalance.even_X b (Receiving.Agent57GraphAxis.physical_graph_donor o) i j hij,
    map_zero]

theorem multiplier_even : Even8 (multiplier o) := by
  let hd := Receiving.Agent57GraphAxis.physical_graph_donor o
  have hx := CubicBalance.even_X b hd
  have hq := CubicBalance.even_Q b hd
  have hv : CubicBalance.even (dir b p) :=
    CubicBalance.even_sub CubicBalance.even_one (CubicBalance.even_smul _ hx)
  have hm := CubicBalance.even_mul
    (CubicBalance.even_inv hq (Receiving.Agent57GraphAxis.physical_graph_Q o)) hv
  intro i j hij
  change liftCoeffs o (⟨(1 : M8 (K:=L o)) i j,
    (-(inv (Q b)*dir b p)) i j⟩ : DualNumber (L o))=0
  rw [CubicBalance.even_one i j hij,Matrix.neg_apply,hm i j hij,neg_zero]
  exact map_zero _

theorem rawMix_odd (h : Fin 2) : Odd8 (rawMix o h) := by
  intro i j hij
  have h2 := (Worker11.odd_support _).mp (Worker11.donor_odd b.physical 2 (by decide))
  have h3 := (Worker11.odd_support _).mp (Worker11.donor_odd b.physical 3 (by decide))
  fin_cases h <;>
    simp [rawMix,frozen,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.map_apply,h2 i j hij,h3 i j hij]

theorem movingN_odd (h : Fin 2) : Odd8 (movingN o h) := by
  intro i j hij
  rw [numerator_raw,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i.val/4=k.val/4
  · rw [rawMix_odd o h k j (hik.symm.trans hij),mul_zero]
  · rw [multiplier_even o i k hik,zero_mul]

end
end Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
