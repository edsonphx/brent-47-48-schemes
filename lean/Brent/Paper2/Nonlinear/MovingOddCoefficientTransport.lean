import Brent.Paper2.Nonlinear.MovingMultiplierTransport
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryMixing

/-! Exact transport of all four original odd mixing slots and the
physical odd numerator. The six base coordinates are fixed; both
ordered roots and their separation move through the regular ring. -/
namespace Brent.Paper2.Nonlinear.MovingReferenceTransport
open Receiving Receiving.FirstJetPath Receiving.Agent26CrossBoundary
open Receiving.ActualNumerators
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent49CrossRigidityFixedField Agent33MarkedDescentNaturality
open Agent2RegularRootJet (localJet)
open Agent2MovingTransport ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem mixing_constant_map {F G : Type*} [Field F] [Field G]
    [CharZero F] [CharZero G] [DecidableEq F] [DecidableEq G] (f : F →+* G)
    (b : GraphBase F) (i : Fin 3) (j : Fin 4) :
    f (mixConst b i j)=mixConst (mapGraph f b) i j := by
  have he : f ∘ EtaArchive.correction b=EtaArchive.correction (mapGraph f b) :=
    funext (Agent33MarkedDescentPencils.correction_map f b)
  simp only [mixConst,EtaArchive.actualSource,
    Agent33MarkedDescentPencils.mixing_map,gauge_map,he]

theorem mixing_constant_regular (i : Fin 3) (j : Fin 4) :
    At (ctx o) (mixConst base i j) (mixConst anchor i j) :=
  Agent51GraphBoundaryMixing.mixing_regular o i j

theorem mixing_constant_transport (i : Fin 3) (j : Fin 4) :
    transport (ctx o) (localJet o) (mixing_constant_regular o i j)=
      constantJet (mixConst (physicalBase o) i j) := by
  change Agent2RegularRootJet.value o (mixing_constant_regular o i j)=_
  rw [Agent2RegularRootJet.value_fixed o _ (mixConst fixedBase i j)
    (by rw [mixing_constant_map,fixedBase_map])]
  rw [mixing_constant_map,fixedBase_graph]

theorem separation_mark_nonzero : CrossRuling.mu o-CrossRuling.ell o≠0 :=
  sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm

theorem separation_inverse_transport :
    transport (ctx o) (localJet o)
      (ModularRegularAt.inv (ctx o)
        (ModularRegularAt.sub (ctx o) (Agent27RankReference.second_regular o)
          (first_regular o)) (separation_mark_nonzero o))=
      separationJetInv (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) := by
  apply transport_inv_eq
  rw [transport_sub,left_root_transport,right_root_transport]
  exact separationJet_cancel _ _ _ (Agent31GraphRankLocal.distinct o)

theorem mixing_left_regular (j : Fin 4) :
    At (ctx o) (mixLeft (EtaArchive.actualSource base) firstRoot secondRoot j)
      (mixLeft (EtaArchive.actualSource anchor) (CrossRuling.ell o) (CrossRuling.mu o) j) :=
  ModularRegularAt.div (ctx o)
    (ModularRegularAt.sub (ctx o)
      (ModularRegularAt.add (ctx o)
        (ModularRegularAt.mul (ctx o) (Agent27RankReference.second_regular o)
          (mixing_constant_regular o 0 j))
        (ModularRegularAt.mul (ctx o)
          (ModularRegularAt.pow (ctx o) (Agent27RankReference.second_regular o) 2)
          (mixing_constant_regular o 1 j))) (mixing_constant_regular o 2 j))
    (ModularRegularAt.sub (ctx o) (Agent27RankReference.second_regular o)
      (first_regular o)) (separation_mark_nonzero o)

theorem mixing_right_regular (j : Fin 4) :
    At (ctx o) (mixRight (EtaArchive.actualSource base) firstRoot secondRoot j)
      (mixRight (EtaArchive.actualSource anchor) (CrossRuling.ell o) (CrossRuling.mu o) j) :=
  ModularRegularAt.div (ctx o)
    (ModularRegularAt.add (ctx o)
      (ModularRegularAt.sub (ctx o)
        (ModularRegularAt.mul (ctx o) (ModularRegularAt.neg (ctx o) (first_regular o))
          (mixing_constant_regular o 0 j))
        (ModularRegularAt.mul (ctx o)
          (ModularRegularAt.pow (ctx o) (first_regular o) 2)
          (mixing_constant_regular o 1 j))) (mixing_constant_regular o 2 j))
    (ModularRegularAt.sub (ctx o) (Agent27RankReference.second_regular o)
      (first_regular o)) (separation_mark_nonzero o)

theorem mixing_left_transport (j : Fin 4) :
    transport (ctx o) (localJet o) (mixing_left_regular o j)=
      mixLeftJet (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) j := by
  let C := ctx o
  let f := localJet o
  let hn := ModularRegularAt.sub C
    (ModularRegularAt.add C
      (ModularRegularAt.mul C (Agent27RankReference.second_regular o)
        (mixing_constant_regular o 0 j))
      (ModularRegularAt.mul C
        (ModularRegularAt.pow C (Agent27RankReference.second_regular o) 2)
        (mixing_constant_regular o 1 j))) (mixing_constant_regular o 2 j)
  let hd := ModularRegularAt.sub C (Agent27RankReference.second_regular o) (first_regular o)
  rw [transport_congr C f (mixing_left_regular o j)
    (ModularRegularAt.mul C hn (ModularRegularAt.inv C hd (separation_mark_nonzero o)))
    (div_eq_mul_inv _ _)]
  simp only [hn,hd,transport_mul,transport_sub,transport_add,transport_pow,
    separation_inverse_transport,mixing_constant_transport,right_root_transport]
  unfold mixLeftJet
  ring

theorem mixing_right_transport (j : Fin 4) :
    transport (ctx o) (localJet o) (mixing_right_regular o j)=
      mixRightJet (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) j := by
  let C := ctx o
  let f := localJet o
  let hn := ModularRegularAt.add C
    (ModularRegularAt.sub C
      (ModularRegularAt.mul C (ModularRegularAt.neg C (first_regular o))
        (mixing_constant_regular o 0 j))
      (ModularRegularAt.mul C (ModularRegularAt.pow C (first_regular o) 2)
        (mixing_constant_regular o 1 j))) (mixing_constant_regular o 2 j)
  let hd := ModularRegularAt.sub C (Agent27RankReference.second_regular o) (first_regular o)
  rw [transport_congr C f (mixing_right_regular o j)
    (ModularRegularAt.mul C hn (ModularRegularAt.inv C hd (separation_mark_nonzero o)))
    (div_eq_mul_inv _ _)]
  simp only [hn,hd,transport_mul,transport_sub,transport_add,transport_neg,transport_pow,
    separation_inverse_transport,mixing_constant_transport,left_root_transport]
  unfold mixRightJet
  ring

/-- A regular lift of one physical odd slot, together with both its
generic value and full moving dual value. -/
theorem odd_slot_lift (a : Fin 4 → K) (a₀ : Fin 4 → E)
    (ha : ∀ j, At (ctx o) (a j) (a₀ j)) (aJet : Fin 4 → DualNumber (L o))
    (hJet : ∀ j, transport (ctx o) (localJet o) (ha j)=aJet j) (h : Fin 2) :
    ∃ M : Matrix (Fin 8) (Fin 8) (Local o),
      M.map (emb o)=oddCoefficient (EtaArchive.actualSource base)
        (Agent34PhysicalUnits.orderedInput 0 0) a h ∧
      M.map (localJet o)=oddSlotJet (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o)) aJet h := by
  let C := ctx o
  let f := localJet o
  let hD := fun k => Agent27RankPhysical.donor_regular o k
  let hR := Agent27RankPhysical.receiver_regular o (oddIndex h)
  let hLeft := matrix_add C (matrix_smul C (ha 1) (hD 2))
    (matrix_smul C (ha 2) (hD 3))
  let hRight := matrix_sub C (matrix_smul C (ha 3) (hD 2))
    (matrix_smul C (ha 1) (hD 3))
  by_cases hh : h=0
  · obtain ⟨M,hMe,_⟩ := matrix_lift C
      (matrix_add C (matrix_smul C (ha 0) hR)
        (matrix_mul C (multiplier_regular o) hLeft))
    refine ⟨M,?_,?_⟩
    · simpa only [oddCoefficient,hh,if_true] using hMe
    · rw [← transportMatrix_of_lift C f _ M hMe]
      simp only [hLeft,hR,hD,transportMatrix_add,transportMatrix_mul,
        transportMatrix_smul,hJet,multiplier_transport,receiver_transport,donor_transport]
      simp only [oddSlotJet,hh,if_true]
      rfl
  · obtain ⟨M,hMe,_⟩ := matrix_lift C
      (matrix_add C (matrix_smul C (ha 0) hR)
        (matrix_mul C (multiplier_regular o) hRight))
    refine ⟨M,?_,?_⟩
    · simpa only [oddCoefficient,hh,if_false] using hMe
    · rw [← transportMatrix_of_lift C f _ M hMe]
      simp only [hRight,hR,hD,transportMatrix_add,transportMatrix_sub,
        transportMatrix_mul,transportMatrix_smul,hJet,multiplier_transport,
        receiver_transport,donor_transport]
      simp only [oddSlotJet,hh,if_false]
      rfl

/-- All three actual odd affine slots lift simultaneously. -/
theorem odd_affine_lift (h : Fin 2) :
    ∃ A : Fin 3 → Matrix (Fin 8) (Fin 8) (Local o),
      (∀ k, (A k).map (emb o)=oddAffine (EtaArchive.actualSource base)
        (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot h k) ∧
      (∀ k, (A k).map (localJet o)=movingOddAffine (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) h k) := by
  obtain ⟨R,hRe,_⟩ := matrix_lift (ctx o)
    (Agent27RankPhysical.receiver_regular o (oddIndex h))
  have hRj : R.map (localJet o)=dj (PhysicalSource.R (physicalBase o).physical (oddIndex h)) 0 := by
    rw [← transportMatrix_of_lift (ctx o) (localJet o) _ R hRe,receiver_transport]
    rfl
  obtain ⟨A,hAe,hAj⟩ := odd_slot_lift o _ _ (mixing_left_regular o)
    _ (mixing_left_transport o) h
  obtain ⟨B,hBe,hBj⟩ := odd_slot_lift o _ _ (mixing_right_regular o)
    _ (mixing_right_transport o) h
  refine ⟨![R,A,B],?_,?_⟩
  · intro k
    fin_cases k
    · exact hRe
    · exact hAe
    · exact hBe
  · intro k
    fin_cases k
    · exact hRj
    · exact hAj
    · exact hBj

end
end Brent.Paper2.Nonlinear.MovingReferenceTransport
