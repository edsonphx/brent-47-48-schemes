import Brent.Paper2.Nonlinear.Agent41OddDerivativeReference
import Brent.Paper2.Nonlinear.Agent28OddJetSlotBinding
import Brent.Paper2.Nonlinear.Agent29FinalRemainder

/-! Exact identification of the constant 448-vector with the
physical reduced remainder at the graph boundary. This allows an
independently established constant vanishing identity to be reused
without an additional coefficient comparison hypothesis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
open PhysicalSource PhysicalReference FirstJetPath
open ActualOddRulingDegree ActualAffineInverse SourceAffineBinding
open Agent28OddJetClearing Agent28OddJetCoefficients
open Agent26CrossBoundary (jetFst)
open Agent32OddInterior
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem odd_affine_value (b : GraphBase K) (p l m a d : K)
    (hne : l≠m) (hQ : (Q b).det≠0) (h : Fin 2) (i : Fin 3) :
    (physicalOddAffine b p l m h i).map jetFst=
      ActualNumerators.oddAffine (EtaArchive.actualSource b) ⟨0,a,d⟩ l m h i := by
  rw [← Agent28OddJetSlotBinding.moving_affine_binding b p l m hne h]
  exact Agent26CrossBoundary.movingOddAffine_fst b p l m h a d hQ i

theorem inverse_slots_value (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m : K) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b l).det≠0) (hM : (refR b m).det≠0)
    (hL : (Lfull b l).det≠0) (hN : (Lfull b m).det≠0)
    (ch : Fin 2) (i : Fin 3) :
    (inverseAffineJet b p l m ch i).map jetFst=
      Agent29FinalRemainder.inverseSlots b l m ch i := by
  have j0l := J0_jet_value b u l (Worker04.velocity p l m) hR hL
  have j0m := J0_jet_value b u m (Worker04.velocity p m l) hM hN
  have j1l := J1_jet_value b u l (Worker04.velocity p l m) hd hc hr hR hL
  have j1m := J1_jet_value b u m (Worker04.velocity p m l) hd hc hr hM hN
  fin_cases ch <;> fin_cases i <;>
    simp [inverseAffineJet,Agent29FinalRemainder.inverseSlots,
      ActualNumerators.inverseAffine,j0l,j0m,j1l,j1m,Matrix.map_apply]

theorem triple_coefficient_value (A B C : Fin 3 → JM (K:=K))
    (i j : Fin 8) :
    CubicReduction.mapCoeff jetFst (tripleRing A B C i j)=
      ActualNumerators.tripleCoeff (fun k => (A k).map jetFst)
        (fun k => (B k).map jetFst) (fun k => (C k).map jetFst) i j := by
  simp only [tripleRing,ActualNumerators.tripleCoeff,CubicReduction.mapCoeff,
    map_add,← Matrix.map_mul,Matrix.map_apply]

theorem comm_coefficient_value (A B C : Fin 3 → JM (K:=K))
    (i j : Fin 8) :
    CubicReduction.mapCoeff jetFst (commRing A B C i j)=
      ActualNumerators.commCoeff (fun k => (A k).map jetFst)
        (fun k => (B k).map jetFst) (fun k => (C k).map jetFst) i j := by
  have h (x y : CubicReduction.Coeff (DualNumber K)) :
      CubicReduction.mapCoeff jetFst (diff x y)=
        ActualCubic.difference (CubicReduction.mapCoeff jetFst x)
          (CubicReduction.mapCoeff jetFst y) := by
    cases x; cases y
    simp [diff,ActualCubic.difference,CubicReduction.mapCoeff]
  simp only [commRing,ActualNumerators.commCoeff,h,triple_coefficient_value]

theorem reduced_coefficient_value (n q : CubicReduction.Coeff (DualNumber K)) :
    CubicReduction.mapCoeff jetFst (reduceJet n q)=
      CubicReduction.reduce (CubicReduction.mapCoeff jetFst n)
        (CubicReduction.mapCoeff jetFst q) := by
  unfold reduceJet CubicReduction.reduce
  rw [CubicReduction.map_reduction]
  congr 1
  simp [CubicReduction.mapCoeff,pivotInv,Worker17.reciprocal,
    Agent26CrossBoundary.jetFst_apply,TrivSqZeroExt.fst_mul,div_eq_mul_inv]

theorem actual_remainder_value (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m a d : K) (hne : l≠m) (hQ : (Q b).det≠0)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b l).det≠0) (hM : (refR b m).det≠0)
    (hL : (Lfull b l).det≠0) (hN : (Lfull b m).det≠0)
    (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff jetFst (actualReduced b p l m ch i j)=
      Agent29FinalRemainder.reduced b ⟨0,a,d⟩ l m ch i j := by
  have hA (h : Fin 2) :
      (fun k => (physicalOddAffine b p l m h k).map jetFst)=
        ActualNumerators.oddAffine (EtaArchive.actualSource b) ⟨0,a,d⟩ l m h :=
    funext (odd_affine_value b p l m a d hne hQ h)
  have hB : (fun k => (inverseAffineJet b p l m ch k).map jetFst)=
      Agent29FinalRemainder.inverseSlots b l m ch :=
    funext (inverse_slots_value b u p l m hd hc hr hR hM hL hN ch)
  rw [actualReduced,reduced_coefficient_value,cubic_jet_value,
    oddCoeffJet,comm_coefficient_value,hA 0,hA 1,hB] <;> rfl

theorem vector_value (n : CubicReduction.Coeff (DualNumber K))
    (ch : Nat) (k : Fin 7) :
    jetFst (CubicReduction.vector n ch k)=
      CubicReduction.vector (CubicReduction.mapCoeff jetFst n) ch k := by
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.mapCoeff] <;>
    split_ifs <;> rfl

/-- The constant entries have exactly the archived packing, rather
than just the same span or a permutation of the columns. -/
theorem graph_packed_value (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m a d : K) (hne : l≠m) (hQ : (Q b).det≠0)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b l).det≠0) (hM : (refR b m).det≠0)
    (hL : (Lfull b l).det≠0) (hN : (Lfull b m).det≠0) :
    (fun t => jetFst (graphPacked b p l m t))=
      Agent29FinalRemainder.packed b ⟨0,a,d⟩ l m := by
  funext t
  rw [graphPacked_entry,coefficientEntry,vector_value,
    actual_remainder_value b u p l m a d hne hQ hd hc hr hR hM hL hN] <;> rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
