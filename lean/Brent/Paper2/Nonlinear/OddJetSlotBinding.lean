import Brent.Paper2.Nonlinear.OddJetAxisBinding
import Brent.Paper2.Nonlinear.CrossBoundaryPhysicalJet

/-! Bind the cancelled odd jet to the other worker's direct
four-slot evaluation of the actual source. No derivative
vanishing or boundary commutator identity is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetSlotBinding
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree FirstJetPath
open OddJetPhysical OddJetDonor OddJetClearing
open DonorDivisionActualCoefficients
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def constantHom : K →+* DualNumber K where
  toFun := cj
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp [cj]
  map_mul' _ _ := by
    apply TrivSqZeroExt.ext <;>
      simp [cj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem root_eq (p l m : K) :
    CrossBoundary.rootJet p l m=MovingRulingRootJets.root p l m := rfl

theorem constant_eq (a : K) :
    CrossBoundary.constantJet a=constantHom a := rfl

theorem sepInv_eq (p l m : K) (hne : l≠m) :
    CrossBoundary.separationJetInv p l m=sepInv p l m := by
  have h1 := CrossBoundary.separationJet_cancel p l m hne
  rw [root_eq,root_eq] at h1
  change sep p l m*CrossBoundary.separationJetInv p l m=1 at h1
  have h2 := sep_cancel p l m hne
  calc
    _ = CrossBoundary.separationJetInv p l m*
        (sep p l m*sepInv p l m) := by rw [h2,mul_one]
    _ = (sep p l m*CrossBoundary.separationJetInv p l m)*
        sepInv p l m := by ring
    _ = _ := by rw [h1,one_mul]

def etaSlot (b : GraphBase K) (j : Fin 4) : K :=
  etaRow (EtaArchive.actualSource b) j

def boundarySlot (b : GraphBase K) (i : Fin 3) (j : Fin 4) : K :=
  boundaryRow b (gauge b) i j

theorem mix0 (b : GraphBase K) (j : Fin 4) :
    CrossBoundary.mixConst b 0 j=
      boundarySlot b 0 j+cg b.physical*etaSlot b j := rfl

theorem mix1 (b : GraphBase K) (j : Fin 4) :
    CrossBoundary.mixConst b 1 j=etaSlot b j := by
  change boundaryRow b (gauge b) 1 j+1*etaSlot b j=_
  have h : boundaryRow b (gauge b) 1 j=0 := rfl
  rw [h,one_mul,zero_add]

theorem mix2_eq (b : GraphBase K) (j : Fin 4) :
    CrossBoundary.mixConst b 2 j=
      boundarySlot b 2 j+b.A*etaSlot b j := rfl

def qJet (b : GraphBase K) (x : DualNumber K) : DualNumber K :=
  x*x+constantHom (cg b.physical)*x-constantHom b.A

theorem qJet_explicit (b : GraphBase K) (x dx : K) :
    qJet b (⟨x,dx⟩ : DualNumber K)=
      ⟨qscalar b x,(2*x+cg b.physical)*dx⟩ := by
  apply TrivSqZeroExt.ext <;>
    simp [qJet,constantHom,cj,qscalar,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul] <;> ring

theorem mixLeft_uncleared (b : GraphBase K) (p l m : K)
    (hne : l≠m) (j : Fin 4) :
    CrossBoundary.mixLeftJet b p l m j=
      sepInv p l m*
        (MovingRulingRootJets.root p m l*constantHom (boundarySlot b 0 j)-
          constantHom (boundarySlot b 2 j)+
          qJet b (MovingRulingRootJets.root p m l)*constantHom (etaSlot b j)) := by
  unfold CrossBoundary.mixLeftJet
  rw [sepInv_eq p l m hne,root_eq,mix0,mix1,mix2_eq]
  simp only [constant_eq,map_add,map_mul,qJet]
  ring

theorem mixRight_swapped (b : GraphBase K) (p l m : K) (hne : l≠m)
    (j : Fin 4) :
    CrossBoundary.mixRightJet b p l m j=
      CrossBoundary.mixLeftJet b p m l j := by
  let L := MovingRulingRootJets.root p l m
  let M := MovingRulingRootJets.root p m l
  have h1 : (M-L)*sepInv p l m=1 := sep_cancel p l m hne
  have h2 : (L-M)*sepInv p m l=1 := sep_cancel p m l hne.symm
  have hrec : sepInv p m l= -sepInv p l m := by
    calc
      _ = sepInv p m l*((M-L)*sepInv p l m) := by rw [h1,mul_one]
      _ = -((L-M)*sepInv p m l)*sepInv p l m := by ring
      _ = _ := by rw [h2,neg_one_mul]
  unfold CrossBoundary.mixRightJet CrossBoundary.mixLeftJet
  rw [sepInv_eq p l m hne,sepInv_eq p m l hne.symm,hrec]
  simp only [root_eq]
  ring

theorem physical_scalar_slot (b : GraphBase K) (p l m : K) (hne : l≠m) :
    CrossBoundary.mixLeftJet b p l m 0=
      sepInv p l m*(MovingRulingRootJets.root p m l*cj (Ea b)-cj (Ec b)) := by
  rw [mixLeft_uncleared b p l m hne]
  have he : etaSlot b 0=0 := rfl
  rw [he,map_zero,mul_zero,add_zero]
  rfl

/-- Exact numerator identity for the two odd donor rows. The eta
term is multiplied by the moving graph quadratic, not set to zero
before differentiation. -/
theorem physical_donor_row (b : GraphBase K) (p l m : K) (hne : l≠m)
    (h : Fin 2) :
    (if h=0 then
      CrossBoundary.mixLeftJet b p l m 1 • dj (D b.physical 2) 0+
      CrossBoundary.mixLeftJet b p l m 2 • dj (D b.physical 3) 0
    else
      CrossBoundary.mixLeftJet b p l m 3 • dj (D b.physical 2) 0-
      CrossBoundary.mixLeftJet b p l m 1 • dj (D b.physical 3) 0)=
      sepInv p l m • donorJet b m (MovingRulingRootJets.velocity p m l) h := by
  have hq : qJet b (MovingRulingRootJets.root p m l)=
      (⟨qscalar b m,(2*m+cg b.physical)*MovingRulingRootJets.velocity p m l⟩ :
        DualNumber K) := qJet_explicit b m _
  have hbind (j : Fin 4) :
      CrossBoundary.mixLeftJet b p l m j=
        sepInv p l m*
          (MovingRulingRootJets.root p m l*constantHom (boundarySlot b 0 j)-
            constantHom (boundarySlot b 2 j)+
            qJet b (MovingRulingRootJets.root p m l)*constantHom (etaSlot b j)) :=
    mixLeft_uncleared b p l m hne j
  -- Separate the two rows, use only the 2 by 2 slot definitions.
  fin_cases h
  all_goals
    simp only [if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false,hbind,
      hq,donorJet,ActualDonorCancellation.Ba,ActualDonorCancellation.Bc,
      ActualDonorCancellation.E,fullMix,boundaryMatrix,etaMatrix,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
    simp only [← smul_smul,add_smul,sub_smul,smul_add,smul_sub]
    ext i j
    apply TrivSqZeroExt.ext <;>
      simp [dj,MovingRulingRootJets.root,constantHom,cj,etaSlot,etaRow,boundarySlot,
        EtaArchive.actualSource,Matrix.add_apply,Matrix.sub_apply,
        Matrix.smul_apply,smul_eq_mul,TrivSqZeroExt.fst_mul,DualNumber.snd_mul] <;>
      ring

theorem direct_slot_binding (b : GraphBase K) (p l m : K) (hne : l≠m)
    (h : Fin 2) :
    CrossBoundary.oddSlotJet b p
      (CrossBoundary.mixLeftJet b p l m) h=physicalT b p l m h := by
  rw [CrossBoundary.oddSlotJet,physical_scalar_slot b p l m hne,
    physical_donor_row b p l m hne h,physicalT,
    Matrix.mul_smul,← smul_smul,← smul_add]
  rfl

/-- Both slots of the independently built moving affine numerator
are the same matrices as those entering the packed derivative. -/
theorem moving_affine_binding (b : GraphBase K) (p l m : K)
    (hne : l≠m) (h : Fin 2) :
    CrossBoundary.movingOddAffine b p l m h=
      OddJetCoefficients.physicalOddAffine b p l m h := by
  funext i
  fin_cases i
  · rfl
  · exact direct_slot_binding b p l m hne h
  · have hswap : CrossBoundary.mixRightJet b p l m=
        CrossBoundary.mixLeftJet b p m l := by
      funext j
      exact mixRight_swapped b p l m hne j
    change CrossBoundary.oddSlotJet b p
      (CrossBoundary.mixRightJet b p l m) h=physicalT b p m l h
    rw [hswap,direct_slot_binding b p m l hne.symm h]

end
end Brent.Paper2.Nonlinear.Receiving.OddJetSlotBinding
