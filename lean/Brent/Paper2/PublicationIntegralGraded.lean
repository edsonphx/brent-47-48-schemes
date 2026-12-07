import Brent.Paper2.PublicationAssociatedGraded
import Brent.Formal.PublicationMixedGraded
import Brent.Paper2.IntegralLocalCompletion

/-! The original integral marked local ring has one additional
associated-graded generator, the uniformizer 3, even though its
completed chart has only 151 formal variables. -/
namespace Brent.Paper2.PublicationIntegralGraded
open IsLocalRing Brent.Formal
open Brent.Formal.PublicationAssociatedGraded
open Brent.Formal.MixedAdicCompleteness
open Brent.Paper2.IntegralLocalCompletion (OriginalMarkedLocalRing)
noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev S := MvPowerSeries (Fin 151) (PadicInt 3)
abbrev J := mixedIdeal (σ:=Fin 151) (3 : PadicInt 3)

theorem uniformizer_ne : (3 : PadicInt 3) ≠ 0 := by norm_num

theorem residue_kernel :
    RingHom.ker (PadicInt.toZMod (p:=3)) = Ideal.span {(3 : PadicInt 3)} := by
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]

theorem residue_surjective : Function.Surjective (PadicInt.toZMod (p:=3)) := by
  intro a
  refine ⟨(a.val : PadicInt 3),?_⟩
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem mixed_eq_max : maximalIdeal S=J :=
  MixedAdicCompleteness.maximalIdeal_eq _ PadicInt.maximalIdeal_eq_span_p

def completeModel : Leading J (Option (Fin 151)) (ZMod 3) :=
  PublicationMixedGraded.mixedModel (σ:=Fin 151) 3 uniformizer_ne
    (PadicInt.toZMod (p:=3)) residue_kernel residue_surjective

def completionModel : AdicCompletion (maximalIdeal OriginalMarkedLocalRing)
    OriginalMarkedLocalRing ≃+* S :=
  Classical.choice IntegralLocalCompletion.originalMarkedLocalCompletion

def originalModel :
    Leading (maximalIdeal OriginalMarkedLocalRing) (Option (Fin 151)) (ZMod 3) :=
  Leading.pullback (PublicationAssociatedGraded.pull completionModel)
    (fun n r => by
      rw [← mixed_eq_max]
      exact PublicationAssociatedGraded.pull_mem_iff completionModel n r)
    (fun n s => by
      rw [← mixed_eq_max]
      exact PublicationAssociatedGraded.pull_dense completionModel n s)
    completeModel

/-- The extra variable is visibly the Option.none direction. -/
def originalAssociatedGradedOption :
    Associated (maximalIdeal OriginalMarkedLocalRing) ≃+*
      MvPolynomial (Option (Fin 151)) (ZMod 3) :=
  originalModel.ringEquiv

def variableEquiv : Option (Fin 151) ≃ Fin 152 :=
  Fintype.equivOfCardEq (by simp)

def originalAssociatedGraded :
    Associated (maximalIdeal OriginalMarkedLocalRing) ≃+*
      MvPolynomial (Fin 152) (ZMod 3) :=
  originalAssociatedGradedOption.trans
    (MvPolynomial.renameEquiv (ZMod 3) variableEquiv).toRingEquiv

theorem original_graded (n : Nat)
    (x : ↥((maximalIdeal OriginalMarkedLocalRing)^n)) :
    (originalAssociatedGraded
      (Ideal.Quotient.mk _ (mon (maximalIdeal OriginalMarkedLocalRing) n x))).IsHomogeneous n := by
  change (MvPolynomial.rename variableEquiv
    (originalAssociatedGradedOption
      (Ideal.Quotient.mk _ (mon (maximalIdeal OriginalMarkedLocalRing) n x)))).IsHomogeneous n
  rw [originalAssociatedGradedOption,Leading.ringEquiv_mon]
  exact MvPolynomial.rename_isHomogeneous (originalModel.homogeneous n x)

end
end Brent.Paper2.PublicationIntegralGraded

#print axioms Brent.Paper2.PublicationIntegralGraded.originalAssociatedGraded
#print axioms Brent.Paper2.PublicationIntegralGraded.original_graded
