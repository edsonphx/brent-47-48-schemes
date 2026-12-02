import Brent.Paper2.Geometry.AbsoluteImageDimension
import Brent.Paper2.Geometry.LocalSpectralRecovery

/-! Both ordered characteristic-root towers are taken over the actual
transverse absolute image. The fixed rational inverse frames are
used on every raw tensor entry. The adjugate normalization is
polynomial; its determinant factor is a unit at the original mark. -/
namespace Brent.Paper2.Geometry.AbsoluteMarkedSpectra
open AbsoluteAggregates MarkedSpectral AffinePrimeImage
open scoped BigOperators
noncomputable section

abbrev M (R : Type*) := Matrix (Fin 8) (Fin 8) R
abbrev A := AbsoluteAggregates.P ⧸ AbsoluteTransverseImage.Cideal
variable (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)

def rho : A →ₐ[Rat] Rat :=
  imageMark point AbsoluteTransverseImage.Cideal
    (AbsoluteImageDimension.transverse_at_original_mark hr)

def entry (g : Fin 2) (k i j : Fin 8) : A :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (g,k,i,j)))

def slice (g : Fin 2) (k : Fin 8) : M A :=
  (frameInv1.map (algebraMap Rat A)) *
    (∑ l : Fin 8, (algebraMap Rat A (frameInv0 k l)) •
      (fun i j => entry g l i j : M A)) *
    (frameInv2.transpose.map (algebraMap Rat A))

def markSlice (g : Fin 2) (k : Fin 8) : M Rat :=
  if g=0 then slice0 k else slice1 k

theorem entry_mark (g : Fin 2) (k i j : Fin 8) :
    rho hr (entry g k i j)=aggregate ActualCore.markFactor g (k,i,j) := by
  simp [rho,entry,imageMark,point,marked]

/-- A finite rational certificate against the actual ordered raw
catalogue, rather than an assumed equality of canonical frames. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canonical_mark_entries : ∀ (g : Fin 2) (k i j : Fin 8),
    (frameInv1 *
      (∑ l : Fin 8, frameInv0 k l •
        (fun a b => aggregate ActualCore.markFactor g (l,a,b) : M Rat)) *
        frameInv2.transpose) i j = markSlice g k i j := by
  decide +kernel

theorem slice_mark (g : Fin 2) (k : Fin 8) :
    (slice g k).map (rho hr).toRingHom=markSlice g k := by
  ext i j
  have h := canonical_mark_entries g k i j
  simpa only [slice,Matrix.map_mul,Matrix.map_apply,Matrix.mul_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    AlgHom.commutes,Algebra.algebraMap_self,entry_mark hr] using h

def ref (g : Fin 2) : M A :=
  if g=0 then slice g 0+2 • slice g 1 else slice g 4+2 • slice g 5

def num (g : Fin 2) : M A :=
  if g=0 then slice g 2+3 • slice g 3 else slice g 6+3 • slice g 7

def refMark (g : Fin 2) : M Rat := if g=0 then ref0 else ref1
def genMark (g : Fin 2) : M Rat := if g=0 then generator0 else generator1
def eigenUnit (g : Fin 2) : (M Rat)ˣ := if g=0 then eigenUnit0 else eigenUnit1
def mu (g : Fin 2) : Fin 8 → Rat := if g=0 then roots0 else roots1

theorem ref_mark (g : Fin 2) : (ref g).map (rho hr).toRingHom=refMark g := by
  fin_cases g
  · ext i j
    simpa [ref,refMark,Matrix.map_add,Matrix.map_smul,slice_mark hr,markSlice]
      using (ref0_binding i j).symm
  · ext i j
    simpa [ref,refMark,Matrix.map_add,Matrix.map_smul,slice_mark hr,markSlice]
      using (ref1_binding i j).symm

theorem num_mark (g : Fin 2) :
    (num g).map (rho hr).toRingHom=genMark g*refMark g := by
  fin_cases g
  · ext i j
    simpa [num,genMark,refMark,Matrix.map_add,Matrix.map_smul,slice_mark hr,markSlice]
      using (generator0_binding i j).symm
  · ext i j
    simpa [num,genMark,refMark,Matrix.map_add,Matrix.map_smul,slice_mark hr,markSlice]
      using (generator1_binding i j).symm

theorem refMark_det (g : Fin 2) : (refMark g).det≠0 := by
  fin_cases g
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp refUnit0.isUnit).ne_zero
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp refUnit1.isUnit).ne_zero

def generator (g : Fin 2) : M A :=
  algebraMap Rat A ((refMark g).det⁻¹) • (num g * (ref g).adjugate)

theorem generator_mark (g : Fin 2) :
    (generator g).map (rho hr).toRingHom=genMark g := by
  have ha : (ref g).adjugate.map (rho hr).toRingHom =
      ((ref g).map (rho hr).toRingHom).adjugate :=
    (rho hr).toRingHom.map_adjugate _
  rw [generator,Matrix.map_smul,Matrix.map_mul,ha,
    num_mark hr,ref_mark hr]
  simp only [AlgHom.commutes,Algebra.algebraMap_self]
  rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
    smul_smul,inv_mul_cancel₀ (refMark_det g),one_smul]

theorem roots_distinct (g : Fin 2) : Function.Injective (mu g) := by
  fin_cases g
  · intro i j h
    by_contra hn
    exact roots0_distinct i j hn h
  · intro i j h
    by_contra hn
    exact roots1_distinct i j hn h

theorem diagonal_mark (g : Fin 2) :
    (↑(eigenUnit g)⁻¹ : M Rat)*(generator g).map (rho hr).toRingHom*
      (eigenUnit g : M Rat)=Matrix.diagonal (mu g) := by
  rw [generator_mark hr]
  fin_cases g
  · exact diagonalize0
  · exact diagonalize1

/-- The actual original-mark reference determinant is inverted only
in the marked localization. -/
theorem reference_unit (g : Fin 2) :
    IsUnit ((ref g).map (algebraMap A (Localization.AtPrime (mark (rho hr))))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← RingHom.map_det]
  apply LocalSpectralRecovery.unit_of_residue (rho hr)
  rw [LocalSpectralRecovery.residue_base,← RingHom.map_det,ref_mark hr]
  exact isUnit_iff_ne_zero.mpr (refMark_det g)

/-- Actual ordered simple-spectrum cover for either absolute
aggregate, with its prescribed original rational root ordering.
The local dimension is that of the transverse absolute image. -/
theorem exists_ordered_cover (g : Fin 2) :
    ∃ t : OrderedEtaleCover.Tower (rho hr) (generator g).charpoly 8 (mu g),
      ∃ B : (M (LocalSpectralRecovery.Local t))ˣ,
        (B : M (LocalSpectralRecovery.Local t)).map
          (LocalSpectralRecovery.residue t.residue)=(eigenUnit g : M Rat) ∧
        (↑B⁻¹ : M (LocalSpectralRecovery.Local t))*
          (generator g).map (LocalSpectralRecovery.base t)*
          (B : M (LocalSpectralRecovery.Local t))=
            Matrix.diagonal (LocalSpectralRecovery.roots t) ∧
        (9 : WithBot ℕ∞)≤ringKrullDim (LocalSpectralRecovery.Local t) := by
  obtain ⟨t,B,hB,hD⟩ := LocalSpectralRecovery.exists_matrix_cover (rho hr) 8
    (generator g) (eigenUnit g) (mu g) (roots_distinct g) (diagonal_mark hr g)
  refine ⟨t,B,hB,hD,?_⟩
  rw [LocalSpectralRecovery.Local,t.dim_eq]
  exact AbsoluteImageDimension.transverse_dimension hr

end
end Brent.Paper2.Geometry.AbsoluteMarkedSpectra
