import Brent.Paper2.Geometry.AbsoluteCoreTotal
import Brent.Paper2.Geometry.AbsoluteRecoveredFactors

/-! The common ordered cover maps to the original 357-coordinate
marked core ring. The only external proof input is the actual
receiving identity used by the residual-closure branch. -/
namespace Brent.Paper2.Geometry.ActualCoreDimension
open scoped BigOperators
open AbsoluteCommonCover AbsoluteMarkedSpectra AbsoluteRecoveredFactors
open AbsoluteAggregates AbsoluteCoreTotal
noncomputable section

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

theorem normalized_commutation (g : Fin 2) (k : Fin 8) :
    Commute ((generator g).map c.f.toRingHom)
      ((slice g k).map c.f.toRingHom*(↑(reference c g)⁻¹ : M c.R)) := by
  let D := (reference c g : M c.R)
  have hD : IsUnit D.det :=
    Matrix.isUnit_iff_isUnit_det.mp (reference c g).isUnit
  have ha : D.adjugate=D.det • (↑(reference c g)⁻¹ : M c.R) := by
    calc
      _ = D.adjugate*(D*(↑(reference c g)⁻¹ : M c.R)) := by
        rw [show D*(↑(reference c g)⁻¹ : M c.R)=1 from Units.mul_inv _,mul_one]
      _ = (D.adjugate*D)*(↑(reference c g)⁻¹ : M c.R) := by noncomm_ring
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have hc := (AbsolutePencilBinding.adjugate_commute hr g k).map
    (RingHom.mapMatrix c.f.toRingHom)
  change Commute ((generator g).map c.f.toRingHom)
    ((slice g k*(ref g).adjugate).map c.f.toRingHom) at hc
  rw [Matrix.map_mul,Matrix.adjugate_map,← reference_val c g,ha,
    Matrix.mul_smul] at hc
  obtain ⟨u,hu⟩ := hD
  have he := hc.smul_right (↑u⁻¹ : c.R)
  simpa [smul_smul,← hu,Units.inv_mul] using he

theorem canonical_slice (g : Fin 2) (k i j : Fin 8) :
    ((slice g k).map c.f.toRingHom) i j=
      ∑ s : Fin 8,canonical c g .u s k*canonical c g .v s i*
        canonical c g .w s j := by
  have h := Spectral.recover_slice (c.basis g) (reference c g)
    ((generator g).map c.f.toRingHom) ((slice g k).map c.f.toRingHom)
    (c.roots g) (root_difference c g) (c.diag g)
    (normalized_commutation c g k) i j
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  have hw : algebraMap Rat c.R (weight g s)*
      algebraMap Rat c.R (weight g s)⁻¹=1 := by
    rw [← map_mul,mul_inv_cancel₀ (weight_ne g s),map_one]
  simp only [canonical,diagonalSlice]
  calc
    _ = _ * (algebraMap Rat c.R (weight g s)*
      algebraMap Rat c.R (weight g s)⁻¹) := by rw [hw,mul_one]
    _ = _ := by ring

section ModeTransform
variable {R : Type} [CommRing R]
local notation "Mat" => Matrix (Fin 8) (Fin 8) R

/-- Composition of two first-mode linear combinations. -/
theorem mix_comp (A B : Mat) (T : Fin 8 → Mat) (k : Fin 8) :
    (∑ l : Fin 8,A k l • (∑ j : Fin 8,B l j • T j))=
      ∑ j : Fin 8,(A*B) k j • T j := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

theorem mix_frames (A L R' : Mat) (T : Fin 8 → Mat) (k : Fin 8) :
    (∑ l : Fin 8,A k l • (L*T l*R'))=
      L*(∑ l : Fin 8,A k l • T l)*R' := by
  simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem mix_one (T : Fin 8 → Mat) (k : Fin 8) :
    (∑ l : Fin 8,(1 : Mat) k l • T l)=T k := by
  simp [Matrix.one_apply,ite_smul]

/-- A three-mode frame transports the individual summands, not
only the aggregate tensor. -/
theorem transform_terms (A L R' : Mat)
    (u v w : Fin 8 → Fin 8 → R) (k i j : Fin 8) :
    (L*(∑ l : Fin 8,A k l •
      (fun a b => ∑ s : Fin 8,u s l*v s a*w s b : Mat))*R'.transpose) i j =
    ∑ s : Fin 8, A.mulVec (u s) k * L.mulVec (v s) i * R'.mulVec (w s) j := by
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.transpose_apply,Matrix.mulVec,dotProduct,smul_eq_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  -- The index order on the left is (b,a,l,s); on the right it
  -- is (s,l,a,b). Use three adjacent exchanges, then scalar ring.
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin 8))
    (t:=Finset.univ (α:=Fin 8))]
  simp only [Fin.sum_univ_succ]
  ring

end ModeTransform

def rawSlice (g : Fin 2) (k : Fin 8) : M c.R :=
  fun i j => c.f (entry g k i j)

def F (m : Mode) : M c.R := (MarkedSpectral.frame m).map (algebraMap Rat c.R)
def Fi (m : Mode) : M c.R :=
  (match m with
    | .u => MarkedSpectral.frameInv0
    | .v => MarkedSpectral.frameInv1
    | .w => MarkedSpectral.frameInv2).map (algebraMap Rat c.R)

theorem frames_cancel (m : Mode) : F c m*Fi c m=1 := by
  rw [F,Fi,← Matrix.map_mul]
  have h : MarkedSpectral.frame m*
      (match m with
      | .u => MarkedSpectral.frameInv0
      | .v => MarkedSpectral.frameInv1
      | .w => MarkedSpectral.frameInv2)=1 := by
    cases m
    · exact MarkedSpectral.frameUnit0.val_inv
    · exact MarkedSpectral.frameUnit1.val_inv
    · exact MarkedSpectral.frameUnit2.val_inv
  rw [h,Matrix.map_one]

theorem slice_binding (g : Fin 2) (k : Fin 8) :
    (slice g k).map c.f.toRingHom=Fi c .v*
      (∑ l : Fin 8,Fi c .u k l • rawSlice c g l)*(Fi c .w).transpose := by
  ext i j
  simp [slice,F,Fi,rawSlice,Matrix.map_mul,Matrix.map_sum,Matrix.map_smul,
    Matrix.map_map,Matrix.map_transpose,Matrix.map_apply,AlgHom.commutes]

theorem reassemble (g : Fin 2) (k : Fin 8) :
    rawSlice c g k=F c .v*(∑ l : Fin 8,F c .u k l •
      (slice g l).map c.f.toRingHom)*(F c .w).transpose := by
  symm
  simp_rw [slice_binding]
  rw [mix_frames,mix_comp,frames_cancel,mix_one]
  calc
    _ = (F c .v*Fi c .v)*rawSlice c g k*
        ((Fi c .w).transpose*(F c .w).transpose) := by noncomm_ring
    _ = _ := by rw [frames_cancel,← Matrix.transpose_mul,frames_cancel,
      Matrix.transpose_one,one_mul,mul_one]

theorem raw_sum (g : Fin 2) (k i j : Fin 8) :
    c.f (entry g k i j)=
      ∑ s : Fin 8,raw c g .u s k*raw c g .v s i*raw c g .w s j := by
  change rawSlice c g k i j=_
  rw [reassemble]
  have h (l : Fin 8) : (slice g l).map c.f.toRingHom=
      fun a b => ∑ s : Fin 8,canonical c g .u s l*
        canonical c g .v s a*canonical c g .w s b :=
    Matrix.ext (canonical_slice c g l)
  simp_rw [h]
  exact transform_terms (F c .u) (F c .v) (F c .w)
    (canonical c g .u) (canonical c g .v) (canonical c g .w) k i j

theorem aggregate_recovered (g : Fin 2) (e : Core.CoreEquation) :
    aggregate (recovered c) g e=c.f (entry g e.1 e.2.1 e.2.2) := by
  rw [raw_sum]
  unfold aggregate
  apply Finset.sum_congr rfl
  intro s _
  rw [show slot g s .u e.1=(orderedLabel g s,.u,e.1) from rfl,
    show slot g s .v e.2.1=(orderedLabel g s,.v,e.2.1) from rfl,
    show slot g s .w e.2.2=(orderedLabel g s,.w,e.2.2) from rfl,
    recovered_term]
  simp only [← show ∀ m k, (orderedLabel g s,m,k)=slot g s m k from fun _ _ => rfl,
    rawAt_label]

def baseValues (i : Core.Base) : c.R := c.f (baseEntry i)

theorem base_mark (i : Core.Base) :
    c.markR (baseValues c i)=ActualCore.data.baseMark i := by
  change (c.markR.comp c.f) (baseEntry i)=_
  rw [c.marked]
  simp [rho,baseEntry,AffinePrimeImage.imageMark,point,marked,
    ActualCore.data,ActualCore.markBase]

theorem total_cleared (e : Core.CoreEquation) :
    MvPolynomial.eval₂Hom (algebraMap Rat c.R) (baseValues c)
      (ActualCore.data.denominator e)*
      (aggregate (recovered c) 0 e+aggregate (recovered c) 1 e)=
    MvPolynomial.eval₂Hom (algebraMap Rat c.R) (baseValues c)
      (ActualCore.data.numerator e) := by
  have h := congrArg c.f (total_in_quotient hr e)
  have hb : c.f.toRingHom.comp
      (MvPolynomial.eval₂Hom (algebraMap Rat A) baseEntry)=
      MvPolynomial.eval₂Hom (algebraMap Rat c.R) (baseValues c) := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp
    · intro i; simp [baseValues]
  rw [map_mul,map_add,← RingHom.comp_apply,← RingHom.comp_apply,hb] at h
  simpa only [ActualCore.data,aggregate_recovered] using h

theorem evaluation_eq :
    (evaluation (baseValues c) (fun p => aggregate (recovered c) p.1 p.2)).toRingHom=
      c.f.toRingHom.comp (Ideal.Quotient.mk AbsoluteTransverseImage.Cideal) := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [evaluation]
  · rintro (i|⟨g,e⟩)
    · simp [evaluation,outputs,baseValues,baseEntry]
    · simp [evaluation,outputs,aggregate_recovered,entry]

theorem dimension_ge : (9 : WithBot ℕ∞)≤ringKrullDim ActualCore.MarkedRing := by
  apply c.dim.trans
  apply CoreAggregatePullback.core_dimension_ge (baseValues c) (recovered c)
    (recovered_anchor c) (total_cleared c) c.markR.toRingHom
    (fun q => by simp) (base_mark c) (recovered_mark c)
    (fun z h => c.reflect z (isUnit_iff_ne_zero.mpr h))
  rw [evaluation_eq]
  exact strict_polynomial_comap c

theorem actual_core_dimension_ge (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    (9 : WithBot ℕ∞)≤ringKrullDim ActualCore.MarkedRing :=
  dimension_ge (actual hr)

end
end Brent.Paper2.Geometry.ActualCoreDimension
