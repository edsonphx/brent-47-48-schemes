import Brent.Paper2.Geometry.AbsoluteCommonCover
import Brent.Paper2.Geometry.AnchoredRecovery
import Brent.Paper2.Geometry.CoreAggregatePullback
import Brent.Paper2.Spectral.Marked.Recover0
import Brent.Paper2.Spectral.Marked.Recover1

/-! Ordered recovery on the common cover. Fixed rational weights
remove the marked scaling ambiguity before the two actual anchor
normalizations. -/
namespace Brent.Paper2.Geometry.AbsoluteRecoveredFactors
open AbsoluteCommonCover AbsoluteMarkedSpectra AbsoluteAggregates MarkedSpectral
open AnchoredRecovery Core
open scoped BigOperators
noncomputable section

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

def refUnitMark (g : Fin 2) : (M Rat)ˣ :=
  if g=0 then refUnit0 else refUnit1

theorem refUnitMark_val (g : Fin 2) :
    (refUnitMark g : M Rat)=refMark g := by
  fin_cases g <;> rfl

def reference : Fin 2 → (M c.R)ˣ := fun g =>
  ((Matrix.isUnit_iff_isUnit_det _).mpr (c.reflect _
    (by
      rw [← RingHom.map_det,Matrix.map_map]
      have hm : (c.markR.toRingHom.comp c.f.toRingHom)=(rho hr).toRingHom :=
        congrArg AlgHom.toRingHom c.marked
      rw [hm,ref_mark hr]
      exact isUnit_iff_ne_zero.mpr (refMark_det g)))).unit

theorem reference_val (g : Fin 2) :
    (reference c g : M c.R)=(ref g).map c.f.toRingHom := by
  unfold reference
  exact IsUnit.unit_spec _

theorem reference_mark (g : Fin 2) :
    (reference c g : M c.R).map c.markR.toRingHom=refUnitMark g := by
  rw [reference_val,Matrix.map_map]
  have hm : (c.markR.toRingHom.comp c.f.toRingHom)=(rho hr).toRingHom :=
    congrArg AlgHom.toRingHom c.marked
  rw [hm,ref_mark hr,refUnitMark_val]

theorem inverse_mark (U : (M c.R)ˣ) (V : (M Rat)ˣ)
    (h : (U : M c.R).map c.markR.toRingHom=V) :
    (↑U⁻¹ : M c.R).map c.markR.toRingHom=↑V⁻¹ := by
  let f := RingHom.mapMatrix c.markR.toRingHom
  have he : Units.map f.toMonoidHom U=V := Units.ext h
  exact congrArg (fun z : (M Rat)ˣ => (↑z⁻¹ : M Rat)) he

def weight (g : Fin 2) (s : Fin 8) : Rat :=
  if g=0 then weight0 s else weight1 s

theorem weight_ne (g : Fin 2) (s : Fin 8) : weight g s≠0 := by
  fin_cases g
  · exact weight0_nonzero s
  · exact weight1_nonzero s

def diagonalSlice (g : Fin 2) (k : Fin 8) : M c.R :=
  (↑(c.basis g)⁻¹ : M c.R) * (slice g k).map c.f.toRingHom *
    (↑(reference c g)⁻¹ : M c.R) * (c.basis g : M c.R)

def canonical (g : Fin 2) (m : Mode) (s k : Fin 8) : c.R :=
  match m with
  | .u => diagonalSlice c g k s s * algebraMap Rat c.R (weight g s)
  | .v => (c.basis g : M c.R) k s
  | .w => ((↑(c.basis g)⁻¹ : M c.R)*(reference c g : M c.R)) s k *
      algebraMap Rat c.R (weight g s)⁻¹

theorem diagonalSlice_mark (g : Fin 2) (k : Fin 8) :
    (diagonalSlice c g k).map c.markR.toRingHom=
      (↑(eigenUnit g)⁻¹ : M Rat)*markSlice g k*
        (↑(refUnitMark g)⁻¹ : M Rat)*(eigenUnit g : M Rat) := by
  have hm : (c.markR.toRingHom.comp c.f.toRingHom)=(rho hr).toRingHom :=
    congrArg AlgHom.toRingHom c.marked
  simp only [diagonalSlice,Matrix.map_mul,Matrix.map_map,hm,slice_mark hr,
    inverse_mark c _ _ (c.basis_mark g),inverse_mark c _ _ (reference_mark c g),
    c.basis_mark]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem marked_weighted_entries : ∀ (g : Fin 2) (s k : Fin 8),
    (((↑(eigenUnit g)⁻¹ : M Rat)*markSlice g k*
      (↑(refUnitMark g)⁻¹ : M Rat)*(eigenUnit g : M Rat)) s s *
      weight g s = factor g .u s k) ∧
    ((↑(eigenUnit g)⁻¹ : M Rat)*(refUnitMark g : M Rat)) s k *
      (weight g s)⁻¹ = factor g .w s k := by decide +kernel

theorem canonical_mark (g : Fin 2) (m : Mode) (s k : Fin 8) :
    c.markR (canonical c g m s k)=factor g m s k := by
  cases m with
  | u =>
    simp only [canonical,map_mul,AlgHom.commutes,Algebra.algebraMap_self]
    rw [← Matrix.map_apply,diagonalSlice_mark]
    exact (marked_weighted_entries g s k).1
  | v =>
    rw [canonical,← Matrix.map_apply,c.basis_mark]
    fin_cases g <;> rfl
  | w =>
    simp only [canonical,map_mul,AlgHom.commutes,Algebra.algebraMap_self]
    rw [← Matrix.map_apply,Matrix.map_mul,
      inverse_mark c _ _ (c.basis_mark g),reference_mark]
    exact (marked_weighted_entries g s k).2

def raw (g : Fin 2) (m : Mode) (s k : Fin 8) : c.R :=
  ((frame m).map (algebraMap Rat c.R)).mulVec (canonical c g m s) k

theorem raw_mark (g : Fin 2) (m : Mode) (s k : Fin 8) :
    c.markR (raw c g m s k)=ActualCore.markFactor (orderedLabel g s,m,k) := by
  simp only [raw,Matrix.mulVec, dotProduct,map_sum,map_mul,Matrix.map_apply,
    AlgHom.commutes,Algebra.algebraMap_self,canonical_mark]
  exact raw_factor_binding g m s k

def rawAt (x : FactorSlot) : c.R :=
  let p := labelEquiv.symm x.1
  raw c p.1 x.2.1 p.2 x.2.2

theorem rawAt_label (g : Fin 2) (s : Fin 8) (m : Mode) (k : Fin 8) :
    rawAt c (slot g s m k)=raw c g m s k := by
  unfold rawAt slot
  have h : labelEquiv.symm (orderedLabel g s)=(g,s) :=
    labelEquiv.symm_apply_apply (g,s)
  rw [h]

theorem rawAt_mark (x : FactorSlot) :
    c.markR (rawAt c x)=ActualCore.markFactor x := by
  obtain ⟨s,m,k⟩ := x
  obtain ⟨g,j,h⟩ := label_partition s
  subst s
  rw [show (orderedLabel g j,m,k)=slot g j m k from rfl,rawAt_label,raw_mark]
  rfl

def actualAnchor (s : Fin 16) (j : Fin 2) : c.Rˣ :=
  (c.reflect _ (by
    rw [rawAt_mark]
    exact isUnit_iff_ne_zero.mpr (actual_anchor_nonzero s j))).unit

def desiredAnchor (s : Fin 16) (j : Fin 2) : c.Rˣ :=
  Units.map (algebraMap Rat c.R).toMonoidHom
    (Units.mk0 _ (actual_anchor_nonzero s j))

theorem actualAnchor_val (s : Fin 16) (j : Fin 2) :
    (actualAnchor c s j : c.R)=rawAt c (ActualCore.anchor (s,j)) :=
  IsUnit.unit_spec _

theorem desiredAnchor_val (s : Fin 16) (j : Fin 2) :
    (desiredAnchor c s j : c.R)=algebraMap Rat c.R
      (ActualCore.markFactor (ActualCore.anchor (s,j))) := rfl

def recovered (x : FactorSlot) : c.R :=
  let s := x.1
  let a := actualAnchor c s 0
  let b := actualAnchor c s 1
  let α := desiredAnchor c s 0
  let β := desiredAnchor c s 1
  match x.2.1 with
  | .u => normalizeU a α (fun k => rawAt c (s,.u,k)) x.2.2
  | .v => normalizeV b β (fun k => rawAt c (s,.v,k)) x.2.2
  | .w => normalizeW a α b β (fun k => rawAt c (s,.w,k)) x.2.2

theorem recovered_anchor (a : AnchorSlot) :
    recovered c (ActualCore.data.anchors a)=
      algebraMap Rat c.R (ActualCore.data.anchorValue a) := by
  obtain ⟨s,j⟩ := a
  fin_cases j
  · exact first_anchor _ _ _ _ (actualAnchor_val c s 0).symm
  · exact second_anchor _ _ _ _ (actualAnchor_val c s 1).symm

theorem firstScale_mark (s : Fin 16) (j : Fin 2) :
    Units.map c.markR.toRingHom.toMonoidHom
      (firstScale (actualAnchor c s j) (desiredAnchor c s j))=1 := by
  have h : Units.map c.markR.toRingHom.toMonoidHom (actualAnchor c s j)=
      Units.map c.markR.toRingHom.toMonoidHom (desiredAnchor c s j) := by
    apply Units.ext
    simp only [Units.val_map_eq_val,MonoidHom.coe_coe,actualAnchor_val,
      desiredAnchor_val,rawAt_mark,AlgHom.commutes,Algebra.algebraMap_self]
  simp [firstScale,h]

theorem recovered_mark (x : FactorSlot) :
    c.markR (recovered c x)=ActualCore.markFactor x := by
  obtain ⟨s,m,k⟩ := x
  have h0 := congrArg (fun u : Ratˣ => (u : Rat)) (firstScale_mark c s 0)
  have h1 := congrArg (fun u : Ratˣ => (u : Rat)) (firstScale_mark c s 1)
  have h2 := congrArg (fun u : Ratˣ => (↑u⁻¹ : Rat))
    (show Units.map c.markR.toRingHom.toMonoidHom
      (firstScale (actualAnchor c s 0) (desiredAnchor c s 0) *
       secondScale (actualAnchor c s 1) (desiredAnchor c s 1))=1 by
      rw [map_mul,firstScale_mark,show secondScale (actualAnchor c s 1)
        (desiredAnchor c s 1)=firstScale (actualAnchor c s 1) (desiredAnchor c s 1) from rfl,
        firstScale_mark,one_mul])
  cases m <;>
    simp only [recovered,normalizeU,normalizeV,normalizeW,map_mul,rawAt_mark]
  · change _ = _
    rw [show c.markR (firstScale (actualAnchor c s 0) (desiredAnchor c s 0) : c.R)=1 from h0,one_mul]
  · rw [show c.markR (secondScale (actualAnchor c s 1) (desiredAnchor c s 1) : c.R)=1 from h1,one_mul]
  · rw [show c.markR (↑(firstScale (actualAnchor c s 0) (desiredAnchor c s 0) *
        secondScale (actualAnchor c s 1) (desiredAnchor c s 1))⁻¹ : c.R)=1 from h2,one_mul]

theorem recovered_term (s : Fin 16) (i j k : Fin 8) :
    recovered c (s,.u,i)*recovered c (s,.v,j)*recovered c (s,.w,k)=
      rawAt c (s,.u,i)*rawAt c (s,.v,j)*rawAt c (s,.w,k) :=
  term_preserved _ _ _ _ _ _ _ _ _ _

/-- The strictness is inherited through the common ordered cover;
it does not depend on a dimension count or on the eigenvalue ordering. -/
theorem strict_polynomial_comap :
    StrictMono (PrimeSpectrum.comap
      (c.f.toRingHom.comp (Ideal.Quotient.mk AbsoluteTransverseImage.Cideal))) := by
  intro p q hpq
  rw [PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
  apply lt_of_le_of_ne (Ideal.comap_mono (c.strict hpq).le)
  intro h
  have he := congrArg PrimeSpectrum.asIdeal h
  simp only [PrimeSpectrum.comap_asIdeal] at he
  have hinj : Function.Injective (Ideal.comap
      (Ideal.Quotient.mk AbsoluteTransverseImage.Cideal)) :=
    Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  exact (c.strict hpq).ne (PrimeSpectrum.ext (hinj he))

end
end Brent.Paper2.Geometry.AbsoluteRecoveredFactors
