import Brent.Paper2.Geometry.AbsoluteOrderedRecovery
import Brent.Paper2.Geometry.AbsoluteRecoveredFactors
import Brent.Paper2.Geometry.MarkedFactorCoefficients

/-! Restore the archived ordering and normalization, using only the
32 actual marked anchor units. The normalization is termwise, so
it preserves every aggregate entry over the common local cover. -/
namespace Brent.Paper2.Geometry.AbsoluteAnchoredFactors
open scoped BigOperators
open Core AbsoluteAggregates AbsoluteMarkedSpectra AbsoluteJointCover
open AbsoluteOrderedRecovery AnchoredRecovery
noncomputable section

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

theorem coeffs_mark (g : Fin 2) :
    (coeffs c g).map c.residue = markedCoeffs g := by
  ext k s
  change c.residue (D c g k s s) = _
  rw [← Matrix.map_apply, D, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, frameInv_mark, S_mark, Vinv_mark, c.frame_mark]
  rfl

theorem constant_matrix_mark (T : M Rat) :
    (T.map (scalar c)).map c.residue = T := by
  ext i j
  exact scalar_mark c (T i j)

theorem rawFirst_mark (g : Fin 2) :
    (rawFirst c g).map c.residue =
      MarkedSpectral.frame0 * markedCoeffs g := by
  rw [rawFirst,Matrix.map_mul,F0,constant_matrix_mark,coeffs_mark]

theorem rawSecond_mark (g : Fin 2) :
    (rawSecond c g).map c.residue =
      MarkedSpectral.frame1 * (eigenUnit g : M Rat) := by
  rw [rawSecond,Matrix.map_mul,F1,constant_matrix_mark,c.frame_mark]

theorem rawThird_mark (g : Fin 2) :
    (rawThird c g).map c.residue =
      ((↑(eigenUnit g)⁻¹ : M Rat)*(markedV g : M Rat))*
        MarkedSpectral.frame2.transpose := by
  rw [rawThird,rightBasis,Matrix.map_mul,Matrix.map_mul,
    frameInv_mark,V_mark]
  congr 1
  ext i j
  exact scalar_mark c _

def pre (g : Fin 2) (s : Fin 8) : Mode → Fin 8 → c.R
  | .u, i => scalar c (weight g s) * rawFirst c g i s
  | .v, i => rawSecond c g i s
  | .w, i => scalar c ((weight g s)⁻¹) * rawThird c g s i

theorem pre_mark (g : Fin 2) (s : Fin 8) (m : Mode) (i : Fin 8) :
    c.residue (pre c g s m i) = ActualCore.markFactor (slot g s m i) := by
  rw [← markCandidate_eq]
  cases m
  · simp only [pre,markCandidate,map_mul,scalar_mark]
    rw [← Matrix.map_apply,rawFirst_mark]
  · change c.residue (rawSecond c g i s) = _
    rw [← Matrix.map_apply,rawSecond_mark]
    rfl
  · simp only [pre,markCandidate,map_mul,scalar_mark]
    rw [← Matrix.map_apply,rawThird_mark]

theorem pre_term (g : Fin 2) (s i j k : Fin 8) :
    pre c g s .u i * pre c g s .v j * pre c g s .w k =
      rawFirst c g i s * rawSecond c g j s * rawThird c g s k := by
  have h : scalar c (weight g s) * scalar c ((weight g s)⁻¹) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (weight_ne g s),map_one]
  calc
    _ = (scalar c (weight g s)*scalar c ((weight g s)⁻¹)) *
        (rawFirst c g i s * rawSecond c g j s * rawThird c g s k) := by
          simp only [pre]
          ring
    _ = _ := by rw [h,one_mul]

def preliminary (x : FactorSlot) : c.R :=
  let p := labelEquiv.symm x.1
  pre c p.1 p.2 x.2.1 x.2.2

theorem preliminary_slot (g : Fin 2) (s : Fin 8) (m : Mode) (i : Fin 8) :
    preliminary c (slot g s m i) = pre c g s m i := by
  change pre c (labelEquiv.symm (labelEquiv (g,s))).1
    (labelEquiv.symm (labelEquiv (g,s))).2 m i = _
  rw [Equiv.symm_apply_apply]

theorem preliminary_mark (x : FactorSlot) :
    c.residue (preliminary c x) = ActualCore.markFactor x := by
  obtain ⟨s,m,i⟩ := x
  obtain ⟨g,k,h⟩ := MarkedSpectral.label_partition s
  subst s
  change c.residue (preliminary c (slot g k m i)) = _
  rw [preliminary_slot,pre_mark]

def sourceAnchor (s : Fin 16) (j : Fin 2) : c.Rˣ :=
  (c.reflect _ (isUnit_iff_ne_zero.mpr (by
    rw [preliminary_mark]
    exact actual_anchor_nonzero s j))).unit

theorem sourceAnchor_val (s : Fin 16) (j : Fin 2) :
    (sourceAnchor c s j : c.R) = preliminary c (ActualCore.anchor (s,j)) :=
  IsUnit.unit_spec _

def targetAnchor (s : Fin 16) (j : Fin 2) : c.Rˣ :=
  Units.map (scalar c).toMonoidHom
    (Units.mk0 (ActualCore.markFactor (ActualCore.anchor (s,j)))
      (actual_anchor_nonzero s j))

def scale (s : Fin 16) (j : Fin 2) : c.Rˣ :=
  targetAnchor c s j * (sourceAnchor c s j)⁻¹

theorem scale_anchor (s : Fin 16) (j : Fin 2) :
    (scale c s j : c.R) * preliminary c (ActualCore.anchor (s,j)) =
      scalar c (ActualCore.markFactor (ActualCore.anchor (s,j))) := by
  rw [← sourceAnchor_val]
  simp [scale,targetAnchor,mul_assoc]

theorem scale_mark (s : Fin 16) (j : Fin 2) :
    c.residue (scale c s j : c.R) = 1 := by
  have h := congrArg c.residue (scale_anchor c s j)
  rw [map_mul,preliminary_mark,scalar_mark] at h
  exact (mul_right_cancel₀ (actual_anchor_nonzero s j)
    (h.trans (one_mul _).symm))

theorem scale_inv_mark (s : Fin 16) :
    c.residue (↑(scale c s 0 * scale c s 1)⁻¹ : c.R) = 1 := by
  have h := congrArg c.residue
    (show ((scale c s 0 * scale c s 1 : c.Rˣ) : c.R) *
      (↑(scale c s 0 * scale c s 1)⁻¹ : c.R) = 1 by simp)
  simpa only [map_mul,map_one,Units.val_mul,scale_mark,one_mul] using h

def factors (x : FactorSlot) : c.R :=
  match x.2.1 with
  | .u => (scale c x.1 0 : c.R) * preliminary c x
  | .v => (scale c x.1 1 : c.R) * preliminary c x
  | .w => (↑(scale c x.1 0 * scale c x.1 1)⁻¹ : c.R) * preliminary c x

theorem factors_mark (x : FactorSlot) :
    c.residue (factors c x) = ActualCore.markFactor x := by
  obtain ⟨s,m,i⟩ := x
  cases m <;> simp only [factors,map_mul,scale_mark,scale_inv_mark,
    preliminary_mark,one_mul]

theorem factors_anchor (a : AnchorSlot) :
    factors c (ActualCore.anchor a) =
      scalar c (ActualCore.markFactor (ActualCore.anchor a)) := by
  obtain ⟨s,j⟩ := a
  fin_cases j
  · exact scale_anchor c s 0
  · exact scale_anchor c s 1

theorem factors_term (g : Fin 2) (s i j k : Fin 8) :
    factors c (slot g s .u i) * factors c (slot g s .v j) *
      factors c (slot g s .w k) =
      rawFirst c g i s * rawSecond c g j s * rawThird c g s k := by
  let a := scale c (MarkedSpectral.orderedLabel g s) 0
  let b := scale c (MarkedSpectral.orderedLabel g s) 1
  have h : (a : c.R)*(b : c.R)*(↑(a*b)⁻¹ : c.R)=1 := by
    rw [← Units.val_mul]
    simp
  calc
    _ = ((a : c.R)*(b : c.R)*(↑(a*b)⁻¹ : c.R)) *
        (pre c g s .u i * pre c g s .v j * pre c g s .w k) := by
      simp only [factors,preliminary_slot,slot,a,b]
      ring
    _ = _ := by rw [h,one_mul,pre_term]

theorem aggregate_recovered (g : Fin 2) (e : CoreEquation) :
    aggregate (factors c) g e = c.f (entry g e.1 e.2.1 e.2.2) := by
  rw [raw_factor_entry]
  unfold aggregate
  apply Finset.sum_congr rfl
  intro s _
  exact factors_term c g s e.1 e.2.1 e.2.2

end
end Brent.Paper2.Geometry.AbsoluteAnchoredFactors
