import Brent.Paper2.Geometry.MovingCoreFrameAlgebra
import Brent.Paper2.Archive.NormalizedBaseMap

/-! Exact inverse of the archived base map on the marked unit open.
The inverse is verified by polynomial cross multiplication, so the
identity holds over arbitrary commutative rings, not just fields. -/
namespace Brent.Paper2.Geometry.MovingCoreFrame
open Archive.SparseRat Archive.TransportCheck Archive.SparsePullback
open scoped BigOperators
noncomputable section

variable {R T : Type*} [CommRing R] [CommRing T]
variable (c : MarkedEvaluation R)

abbrev N := Archive.SectionBinding.N
abbrev D := Archive.SectionBinding.D

def normalizedBase (i : Fin 6) : R :=
  fraction c (N i) (D i) (Archive.NormalizedSection.coordinate_units i)

theorem normalizedBase_binding (i : Fin 6) :
    val c (D i)*normalizedBase c i=val c (N i) := fraction_binding c _ _ _

theorem normalizedBase_mark (i : Fin 6) :
    c.residue (normalizedBase c i)=1 := by
  rw [normalizedBase,fraction_mark,Archive.NormalizedBaseMap.archive_coordinate_mark]
  exact div_self (Archive.NormalizedSection.coordinate_units i)

theorem normalizedBase_cut : normalizedBase c 2=1 := by
  apply (val_unit c (D 2) (Archive.NormalizedSection.coordinate_units 2)).mul_left_cancel
  rw [normalizedBase_binding,mul_one]
  exact congrArg (val c) (by decide : N 2=D 2)

def normalizedContext : MarkedEvaluation R where
  E := evalCoordinates c.E (normalizedBase c)
  residue := c.residue
  marked := by
    intro p
    have he : c.residue.comp (evalCoordinates c.E (normalizedBase c)) =
        MvPolynomial.eval (fun _ : Fin 6 => (1 : Rat)) := by
      apply MvPolynomial.ringHom_ext
      · intro q
        simpa [evalCoordinates] using c.marked (scalar q)
      · intro i
        simpa [evalCoordinates] using normalizedBase_mark c i
    rw [←RingHom.comp_apply,he,eval_mark]
  reflect_unit := c.reflect_unit

def variablePoly (i : Fin 6) : Poly := [(fun j => if j=i then 1 else 0,1)]

theorem denote_variablePoly (i : Fin 6) : denote (variablePoly i)=MvPolynomial.X i := by
  have h : ex (fun j : Fin 6 => if j=i then 1 else 0)=Finsupp.single i 1 := by
    ext j
    simp [ex,Finsupp.single_apply]
  simp [variablePoly,mono,h,MvPolynomial.X]

def invNum (j : Fin 5) : Poly :=
  ![mulN (scalar 2) (variablePoly 0),mulN (scalar 2) (variablePoly 0),
    mulN (variablePoly 0) (variablePoly 5 ++ scalar 1),
    variablePoly 3,mulN (scalar 2) (variablePoly 4)] j

def invDen (j : Fin 5) : Poly :=
  ![mulN (variablePoly 0 ++ variablePoly 1 ++ scalar (-1)) (variablePoly 5 ++ scalar 1),
    variablePoly 0 ++ variablePoly 1,
    mulN (variablePoly 4) (variablePoly 0 ++ variablePoly 1),
    scalar 1,mulN (variablePoly 5) (variablePoly 5 ++ scalar 1)] j

def invBound (j : Fin 5) := bound (invNum j ++ invDen j)

def invError (j : Fin 5) : Poly :=
  pullback N D (invBound j) (invNum j) ++
    neg (mulN (variablePoly j.castSucc) (pullback N D (invBound j) (invDen j)))

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem invDen_unit : ∀ j, mark (invDen j)≠0 := by decide +kernel
theorem invMark : ∀ j, mark (invNum j)=mark (invDen j) := by decide +kernel
theorem invCommon_unit : ∀ j, mark (common D (invBound j))≠0 := by decide +kernel
theorem invChecked : ∀ j, check (invError j)=true := by decide +kernel

def recoveredBase (j : Fin 5) : R :=
  fraction c (invNum j) (invDen j) (invDen_unit j)

theorem recoveredBase_mark (j : Fin 5) :
    c.residue (recoveredBase c j)=1 := by
  rw [recoveredBase,fraction_mark,invMark]
  exact div_self (invDen_unit j)

theorem recovered_forward (j : Fin 5) :
    recoveredBase (normalizedContext c) j=c.E (MvPolynomial.X j.castSucc) := by
  have hn := pullback_eval c.E (normalizedBase c) N D (invBound j) (invNum j)
    (normalizedBase_binding c) (fun t ht i => le_bound (List.mem_append_left _ ht) i)
  have hd := pullback_eval c.E (normalizedBase c) N D (invBound j) (invDen j)
    (normalizedBase_binding c) (fun t ht i => le_bound (List.mem_append_right _ ht) i)
  have h := zero_of_check _ (invChecked j)
  simp only [invError,denote_append,denote_neg,denote_mulN,←sub_eq_add_neg,
    sub_eq_zero,denote_variablePoly] at h
  have he := congrArg c.E h
  simp only [map_mul] at he
  rw [hn,hd] at he
  have hh : val (normalizedContext c) (invNum j)=
      c.E (MvPolynomial.X j.castSucc)*val (normalizedContext c) (invDen j) := by
    apply (val_unit c _ (invCommon_unit j)).mul_left_cancel
    change c.E (denote (common D (invBound j)))*_ = _
    calc
      _ = c.E (MvPolynomial.X j.castSucc) *
          (c.E (denote (common D (invBound j))) *
            val (normalizedContext c) (invDen j)) := he
      _ = _ := by ring
  apply (val_unit (normalizedContext c) _ (invDen_unit j)).mul_left_cancel
  rw [recoveredBase,fraction_binding,hh,mul_comm]

/-- Naturality needs no choice of inverse to be preserved: the
multiplicative binding uniquely determines each fraction. -/
theorem map_fraction (f : R →+* T) (c' : MarkedEvaluation T)
    (h : f.comp c.E=c'.E) (n d : Poly) (hd : mark d≠0) :
    f (fraction c n d hd)=fraction c' n d hd := by
  apply (val_unit c' d hd).mul_left_cancel
  rw [fraction_binding]
  have he := congrArg f (fraction_binding c n d hd)
  simpa only [map_mul,val,←RingHom.comp_apply,h] using he

theorem map_recoveredBase (f : R →+* T) (c' : MarkedEvaluation T)
    (h : f.comp c.E=c'.E) (j : Fin 5) :
    f (recoveredBase c j)=recoveredBase c' j :=
  map_fraction c f c' h _ _ _

theorem map_inverse (f : R →+* T) (c' : MarkedEvaluation T)
    (h : f.comp c.E=c'.E) (m : Fin 3) (i j : Fin 8) :
    f (inverse c m i j)=inverse c' m i j := map_fraction c f c' h _ _ _

end
end Brent.Paper2.Geometry.MovingCoreFrame
