import Brent.Paper2.Nonlinear.Agent51GraphBoundaryUnits
import Brent.Paper2.Nonlinear.Agent41OddDerivativeConstant

/-! Agent 26: the canonical graph boundary root has invertible
derivative. A moving quadratic therefore has a unique first-order
lift in the dual numbers over the actual boundary algebra, without
a field instance on either algebra. -/
namespace Brent.Paper2.Nonlinear.Agent62BoundaryJet

open Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankBoundary (bs bt d0 d1 boundary_discriminant_ne)
noncomputable section

section SquareZero
variable {A B : Type*} [CommRing A] [CommRing B]

def valueHom : DualNumber A →+* A where
  toFun x := x.fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def dualMap (f : A →+* B) : DualNumber A →+* DualNumber B where
  toFun x := ⟨f x.fst,f x.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' := by intro x y; apply TrivSqZeroExt.ext <;> simp
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem dual_inverse {a b ai : A} (h : a*ai=1) :
    (⟨a,b⟩ : DualNumber A)*⟨ai,-(ai^2*b)⟩=1 := by
  apply TrivSqZeroExt.ext
  · exact h
  · simp [DualNumber.snd_mul,smul_eq_mul] <;>
      linear_combination -(ai*b)*h

theorem dual_unit (x : DualNumber A) (h : IsUnit x.fst) : IsUnit x := by
  obtain ⟨ai,ha⟩ := isUnit_iff_exists_inv.mp h
  refine isUnit_iff_exists_inv.mpr ⟨⟨ai,-(ai^2*x.snd)⟩,?_⟩
  exact dual_inverse ha

theorem dual_matrix_unit {n : Nat} (M : Matrix (Fin n) (Fin n) (DualNumber A))
    (h : IsUnit (M.map valueHom)) : IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply dual_unit
  change IsUnit (valueHom M.det)
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

end SquareZero

section Graph
open Agent27RankGraph
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
abbrev BA := GraphBoundary o
abbrev BJ := DualNumber (BA o)

def slope : BA o := 2*graphZ o+ofGraph o (bs o)

def slopeInv : BA o :=
  slope o*ofGraph o (((bs o)^2-4*bt o)⁻¹)

theorem slope_square :
    slope o*slope o=ofGraph o ((bs o)^2-4*bt o) := by
  simp only [slope,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination 4*graph_z_relation o

theorem slope_cancel : slope o*slopeInv o=1 := by
  rw [slopeInv,← mul_assoc,slope_square,← map_mul,
    mul_inv_cancel₀ (boundary_discriminant_ne o),map_one]

theorem slope_unit : IsUnit (slope o) :=
  isUnit_iff_exists_inv.mpr ⟨slopeInv o,slope_cancel o⟩

def liftCoeffs : DualNumber (L o) →+* BJ o := dualMap (ofGraph o)

/-- The tangent is forced by the moving monic quadratic; no
arbitrary choice of a boundary velocity is made. -/
def firstDot (sd td : L o) : BA o :=
  -(slopeInv o*(ofGraph o sd*graphZ o+ofGraph o td))

def movingFirst (sd td : L o) : BJ o :=
  ⟨graphZ o,firstDot o sd td⟩

theorem first_tangent_equation (sd td : L o) :
    slope o*firstDot o sd td+ofGraph o sd*graphZ o+ofGraph o td=0 := by
  unfold firstDot
  calc
    _ = -(slope o*slopeInv o)*(ofGraph o sd*graphZ o+ofGraph o td)+
      (ofGraph o sd*graphZ o+ofGraph o td) := by ring
    _ = 0 := by rw [slope_cancel]; ring

theorem first_tangent_unique (sd td : L o) (x : BA o)
    (h : slope o*x+ofGraph o sd*graphZ o+ofGraph o td=0) :
    x=firstDot o sd td := by
  have hh : slope o*(x-firstDot o sd td)=0 := by
    linear_combination h-first_tangent_equation o sd td
  calc
    x = x-firstDot o sd td+firstDot o sd td := by ring
    _ = firstDot o sd td := by
      have h' : x-firstDot o sd td=0 := by
        calc
          _ = (slope o*slopeInv o)*(x-firstDot o sd td) := by rw [slope_cancel,one_mul]
          _ = slopeInv o*(slope o*(x-firstDot o sd td)) := by ring
          _ = 0 := by rw [hh,mul_zero]
      rw [h',zero_add]

theorem moving_quadratic_zero (sd td : L o) :
    (movingFirst o sd td)^2+
      liftCoeffs o ⟨bs o,sd⟩*movingFirst o sd td+
      liftCoeffs o ⟨bt o,td⟩=0 := by
  apply TrivSqZeroExt.ext
  · simpa [movingFirst,liftCoeffs,dualMap,pow_two,TrivSqZeroExt.fst_mul]
      using graph_z_relation o
  · simp [movingFirst,liftCoeffs,dualMap,pow_two,DualNumber.snd_mul,smul_eq_mul]
    have h := first_tangent_equation o sd td
    unfold slope at h
    linear_combination h

def movingSecond (sd td u' w' : L o) : BJ o :=
  liftCoeffs o ⟨d0 o,u'⟩+
    liftCoeffs o ⟨d1 o,w'⟩*movingFirst o sd td

theorem movingSecond_value (sd td u' w' : L o) :
    (movingSecond o sd td u' w').fst=graphSecond o := by
  rfl

theorem movingSecond_tangent (sd td u' w' : L o) :
    (movingSecond o sd td u' w').snd=
      ofGraph o u'+ofGraph o w'*graphZ o+ofGraph o (d1 o)*firstDot o sd td := by
  simp [movingSecond,liftCoeffs,dualMap,movingFirst,DualNumber.snd_mul,
    smul_eq_mul] <;> ring

end Graph
end
end Brent.Paper2.Nonlinear.Agent62BoundaryJet
