import Brent.Paper2.Nonlinear.Agent62BoundaryJetCentralizer

/-! Construct the line restriction from the actual physical moving
scalar slots and determinant cubic. Retain a possible first-order
cubic term: its constant part is zero on the graph line, but its
derivative is not discarded. -/
namespace Brent.Paper2.Nonlinear.Agent62BoundaryJet
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankBoundary (el em bs bt d0 d1)
open Receiving.Agent28OddJetCoefficients (cubicJet)
open Receiving.Agent26CrossBoundary (mixLeftJet mixRightJet)
open Receiving.Worker17 (reciprocal reciprocal_right)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def aJet : DualNumber (L o) :=
  mixLeftJet (physicalBase o) (Agent31GraphRankJet.p o)
    (graphRoot o) (graphOther o) 0
def eJet : DualNumber (L o) :=
  mixRightJet (physicalBase o) (Agent31GraphRankJet.p o)
    (graphRoot o) (graphOther o) 0
def eInv : DualNumber (L o) := reciprocal (eJet o).fst (eJet o).snd
def lineU : DualNumber (L o) := -eInv o
def lineW : DualNumber (L o) := -(aJet o*eInv o)

theorem e_cancel (he : (eJet o).fst≠0) : eJet o*eInv o=1 := by
  have h : eJet o=⟨(eJet o).fst,(eJet o).snd⟩ := by
    apply TrivSqZeroExt.ext <;> rfl
  unfold eInv
  conv_lhs => rw [h]
  exact reciprocal_right _ _ he

theorem scalar_line_zero (he : (eJet o).fst≠0) (x : BJ o) :
    1+liftCoeffs o (aJet o)*x+
      liftCoeffs o (eJet o)*(liftCoeffs o (lineU o)+liftCoeffs o (lineW o)*x)=0 := by
  have h := congrArg (liftCoeffs o) (e_cancel o he)
  simp only [map_mul,map_one] at h
  simp only [lineU,lineW,map_neg,map_mul]
  linear_combination -(1+liftCoeffs o (aJet o)*x)*h

theorem line_values (ha : (aJet o).fst=el o) (he : (eJet o).fst=em o) :
    (lineU o).fst=d0 o ∧ (lineW o).fst=d1 o := by
  simp [lineU,lineW,eInv,reciprocal,ha,he,d0,d1,
    TrivSqZeroExt.fst_mul,div_eq_mul_inv]

section Coefficients
variable {A : Type*} [CommRing A]

def lineCoeff (q : CubicReduction.Coeff A) (u w : A) : Fin 4 → A :=
  ![q.d*u+q.dd*u^2+q.ddd*u^3,
    q.c+q.d*w+q.cd*u+2*q.dd*u*w+q.cdd*u^2+3*q.ddd*u^2*w,
    q.cc+q.cd*w+q.dd*w^2+q.ccd*u+2*q.cdd*u*w+3*q.ddd*u*w^2,
    q.ccc+q.ccd*w+q.cdd*w^2+q.ddd*w^3]

theorem line_expand (q : CubicReduction.Coeff A) (u w x : A) :
    CubicReduction.eval q x (u+w*x)=
      lineCoeff q u w 0+lineCoeff q u w 1*x+
        lineCoeff q u w 2*x^2+lineCoeff q u w 3*x^3 := by
  simp [lineCoeff,CubicReduction.eval] <;> ring

theorem lineCoeff_map {B : Type*} [CommRing B] (f : A →+* B)
    (q : CubicReduction.Coeff A) (u w : A) (i : Fin 4) :
    f (lineCoeff q u w i)=lineCoeff (CubicReduction.mapCoeff f q) (f u) (f w) i := by
  fin_cases i <;> simp [lineCoeff,CubicReduction.mapCoeff]

end Coefficients

def sourceCubic : CubicReduction.Coeff (DualNumber (L o)) :=
  cubicJet (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o)

def lineJet (i : Fin 4) : DualNumber (L o) :=
  lineCoeff (sourceCubic o) (lineU o) (lineW o) i

def leadInv : DualNumber (L o) := reciprocal (lineJet o 2).fst (lineJet o 2).snd

theorem lead_cancel (h : (lineJet o 2).fst≠0) : lineJet o 2*leadInv o=1 := by
  have he : lineJet o 2=⟨(lineJet o 2).fst,(lineJet o 2).snd⟩ := by
    apply TrivSqZeroExt.ext <;> rfl
  unfold leadInv
  conv_lhs => rw [he]
  exact reciprocal_right _ _ h

def normJet (i : Fin 4) : DualNumber (L o) := leadInv o*lineJet o i

theorem norm_two (h : (lineJet o 2).fst≠0) : normJet o 2=1 := by
  rw [normJet,mul_comm,lead_cancel o h]

/-- In the actual graph quadratic algebra z³=(s²-t)z+st.
This identity retains the cubic coefficient's first derivative. -/
theorem root_cube :
    graphZ o^3=ofGraph o ((bs o)^2-bt o)*graphZ o+ofGraph o (bs o*bt o) := by
  simp only [map_sub,map_pow,map_mul]
  linear_combination (graphZ o-ofGraph o (bs o))*graph_z_relation o

def effectiveS : L o :=
  (normJet o 1).snd+(normJet o 3).snd*((bs o)^2-bt o)
def effectiveT : L o :=
  (normJet o 0).snd+(normJet o 3).snd*bs o*bt o

def actualFirst : BJ o := movingFirst o (effectiveS o) (effectiveT o)
def actualSecond : BJ o :=
  liftCoeffs o (lineU o)+liftCoeffs o (lineW o)*actualFirst o

theorem actualFirst_value : (actualFirst o).fst=graphZ o := rfl

theorem actualSecond_value (ha : (aJet o).fst=el o) (he : (eJet o).fst=em o) :
    (actualSecond o).fst=graphSecond o := by
  obtain ⟨hu,hw⟩ := line_values o ha he
  simp [actualSecond,actualFirst,movingFirst,liftCoeffs,dualMap,
    TrivSqZeroExt.fst_mul,graphSecond,hu,hw]

theorem actual_scalar_zero (he : (eJet o).fst≠0) :
    1+liftCoeffs o (aJet o)*actualFirst o+
      liftCoeffs o (eJet o)*actualSecond o=0 :=
  scalar_line_zero o he (actualFirst o)

/-- The exact constant normalization is a separate characteristic-
zero obligation. Once supplied, the physical line cubic vanishes at
the constructed first jet, even if its cubic tangent is nonzero. -/
theorem actual_normalized_zero
    (h2 : (lineJet o 2).fst≠0)
    (h0 : (normJet o 0).fst=bt o)
    (h1 : (normJet o 1).fst=bs o)
    (h3 : (normJet o 3).fst=0) :
    liftCoeffs o (normJet o 0)+liftCoeffs o (normJet o 1)*actualFirst o+
      liftCoeffs o (normJet o 2)*(actualFirst o)^2+
      liftCoeffs o (normJet o 3)*(actualFirst o)^3=0 := by
  rw [norm_two o h2,map_one,one_mul]
  apply TrivSqZeroExt.ext
  · simp [liftCoeffs,dualMap,actualFirst,movingFirst,TrivSqZeroExt.fst_mul,
      pow_succ,h0,h1,h3]
    linear_combination graph_z_relation o
  · have h := first_tangent_equation o (effectiveS o) (effectiveT o)
    unfold slope effectiveS effectiveT at h
    simp only [map_add,map_mul,map_sub,map_pow] at h
    simp [liftCoeffs,dualMap,actualFirst,movingFirst,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul,pow_succ,h0,h1,h3]
    have hc := root_cube o
    simp only [map_sub,map_pow,map_mul] at hc
    linear_combination h+ofGraph o (normJet o 3).snd*hc

theorem actual_moving_cubic_zero
    (h2 : (lineJet o 2).fst≠0)
    (h0 : (normJet o 0).fst=bt o)
    (h1 : (normJet o 1).fst=bs o)
    (h3 : (normJet o 3).fst=0) :
    CubicReduction.eval (CubicReduction.mapCoeff (liftCoeffs o) (sourceCubic o))
      (actualFirst o) (actualSecond o)=0 := by
  rw [actualSecond,line_expand]
  simp_rw [← lineCoeff_map]
  change liftCoeffs o (lineJet o 0)+liftCoeffs o (lineJet o 1)*actualFirst o+
    liftCoeffs o (lineJet o 2)*(actualFirst o)^2+
    liftCoeffs o (lineJet o 3)*(actualFirst o)^3=0
  have h := actual_normalized_zero o h2 h0 h1 h3
  simp only [normJet,map_mul] at h
  have hu := congrArg (liftCoeffs o) (lead_cancel o h2)
  simp only [map_mul,map_one] at hu
  calc
    _ = liftCoeffs o (lineJet o 2)*
        (liftCoeffs o (leadInv o)*
          (liftCoeffs o (lineJet o 0)+liftCoeffs o (lineJet o 1)*actualFirst o+
            liftCoeffs o (lineJet o 2)*(actualFirst o)^2+
            liftCoeffs o (lineJet o 3)*(actualFirst o)^3)) := by
      rw [← mul_assoc,hu,one_mul]
    _ = 0 := by
      have hh : liftCoeffs o (leadInv o)*
          (liftCoeffs o (lineJet o 0)+liftCoeffs o (lineJet o 1)*actualFirst o+
            liftCoeffs o (lineJet o 2)*(actualFirst o)^2+
            liftCoeffs o (lineJet o 3)*(actualFirst o)^3)=0 := by
        calc
          _ = liftCoeffs o (leadInv o)*liftCoeffs o (lineJet o 0)+
              (liftCoeffs o (leadInv o)*liftCoeffs o (lineJet o 1))*actualFirst o+
              (liftCoeffs o (leadInv o)*liftCoeffs o (lineJet o 2))*(actualFirst o)^2+
              (liftCoeffs o (leadInv o)*liftCoeffs o (lineJet o 3))*(actualFirst o)^3 := by ring
          _ = 0 := h
      rw [hh,mul_zero]

end
end Brent.Paper2.Nonlinear.Agent62BoundaryJet
