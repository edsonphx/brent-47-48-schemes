import Brent.Paper2.Nonlinear.OddRankPhysical

/-! The actual reference pencil specializes to the independently
archived odd witness. Every lift below is obtained from its physical
formula. The archived reference is compared only after computing the
source at the original modular graph anchor. -/
namespace Brent.Paper2.Nonlinear.OddRankReference
open scoped BigOperators
open OddRankSource OddRankPhysical ModularRegularAt
open Receiving (GraphBase)
open PhysicalReference
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
variable (o : Unit)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | apply ModularRegularAt.div
    | apply ModularRegularAt.inv
    | decide))

theorem om_regular :
    MatAt (ctx o) (PhysicalSource.Om base.physical)
      (PhysicalSource.Om anchor.physical) := by
  have hA := A_regular o
  have hT := T_regular o
  have hs := s_regular o
  have hr := r_regular o
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.Om,PhysicalSource.graded,PhysicalSource.omega,
      PhysicalSource.flip] <;> reg

theorem x_regular :
    MatAt (ctx o) (Receiving.X base) (Receiving.X anchor) := by
  unfold Receiving.X
  exact cache (ctx o) (matrix_mul (ctx o) (donor_regular o 0)
    (matrix_inv (ctx o) (donor_regular o 1) (by decide)))

theorem q_regular :
    MatAt (ctx o) (Receiving.Q base) (Receiving.Q anchor) := by
  unfold Receiving.Q
  exact cache (ctx o) (matrix_sub (ctx o)
    (matrix_sub (ctx o) (matrix_mul (ctx o) (x_regular o) (x_regular o))
      (matrix_smul (ctx o) (cg_regular o) (x_regular o)))
    (matrix_smul (ctx o) (A_regular o) (matrix_one (ctx o))))

theorem weighted_regular :
    MatAt (ctx o) (weightedZ base) (weightedZ anchor) := by
  unfold weightedZ
  exact cache (ctx o) (matrix_mul (ctx o)
    (matrix_mul (ctx o)
      (matrix_mul (ctx o) (matrix_transpose (ctx o) (receiver_regular o 1))
        (om_regular o)) (q_regular o)) (donor_regular o 1))

theorem coeff_regular {a : Matrix (Fin 4) (Fin 4) K}
    {b : Matrix (Fin 4) (Fin 4) E}
    (h : MatAt (ctx o) a b) (i : Nat) :
    At (ctx o) (SmallDet.coeff a i) (SmallDet.coeff b i) := by
  obtain ⟨M,he,hm⟩ := matrix_lift (ctx o) h
  refine ⟨SmallDet.coeff M i,?_,?_⟩
  · rw [CrossPolynomialOperator.map_coeff,he]
  · rw [CrossPolynomialOperator.map_coeff,hm]

theorem powers_regular (n : Nat) :
    At (ctx o) (Receiving.powers base.A (PhysicalSource.cg base.physical) n).1
      (Receiving.powers anchor.A (PhysicalSource.cg anchor.physical) n).1 ∧
    At (ctx o) (Receiving.powers base.A (PhysicalSource.cg base.physical) n).2
      (Receiving.powers anchor.A (PhysicalSource.cg anchor.physical) n).2 := by
  induction n with
  | zero =>
    exact ⟨ModularRegularAt.one (ctx o),ModularRegularAt.zero (ctx o)⟩
  | succ n ih =>
    exact ⟨ModularRegularAt.mul (ctx o) (A_regular o) ih.2,
      ModularRegularAt.sub (ctx o) ih.1
        (ModularRegularAt.mul (ctx o) (cg_regular o) ih.2)⟩

theorem quartic_regular (j : Fin 2) :
    At (ctx o) (Receiving.quarticRemainder base j)
      (Receiving.quarticRemainder anchor j) := by
  unfold Receiving.quarticRemainder
  apply ModularRegularAt.sum
  intro i _
  apply ModularRegularAt.mul
  · apply coeff_regular o
    intro a b
    exact ModularRegularAt.neg (ctx o) (block (ctx o) (x_regular o) 0 a b)
  · split
    · exact (powers_regular o i.val).1
    · exact (powers_regular o i.val).2

theorem ruling_matrix_regular :
    MatAt (ctx o) (Receiving.ActualRulingRatio.rulingMatrix base)
      (Receiving.ActualRulingRatio.rulingMatrix anchor) := by
  have hA := A_regular o
  have hc := cg_regular o
  have ht := tg_regular o 1 1
  have he := tg_regular o 1 0
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Receiving.ActualRulingRatio.rulingMatrix,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.head_fin_const] <;> reg

theorem ruling_regular (i : Fin 2) :
    At (ctx o) (Receiving.ruling base (Receiving.gauge base) i)
      (Receiving.ruling anchor (Receiving.gauge anchor) i) := by
  have hi := matrix_inv (ctx o) (ruling_matrix_regular o) (by decide)
  change At (ctx o)
    ((Receiving.inv (Receiving.ActualRulingRatio.rulingMatrix base)).mulVec
      (Receiving.quarticRemainder base) i)
    ((Receiving.inv (Receiving.ActualRulingRatio.rulingMatrix anchor)).mulVec
      (Receiving.quarticRemainder anchor) i)
  simp only [Matrix.mulVec,dotProduct]
  apply ModularRegularAt.sum
  intro j _
  exact ModularRegularAt.mul (ctx o) (hi i j) (quartic_regular o j)

theorem ratio_regular :
    At (ctx o) (rulingRatio base) (rulingRatio anchor) :=
  ModularRegularAt.div (ctx o) (ruling_regular o 1) (ruling_regular o 0) (by decide)

-- These are source evaluations, not assumptions about the witness.
theorem A_binding : anchor.physical.A=OddRuling.A := by decide +kernel
theorem cg_binding : PhysicalSource.cg anchor.physical=OddRuling.cg := by decide +kernel
theorem ratio_binding : rulingRatio anchor=OddRuling.p := by decide +kernel

theorem receiver_binding : ∀ h i j : Fin 4,
    PhysicalSource.R anchor.physical h (Fin.ofNat 8 i.val)
      (Fin.ofNat 8 j.val)=OddRuling.R h (Fin.ofNat 8 i.val)
      (Fin.ofNat 8 j.val) := by decide +kernel

theorem receiver_all_entries : ∀ h : Fin 4, ∀ i j : Fin 8,
    PhysicalSource.R anchor.physical h i j=OddRuling.R h i j := by decide +kernel

theorem omega_all_entries : ∀ i j : Fin 8,
    PhysicalSource.Om anchor.physical i j=OddRuling.Om i j := by decide +kernel

theorem weighted_all_entries : ∀ i j : Fin 8,
    weightedZ anchor i j=OddRuling.Z i j := by decide +kernel

theorem second_regular :
    At (ctx o) secondRoot (OddRuling.mu) := by
  have hA := A_regular o
  have hc := cg_regular o
  have hp := ratio_regular o
  have hl := first_regular o
  have hden : 1+rulingRatio anchor*OddRuling.ell ≠ 0 := by
    decide
  have hm : At (ctx o) secondRoot
      (companion anchor.A (PhysicalSource.cg anchor.physical)
        (rulingRatio anchor) (OddRuling.ell)) := by
    unfold secondRoot companion
    reg
  have he : companion anchor.A (PhysicalSource.cg anchor.physical)
      (rulingRatio anchor) (OddRuling.ell)=OddRuling.mu := by
    change companion anchor.physical.A _ _ _=_
    rw [A_binding,cg_binding,ratio_binding]
    rfl
  rwa [he] at hm

structure RefAt (x : K) (a : E) : Prop where
  r : MatAt (ctx o) (refR base x) (refR anchor a)
  u : MatAt (ctx o) (refU base x) (refU anchor a)
  j0 : MatAt (ctx o) (refJ0 base x) (refJ0 anchor a)
  j1 : MatAt (ctx o) (refJ1 base x) (refJ1 anchor a)
  s : At (ctx o) (refS base x) (refS anchor a)
  b : At (ctx o) (refB base x) (refB anchor a)

theorem ref_regular {x : K} {a : E} (hx : At (ctx o) x a)
    (hr : (refR anchor a).det ≠ 0)
    (hg : ((Receiving.cache ((refR anchor a).transpose*
      PhysicalSource.Om anchor.physical))).det ≠ 0) :
    RefAt o x a := by
  have hR : MatAt (ctx o) (refR base x) (refR anchor a) := by
    unfold refR
    exact cache (ctx o) (matrix_add (ctx o) (receiver_regular o 0)
      (matrix_smul (ctx o) hx (receiver_regular o 1)))
  have hU : MatAt (ctx o) (refU base x) (refU anchor a) := by
    unfold refU
    exact cache (ctx o) (matrix_mul (ctx o)
      (matrix_inv (ctx o) (cache (ctx o)
        (matrix_mul (ctx o) (matrix_transpose (ctx o) hR) (om_regular o))) hg)
      (weighted_regular o))
  have hJ : MatAt (ctx o) (refJ0 base x) (refJ0 anchor a) :=
    matrix_inv (ctx o) hR hr
  have hM : MatAt (ctx o) (refA base x) (refA anchor a) :=
    cache (ctx o) (matrix_mul (ctx o) hU hJ)
  have hS : At (ctx o) (refS base x) (refS anchor a) := by
    unfold refS
    apply ModularRegularAt.div (ctx o)
    · exact ModularRegularAt.sum (ctx o) Finset.univ _ _
        (fun i _ => hM (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))
    · exact ModularRegularAt.nat (ctx o) 2
    · decide
  have hB : At (ctx o) (refB base x) (refB anchor a) :=
    matrix_sub (ctx o) (matrix_smul (ctx o) hS hM)
      (matrix_mul (ctx o) hM hM) 0 0
  have hJ1 : MatAt (ctx o) (refJ1 base x) (refJ1 anchor a) := by
    unfold refJ1
    exact cache (ctx o) (matrix_mul (ctx o) hJ
      (matrix_sub (ctx o) (matrix_smul (ctx o) hS (matrix_one (ctx o))) hM))
  exact ⟨hR,hU,hJ,hJ1,hS,hB⟩

theorem left_regular :
    RefAt o firstRoot (OddRuling.ell) :=
  ref_regular o (first_regular o)
    (by decide) (by decide)

theorem right_regular :
    RefAt o secondRoot (OddRuling.mu) :=
  ref_regular o (second_regular o)
    (by decide) (by decide)

-- Complete reference binding at both actual ordered roots.
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem anchor_ref_entries : ∀ t : Fin 2, ∀ i j : Fin 8,
    let a := if t=0 then OddRuling.ell else OddRuling.mu
    let b := OddRuling.ref a
    refR anchor a i j=b.r i j ∧
    refU anchor a i j=b.u i j ∧
    refJ0 anchor a i j=b.j0 i j ∧
    refJ1 anchor a i j=b.j1 i j := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem anchor_ref_scalars : ∀ t : Fin 2,
    let a := if t=0 then OddRuling.ell else OddRuling.mu
    let b := OddRuling.ref a
    refS anchor a=b.s ∧ refB anchor a=b.b := by decide +kernel

theorem leftR_archive : MatAt (ctx o) (refR base firstRoot) OddRuling.leftRef.r := by
  intro i j
  have h := (left_regular o).r i j
  rw [(anchor_ref_entries 0 i j).1] at h
  exact h

theorem rightR_archive : MatAt (ctx o) (refR base secondRoot) OddRuling.rightRef.r := by
  intro i j
  have h := (right_regular o).r i j
  rw [(anchor_ref_entries 1 i j).1] at h
  exact h

end
end Brent.Paper2.Nonlinear.OddRankReference
