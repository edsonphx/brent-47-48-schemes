import Brent.Paper2.CoreData.Dictionary

/-! The actual ordered 16 × 3 × 8 section from cycle120/section.json.
Each entry is a pair of dictionary indices. The 32 anchors are the
first nonzero entries at the mark in the first two factors, and are
constant on this five-base section. The two misplaced entries in
term 15, mode v, were swapped as whole rational pairs after the
canonical marked frame audit. The original section.json member was recovered and its SHA-256
(a22763a78bae7881d0207c7e74cf10b0e85656c16b3d3e3944255ec2cfcfbd4c)
verified. Specializing its sixth raw variable to one gives matching
canonical dictionary and table fingerprints, including corrected term 15. -/
namespace Brent.Paper2.ActualCore

open Core
def table : Fin 16 → Fin 24 → Fin 59 × Fin 59 :=
  ![![(0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (3,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (4,5), (6,5), (0,1), (0,1), (7,5), (8,5), (8,5)],
    ![(0,1), (0,1), (9,1), (9,10), (11,10), (0,1), (0,1), (12,1), (0,1), (0,1), (0,1), (2,1), (13,14), (0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (15,16), (0,1), (0,1), (0,1), (17,1)],
    ![(0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (18,1), (0,1), (0,1), (0,1), (0,1), (9,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (19,20), (1,21), (19,20), (11,20)],
    ![(0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (9,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (11,14), (22,23), (0,1), (22,24), (0,1), (0,1), (0,1), (1,1), (12,10)],
    ![(0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (25,26), (17,1), (0,1), (0,1), (0,1), (0,1), (1,1), (1,1)],
    ![(0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (27,23), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (6,5), (0,1), (0,1), (28,29), (0,1), (0,1), (30,29), (0,1), (31,21), (31,21)],
    ![(0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (9,1), (32,1), (0,1), (0,1), (9,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (33,34), (35,36), (37,18), (0,1), (0,1)],
    ![(0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (38,1), (0,1), (0,1), (0,1), (2,1), (11,14), (0,1), (0,1), (0,1), (0,1), (0,1), (9,39), (14,40), (0,1), (37,40), (0,1), (17,10)],
    ![(2,1), (0,1), (9,1), (0,1), (2,1), (0,1), (0,1), (12,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (37,41), (0,1), (0,1), (17,1), (0,1)],
    ![(0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (42,24), (27,23), (0,1), (0,1), (2,1), (25,12), (0,1), (0,1), (43,14), (0,1), (0,1), (0,1), (0,1), (0,1), (44,29), (0,1), (0,1), (0,1)],
    ![(0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (2,1), (0,1), (9,1), (0,1), (0,1), (0,1), (0,1), (9,1), (0,1), (45,43), (0,1), (46,47), (0,1), (0,1), (48,47), (7,5), (0,1), (0,1)],
    ![(2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (12,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (14,12), (49,12), (37,12), (1,1), (0,1)],
    ![(2,1), (0,1), (50,23), (2,12), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (0,1), (0,1), (51,14), (0,1), (52,53), (0,1), (0,1), (7,5), (0,1), (0,1)],
    ![(0,1), (2,1), (0,1), (0,1), (0,1), (0,1), (54,47), (0,1), (0,1), (2,1), (0,1), (0,1), (0,1), (2,1), (0,1), (55,43), (0,1), (1,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)],
    ![(0,1), (0,1), (9,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (2,1), (56,23), (9,1), (57,23), (2,12), (0,1), (19,23), (12,14), (12,14)],
    ![(2,1), (0,1), (0,1), (2,10), (42,24), (0,1), (0,1), (0,1), (2,1), (25,12), (0,1), (0,1), (0,1), (43,14), (0,1), (0,1), (58,1), (0,1), (12,5), (0,1), (0,1), (0,1), (0,1), (0,1)]]

def modeIndex : Mode → Nat
  | .u => 0
  | .v => 1
  | .w => 2

theorem modeIndex_lt (m : Mode) : modeIndex m < 3 := by
  cases m <;> decide

def index (m : Mode) (k : Fin 8) : Fin 24 :=
  ⟨8 * modeIndex m + k.val, by have h := modeIndex_lt m; omega⟩

def pair (x : FactorSlot) : Fin 59 × Fin 59 :=
  table x.1 (index x.2.1 x.2.2)

noncomputable def num (x : FactorSlot) : P := poly (pair x).1
noncomputable def den (x : FactorSlot) : P := poly (pair x).2

def markFactor (x : FactorSlot) : Rat :=
  valueAtMark (pair x).1 / valueAtMark (pair x).2

def anchorIndex : Fin 16 → Fin 2 → Fin 8 :=
  ![![5,0],![2,3],![1,4],![4,0],![1,1],![5,4],![1,2],![3,3],![0,2],![5,2],![5,0],![0,2],![0,5],![1,1],![2,7],![0,0]]

def anchor (a : AnchorSlot) : FactorSlot :=
  (a.1, if a.2 = 0 then Mode.u else Mode.v, anchorIndex a.1 a.2)

theorem anchor_injective : Function.Injective anchor := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have hs : s = t := congrArg Prod.fst h
  subst t
  have hm := congrArg (fun x : FactorSlot => x.2.1) h
  fin_cases i <;> fin_cases j <;> simp [anchor] at hm ⊢

/-- A small decidable table check. Only closed rational arithmetic
is reduced; no polynomial expansion or native compiler is needed. -/
theorem denominator_values_nonzero :
    ∀ s : Fin 16, ∀ k : Fin 24,
      valueAtMark (table s k).2 ≠ 0 := by
  decide

theorem den_at_mark (x : FactorSlot) :
    MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) (den x) ≠ 0 := by
  rw [den,eval_poly]
  exact denominator_values_nonzero x.1 (index x.2.1 x.2.2)

theorem eval_num (x : FactorSlot) :
    MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) (num x) =
      markFactor x *
        MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) (den x) := by
  rw [num,den,eval_poly,eval_poly]
  unfold markFactor
  exact (div_mul_cancel₀ _ (denominator_values_nonzero x.1
    (index x.2.1 x.2.2))).symm

/-- All selected anchors are constant numerators and denominator one.
This is stronger than merely nonzero anchors at the mark. -/
theorem anchor_table :
    ∀ s : Fin 16, ∀ j : Fin 2,
      (pair (anchor (s,j))).2 = 1 ∧
      ((pair (anchor (s,j))).1 = 2 ∨ (pair (anchor (s,j))).1 = 9) := by
  decide

theorem anchor_constant (a : AnchorSlot) :
    den (anchor a) = 1 ∧
      num (anchor a) = MvPolynomial.C (markFactor (anchor a)) := by
  obtain ⟨s,j⟩ := a
  obtain ⟨hd,hn⟩ := anchor_table s j
  constructor
  · simp [den,hd,poly]
  · rcases hn with hn | hn
    · rw [num, hn, markFactor, hn, hd]
      change (MvPolynomial.C (2 : Rat) : P) = MvPolynomial.C ((2 : Rat) / 1)
      norm_num
    · rw [num, hn, markFactor, hn, hd]
      change (MvPolynomial.C (-2 : Rat) : P) = MvPolynomial.C ((-2 : Rat) / 1)
      norm_num

/-- The correction moves the entire rational entry, not just its
evaluation at the mark. -/
theorem corrected_pair :
    pair (15, Mode.v, 4)=(0,1) ∧ pair (15, Mode.v, 5)=(43,14) := by
  decide

end Brent.Paper2.ActualCore
