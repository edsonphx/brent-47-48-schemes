import Brent.Paper2.Nonlinear.Agent44OddClosureEvaluation
import Brent.Paper2.Nonlinear.ActualOddRulingDegree

/-! The two sets of 32 generic ruling rows contract against the
actual common-pivot coefficient vector, with the original
determinant weights and multiplication orientation. -/
namespace Brent.Paper2.Nonlinear.Agent44OddClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.Agent32OddInterior
  (column columnEquiv grade_column chart_column mon_column entry_column pack)
open CrossPolynomialOperator (block)
open CrossProjectorBinding (vec)
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical)
open Agent30OddRankPolynomial (Data rulingM rulingRow)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

def leftSlot (quadratic : Bool) : Fin 7 := if quadratic then 2 else 5
def rightSlot (quadratic : Bool) : Fin 7 := if quadratic then 4 else 5

def entryIndex (i j : Fin 4) : Fin 16 :=
  ⟨4*i.val+j.val, by
    have hi := i.isLt
    have hj := j.isLt
    omega⟩

@[simp] theorem entryIndex_row (i j : Fin 4) :
    Fin.ofNat 4 (entryIndex i j).val=j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp [entryIndex,Fin.val_ofNat] <;> omega

@[simp] theorem entryIndex_first (i j : Fin 4) :
    Fin.ofNat 4 ((entryIndex i j).val/4)=i := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp [entryIndex,Fin.val_ofNat] <;> omega

def entryEquiv : (Fin 4 × Fin 4) ≃ Fin 16 where
  toFun x := entryIndex x.1 x.2
  invFun e := (Fin.ofNat 4 (e.val/4),Fin.ofNat 4 e.val)
  left_inv x := by
    rcases x with ⟨i,j⟩
    simp
  right_inv e := by
    apply Fin.ext
    have he := e.isLt
    simp [entryIndex,Fin.val_ofNat] <;> omega

def fullColumnEquiv : (Fin 2 × Fin 2 × Fin 7 × Fin 4 × Fin 4) ≃ Fin 448 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.prodCongr (Equiv.refl (Fin 7)) entryEquiv))).trans columnEquiv

def rulingIndex (g : Fin 2) (i j : Fin 4) : Fin 32 :=
  ⟨16*g.val+4*i.val+j.val,by
    have hg := g.isLt
    have hi := i.isLt
    have hj := j.isLt
    omega⟩

theorem rulingIndex_decode (i : Fin 32) :
    rulingIndex (Fin.ofNat 2 (i.val/16)) (Fin.ofNat 4 (i.val/4))
      (Fin.ofNat 4 i.val)=i := by
  apply Fin.ext
  have hi := i.isLt
  simp [rulingIndex,Fin.val_ofNat] <;> omega

theorem ruling_column {L : Type*} [CommRing L]
    (a : Data L) (quadratic : Bool)
    (g h ch : Fin 2) (r c t u : Fin 4) (k : Fin 7) :
    rulingRow a quadratic (rulingIndex g r c)
      (column h ch k (entryIndex t u)) =
    if h=g ∧ u=c then
      (if ch=0 then
        if k=leftSlot quadratic then rulingM a false quadratic g r t else 0
      else
        if k=rightSlot quadratic then -(rulingM a true quadratic g r t) else 0)
    else 0 := by
  have hg := g.isLt
  have hh := h.isLt
  have hc := ch.isLt
  have hr := r.isLt
  have hcc := c.isLt
  have ht := t.isLt
  have hu := u.isLt
  have hk := k.isLt
  have r0 : (rulingIndex g r c).val/16=g.val := by
    simp [rulingIndex] <;> omega
  have r1 : Fin.ofNat 4 ((rulingIndex g r c).val/4)=r := by
    apply Fin.ext
    simp [rulingIndex,Fin.val_ofNat] <;> omega
  have r2 : Fin.ofNat 4 (rulingIndex g r c).val=c := by
    apply Fin.ext
    simp [rulingIndex,Fin.val_ofNat] <;> omega
  have c0 : (column h ch k (entryIndex t u)).val/224=h.val := by
    simp [column,entryIndex] <;> omega
  have c1 : (column h ch k (entryIndex t u)).val/112%2=ch.val := by
    simp [column,entryIndex] <;> omega
  have c2 : (column h ch k (entryIndex t u)).val/16%7=k.val := by
    simp [column,entryIndex] <;> omega
  have c3 : Fin.ofNat 4 ((column h ch k (entryIndex t u)).val/4)=t := by
    apply Fin.ext
    simp [column,entryIndex,Fin.val_ofNat] <;> omega
  have c4 : Fin.ofNat 4 (column h ch k (entryIndex t u)).val=u := by
    apply Fin.ext
    simp [column,entryIndex,Fin.val_ofNat] <;> omega
  have hg' : Fin.ofNat 2 g.val=g := by
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt hg]
  simp only [rulingRow,r0,r1,r2,c0,c1,c2,c3,c4,hg']
  by_cases he : h=g
  · subst h
    by_cases hj : u=c
    · subst u
      cases quadratic <;> fin_cases ch <;>
        simp [leftSlot,rightSlot,Fin.ext_iff]
    · have hn : c≠u := Ne.symm hj
      simp [hj,hn]
  · have hn : g.val≠h.val := fun e => he (Fin.ext e.symm)
    simp [he,hn]

theorem pack_entry {L : Type*} [CommRing L]
    (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) L)
    (g ch : Fin 2) (k : Fin 7) (t u : Fin 4) :
    pack B (column g ch k (entryIndex t u))=block (B ch k) g t u := by
  simp [pack,grade_column,chart_column,mon_column,entry_column,vec]

/-- Exact contraction of the archived 32-row ruling operator. This
does not assume the weighted ruling equality and does not use a
generic or modular rank hypothesis. -/
theorem ruling_contraction {L : Type*} [CommRing L]
    (a : Data L) (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) L)
    (quadratic : Bool) (g : Fin 2) (r c : Fin 4) :
    (∑ j : Fin 448,pack B j*rulingRow a quadratic (rulingIndex g r c) j)=
      (rulingM a false quadratic g*block (B 0 (leftSlot quadratic)) g) r c-
      (rulingM a true quadratic g*block (B 1 (rightSlot quadratic)) g) r c := by
  calc
    _ = ∑ x : Fin 2 × Fin 2 × Fin 7 × Fin 4 × Fin 4,
          pack B (fullColumnEquiv x)*
            rulingRow a quadratic (rulingIndex g r c) (fullColumnEquiv x) :=
      (Equiv.sum_comp fullColumnEquiv
        (fun j => pack B j*rulingRow a quadratic (rulingIndex g r c) j)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ h : Fin 2,∑ ch : Fin 2,∑ k : Fin 7,∑ t : Fin 4,∑ u : Fin 4,
        pack B (column h ch k (entryIndex t u))*
          rulingRow a quadratic (rulingIndex g r c)
            (column h ch k (entryIndex t u)))=_
      simp_rw [pack_entry,ruling_column]
      rw [Finset.sum_eq_single g]
      · rw [Fin.sum_univ_two]
        simp only [true_and,if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false]
        have hL :
            (∑ k : Fin 7,∑ t : Fin 4,∑ u : Fin 4,
              block (B 0 k) g t u*
              (if u=c then if k=leftSlot quadratic then rulingM a false quadratic g r t else 0
                else 0))=
              (rulingM a false quadratic g*block (B 0 (leftSlot quadratic)) g) r c := by
          rw [Finset.sum_eq_single (leftSlot quadratic)]
          · rw [Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single c]
            · simp [mul_comm]
            · intro u _ hu
              simp [hu]
            · simp
          · intro k _ hk
            simp [hk]
          · simp
        have hR :
            (∑ k : Fin 7,∑ t : Fin 4,∑ u : Fin 4,
              block (B 1 k) g t u*
              (if u=c then if k=rightSlot quadratic then -(rulingM a true quadratic g r t) else 0
                else 0))=
              - (rulingM a true quadratic g*block (B 1 (rightSlot quadratic)) g) r c := by
          rw [Finset.sum_eq_single (rightSlot quadratic)]
          · rw [Matrix.mul_apply,← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single c]
            · simp [mul_comm]
            · intro u _ hu
              simp [hu]
            · simp
          · intro k _ hk
            simp [hk]
          · simp
        rw [hL,hR,sub_eq_add_neg]
      · intro h _ hh
        simp [hh]
      · simp

def actualCoefficients : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) K :=
  Receiving.Agent29FinalRemainder.coefficient base
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot

theorem vector_pack : vector=pack actualCoefficients := by
  rw [vector,Packing.vectors_same]
  simp only [Receiving.Agent32OddInterior.actualVector,actualCoefficients,
    Packing.matrices_same]

theorem actual_ruling_contraction (quadratic : Bool) (i : Fin 32) :
    let g := Fin.ofNat 2 (i.val/16)
    let r := Fin.ofNat 4 (i.val/4)
    let c := Fin.ofNat 4 i.val
    (∑ j : Fin 448,vector j*rulingRow physical quadratic i j)=
      (rulingM physical false quadratic g*
        block (actualCoefficients 0 (leftSlot quadratic)) g) r c-
      (rulingM physical true quadratic g*
        block (actualCoefficients 1 (rightSlot quadratic)) g) r c := by
  dsimp only
  rw [vector_pack]
  conv_lhs => rw [← rulingIndex_decode i]
  exact ruling_contraction _ _ _ _ _ _

end
end Brent.Paper2.Nonlinear.Agent44OddClosure
