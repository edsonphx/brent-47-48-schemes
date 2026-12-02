import Brent.Paper2.Nonlinear.Agent30OddRankElimination
import Brent.Paper2.Nonlinear.Agent32OddInteriorPacking

/-! Exact contraction of the final odd ruling rows. This establishes
the coordinate binding without assuming a physical vanishing or
using specialized rank samples. -/
namespace Brent.Paper2.Nonlinear.Agent42OddDivisibility
open scoped BigOperators
open Agent30OddRankPolynomial
open Receiving.Agent32OddInterior (column columnEquiv unpackBlock)
noncomputable section
variable {R : Type*} [CommRing R]

def rulingIndex (g : Fin 2) (i j : Fin 4) : Fin 32 :=
  ⟨16*g.val+4*i.val+j.val,by
    have hg := g.isLt
    have hi := i.isLt
    have hj := j.isLt
    omega⟩

theorem rulingIndex_decode (r : Fin 32) :
    rulingIndex (Fin.ofNat 2 (r.val/16)) (Fin.ofNat 4 (r.val/4))
      (Fin.ofNat 4 r.val)=r := by
  apply Fin.ext
  have hr := r.isLt
  simp [rulingIndex,Fin.val_ofNat] <;> omega

def leftSlot (q : Bool) : Fin 7 := if q then 2 else 5
def rightSlot (q : Bool) : Fin 7 := if q then 4 else 5

/-- Row-major column decoding. Both monomial choices use the common
c²d pivot; swapping the physical chart does not swap the pivot. -/
theorem ruling_column (a : Data R) (q : Bool)
    (g h ch : Fin 2) (i j t u : Fin 4) (k : Fin 7) :
    rulingRow a q (rulingIndex g i j)
      (column h ch k (Fin.ofNat 16 (4*t.val+u.val))) =
      if g=h ∧ j=u then
        if ch=0 ∧ k=leftSlot q then rulingM a false q g i t
        else if ch=1 ∧ k=rightSlot q then -(rulingM a true q g i t)
        else 0
      else 0 := by
  have hg := g.isLt
  have hh := h.isLt
  have hc := ch.isLt
  have hi := i.isLt
  have hj := j.isLt
  have ht := t.isLt
  have hu := u.isLt
  have hk := k.isLt
  have r0 : (rulingIndex g i j).val/16=g.val := by
    simp [rulingIndex] <;> omega
  have r1 : (Fin.ofNat 4 ((rulingIndex g i j).val/4) : Fin 4)=i := by
    apply Fin.ext
    simp [rulingIndex,Fin.val_ofNat] <;> omega
  have r2 : (Fin.ofNat 4 (rulingIndex g i j).val : Fin 4)=j := by
    apply Fin.ext
    simp [rulingIndex,Fin.val_ofNat] <;> omega
  let x := column h ch k (Fin.ofNat 16 (4*t.val+u.val))
  have c0 : x.val/224=h.val := by
    simp [x,column,Fin.val_ofNat] <;> omega
  have c1 : x.val/112%2=ch.val := by
    simp [x,column,Fin.val_ofNat] <;> omega
  have c2 : x.val/16%7=k.val := by
    simp [x,column,Fin.val_ofNat] <;> omega
  have c3 : (Fin.ofNat 4 (x.val/4) : Fin 4)=t := by
    apply Fin.ext
    simp [x,column,Fin.val_ofNat] <;> omega
  have c4 : (Fin.ofNat 4 x.val : Fin 4)=u := by
    apply Fin.ext
    simp [x,column,Fin.val_ofNat] <;> omega
  change rulingRow a q (rulingIndex g i j) x=_
  simp only [rulingRow,r0,r1,r2,c0,c1,c2,c3,c4]
  have he : (Fin.ofNat 2 g.val : Fin 2)=g := by
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt hg]
  rw [he]
  by_cases hh' : g=h
  · subst h
    by_cases hj' : j=u
    · subst u
      cases q <;> fin_cases ch <;> simp [leftSlot,rightSlot,Fin.ext_iff]
    · simp [hj']
  · have hn : g.val≠h.val := fun hval => hh' (Fin.ext hval)
    simp [hh',hn]

/-- In the final operator a ruling row is precisely one entry of
the difference of the two weighted block products. No off-block
entry, pure coefficient or chart is silently discarded. -/
theorem ruling_contraction (a : Data R) (q : Bool) (w : Fin 448 → R)
    (g : Fin 2) (i j : Fin 4) :
    (∑ r : Fin 448,w r*rulingRow a q (rulingIndex g i j) r)=
      (rulingM a false q g*unpackBlock w g 0 (leftSlot q)-
       rulingM a true q g*unpackBlock w g 1 (rightSlot q)) i j := by
  let e : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun z => Fin.ofNat 16 (4*z.1.val+z.2.val)
      invFun := fun z => (Fin.ofNat 4 (z.val/4),Fin.ofNat 4 z.val)
      left_inv := by
        rintro ⟨t,u⟩
        have ht := t.isLt
        have hu := u.isLt
        apply Prod.ext <;> apply Fin.ext <;>
          simp [Fin.val_ofNat] <;> omega
      right_inv := by
        intro z
        have hz := z.isLt
        apply Fin.ext
        simp [Fin.val_ofNat] <;> omega }
  calc
    _ = ∑ z : Fin 2 × Fin 2 × Fin 7 × Fin 16,
        w (columnEquiv z)*rulingRow a q (rulingIndex g i j) (columnEquiv z) :=
      (Equiv.sum_comp columnEquiv (fun r => w r*rulingRow a q
        (rulingIndex g i j) r)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ h : Fin 2,∑ ch : Fin 2,∑ k : Fin 7,∑ z : Fin 16,
        w (column h ch k z)*rulingRow a q (rulingIndex g i j)
          (column h ch k z))=_
      have he (h ch : Fin 2) (k : Fin 7) :
          (∑ z : Fin 16,w (column h ch k z)*rulingRow a q
            (rulingIndex g i j) (column h ch k z))=
          ∑ t : Fin 4,∑ u : Fin 4,
            w (column h ch k (Fin.ofNat 16 (4*t.val+u.val)))*
            rulingRow a q (rulingIndex g i j)
              (column h ch k (Fin.ofNat 16 (4*t.val+u.val))) := by
        rw [← Fintype.sum_prod_type]
        exact (Equiv.sum_comp e _).symm
      simp_rw [he,ruling_column]
      rw [Finset.sum_eq_single g]
      · rw [Fin.sum_univ_two]
        simp only [eq_self,true_and,show (0 : Fin 2)≠1 by decide,
          show (1 : Fin 2)≠0 by decide,false_and,if_false]
        have hL :
            (∑ k : Fin 7,∑ t : Fin 4,∑ u : Fin 4,
              w (column g 0 k (Fin.ofNat 16 (4*t.val+u.val)))*
                (if j=u then
                  if k=leftSlot q then rulingM a false q g i t else 0
                else 0))=
            (rulingM a false q g*unpackBlock w g 0 (leftSlot q)) i j := by
          rw [Finset.sum_eq_single (leftSlot q)]
          · rw [Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single j]
            · simp [unpackBlock,mul_comm]
            · intro u _ hu
              simp [Ne.symm hu]
            · simp
          · intro k _ hk
            simp [hk]
          · simp
        have hR :
            (∑ k : Fin 7,∑ t : Fin 4,∑ u : Fin 4,
              w (column g 1 k (Fin.ofNat 16 (4*t.val+u.val)))*
                (if j=u then
                  if k=rightSlot q then -(rulingM a true q g i t) else 0
                else 0))=
            -(rulingM a true q g*unpackBlock w g 1 (rightSlot q)) i j := by
          rw [Finset.sum_eq_single (rightSlot q)]
          · rw [Matrix.mul_apply,← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single j]
            · simp [unpackBlock,mul_comm]
            · intro u _ hu
              simp [Ne.symm hu]
            · simp
          · intro k _ hk
            simp [hk]
          · simp
        rw [hL,hR,Matrix.sub_apply,sub_eq_add_neg]
      · intro h _ hh
        simp [Ne.symm hh]
      · simp

theorem ruling_rows_zero (a : Data R) (q : Bool) (w : Fin 448 → R)
    (h : ∀ g : Fin 2,
      rulingM a false q g*unpackBlock w g 0 (leftSlot q)=
        rulingM a true q g*unpackBlock w g 1 (rightSlot q))
    (r : Fin 32) :
    ∑ j : Fin 448,w j*rulingRow a q r j=0 := by
  rw [← rulingIndex_decode r,ruling_contraction,h,sub_self,Matrix.zero_apply]

end
end Brent.Paper2.Nonlinear.Agent42OddDivisibility
