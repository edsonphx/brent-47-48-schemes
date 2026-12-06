import Brent.Paper2.Geometry.AbsoluteTotalRegular

/-! Undo the common diagonal gauge, then apply the three original
mode frames to the full sixteen-term parity tensor. All calculations
are multilinear matrix identities; the existing scalar certificates
are reused without expanding the archived rational section again. -/
namespace Brent.Paper2.Geometry.AbsoluteRawTotal
open scoped BigOperators
open Nonlinear Residual
open RelativeFrame RelativeTransport AbsoluteRawDescent
open OriginalFrames
noncomputable section

variable {E : Type*} [Field E] [CharZero E] [DecidableEq E]

def outer (a b c : Fin 8 → E) : Full (R:=E) :=
  fun k j => a k*b (colPair j).1*c (colPair j).2

def act (F : Matrix (Fin 8) (Fin 8) E) (a : Fin 8 → E) : Fin 8 → E :=
  fun k => ∑ i : Fin 8,F k i*a i

theorem outer_left (F : Matrix (Fin 8) (Fin 8) E)
    (a b c : Fin 8 → E) :
    F*outer a b c=outer (act F a) b c := by
  ext k j
  simp only [Matrix.mul_apply,outer,act,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem outer_right (v : Moduli E) (a b c : Fin 8 → E) :
    outer a b c*rightFrame v=outer a (act (frame1 v) b) (act (frame2 v) c) := by
  ext k j
  calc
    _ = ∑ p : Fin 8 × Fin 8,
        (a k*b p.1*c p.2)*
          (frame1 v (colPair j).1 p.1*frame2 v (colPair j).2 p.2) := by
      rw [Matrix.mul_apply]
      apply Fintype.sum_equiv columnEquiv
      intro l
      rfl
    _ = a k*(∑ i : Fin 8,frame1 v (colPair j).1 i*b i)*
          (∑ l : Fin 8,frame2 v (colPair j).2 l*c l) := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i : Fin 8, (a k*(frame1 v (colPair j).1 i*b i))*
              (∑ l : Fin 8,frame2 v (colPair j).2 l*c l) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]
    _ = _ := rfl

def parityFlat (v : Moduli E) : Full (R:=E) :=
  ∑ g : Fin 2,∑ s : Fin 8,outer (parityFactor v g s 0)
    (parityFactor v g s 1) (parityFactor v g s 2)

theorem parityFlat_entry (v : Moduli E) (k : Fin 8) (j : Fin 64) :
    parityFlat v k j=
      if k.val<4 then pencil v 0 (Fin.ofNat 4 k.val) (colPair j).1 (colPair j).2
      else pencil v 1 (Fin.ofNat 4 k.val) (colPair j).1 (colPair j).2 := by
  fin_cases k <;>
    simp [parityFlat,outer,parityFactor,pencil,Matrix.sum_apply,Fin.sum_univ_two,Fin.ofNat]

theorem gaugeG_nonzero (A T s r c : E) (u : OriginalTotal.GaugeOpen A T s r c)
    (i : Fin 8) : OriginalTotal.diagonalG A T s r i≠0 := by
  fin_cases i <;> simp [OriginalTotal.diagonalG,Fin.ofNat,u.A1,u.T,u.sr]

theorem gaugeC_nonzero (A T s r c : E) (u : OriginalTotal.GaugeOpen A T s r c)
    (i : Fin 8) : OriginalTotal.diagonalC c i≠0 := by
  unfold OriginalTotal.diagonalC
  split <;> simp [u.c]

theorem cancel_weight (A T s r c : E) (u : OriginalTotal.GaugeOpen A T s r c)
    (i j : Fin 8) (x : E) :
    (OriginalTotal.diagonalG A T s r i*x/
      (OriginalTotal.diagonalG A T s r j*OriginalTotal.diagonalC c j)*
      OriginalTotal.sign i*OriginalTotal.sign j)*
      weight A T s r c (pairCol (i,j))=x := by
  rw [weight_pair]
  unfold leftScale rightScale OriginalTotal.sign
  by_cases hi : i.val<6 <;> by_cases hj : j.val<6 <;>
    simp only [hi,hj,if_true,if_false] <;>
    field_simp [gaugeG_nonzero A T s r c u i,gaugeG_nonzero A T s r c u j,
      gaugeC_nonzero A T s r c u j] <;> ring

/-- Exact common-gauge cancellation on the entire flattened tensor. -/
theorem ungauge_total (b : Receiving.GraphBase E)
    (u : OriginalTotal.GaugeOpen b.A b.T b.s b.r b.c) :
    ungauge b.A b.T b.s b.r b.c (stack (upperTensor b) (lowerTensor b))=
      parityFlat (graphModuli b.A b.T b.s b.r b.c) := by
  ext k j
  rw [← pairCol_colPair j]
  rcases colPair j with ⟨i,l⟩
  have hu (h : Fin 4) : upperTensor b h (pairCol (i,l))=
      OriginalTotal.upper b.physical h i l := by
    change OriginalTotal.upper b.physical h
      (colPair (pairCol (i,l))).1 (colPair (pairCol (i,l))).2=_
    rw [colPair_pairCol]
  have hl (h : Fin 4) : lowerTensor b h (pairCol (i,l))=
      OriginalTotal.lower b.A b.T b.c h i l := by
    change OriginalTotal.lower b.A b.T b.c h
      (colPair (pairCol (i,l))).1 (colPair (pairCol (i,l))).2=_
    rw [colPair_pairCol]
  rw [ungauge_entry,parityFlat_entry,colPair_pairCol]
  by_cases hk : k.val<4
  · simp only [stack,hk,if_true,hu]
    rw [← OriginalTotal.upper_binding b.A b.T b.s b.r b.c
      b.z b.physical.w u (Fin.ofNat 4 k.val) i l]
    exact cancel_weight b.A b.T b.s b.r b.c u i l _
  · simp only [stack,hk,if_false,hl]
    rw [← OriginalTotal.lower_binding b.A b.T b.s b.r b.c u
      (Fin.ofNat 4 k.val) i l]
    exact cancel_weight b.A b.T b.s b.r b.c u i l _

theorem raw_add (A T s r c : E) (U V : Full (R:=E)) :
    raw A T s r c (U+V)=raw A T s r c U+raw A T s r c V := by
  simp only [raw,ungauge,Matrix.add_mul,Matrix.mul_add]

/-- The original three mode frames act on the sixteen parity terms,
using the same ordering and labels as the section certificate. -/
theorem raw_total_entry (b : Receiving.GraphBase E)
    (u : OriginalTotal.GaugeOpen b.A b.T b.s b.r b.c)
    (k i j : Fin 8) :
    raw b.A b.T b.s b.r b.c (stack (upperTensor b) (lowerTensor b))
      k (pairCol (i,j))=
      ∑ g : Fin 2,∑ s : Fin 8,
        orderedFactor (graphModuli b.A b.T b.s b.r b.c) g s 0 k*
        orderedFactor (graphModuli b.A b.T b.s b.r b.c) g s 1 i*
        orderedFactor (graphModuli b.A b.T b.s b.r b.c) g s 2 j := by
  let v := graphModuli b.A b.T b.s b.r b.c
  rw [raw,ungauge_total b u]
  change (frame0 v*parityFlat v*rightFrame v) k (pairCol (i,j))=_
  simp only [parityFlat,Finset.mul_sum,Finset.sum_mul,outer_left,outer_right,
    Matrix.sum_apply,outer,colPair_pairCol] <;> rfl

end
end Brent.Paper2.Geometry.AbsoluteRawTotal
