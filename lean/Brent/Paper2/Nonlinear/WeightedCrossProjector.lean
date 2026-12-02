import Brent.Paper2.Nonlinear.WeightedSpectralQuartic
import Brent.Paper2.Nonlinear.ActualSpectralReferenceDet

/-! The weighted characteristic-coefficient gate acts on the
actual 16-component projector row without dividing by a scalar in
the receiving coordinate ring. -/
namespace Brent.Paper2.Nonlinear.WeightedCrossProjector
open scoped BigOperators
open CrossPolynomialOperator CrossProjectorBinding
open WeightedSpectralQuartic (weighted_quartic weighted_dd weight Pair)
variable {R : Type*} [CommRing R]

theorem projector_weighted (h j : M R 8) (g : Fin 2)
    (e x : M R 4) (w : R)
    (hc : w • quartic (block (h*j) g) (block (h*j) (other g))=0)
    (he : e*block j (other g)=
      block (h*j) g*x-x*block (h*j) (other g)) :
    w • (projector h j g).mulVec (vec e)=0 := by
  let a := block (h*j) g
  let b := block (h*j) (other g)
  have hstep (m n : Nat) (z : M R 4) :
      ((kron a 1)^m*(kron 1 b.transpose)^n).mulVec (vec z)=
        vec (a^m*z*b^n) := by
    rw [← Matrix.mulVec_mulVec,right_pow_action,left_pow_action,mul_assoc]
  have hsum {ι : Type*} [Fintype ι] (f : ι → M R 16)
      (z : Fin 16 → R) :
      (∑ i,f i).mulVec z=∑ i,(f i).mulVec z := by
    classical
    exact Matrix.sum_mulVec Finset.univ f z
  unfold projector
  rw [← Matrix.mulVec_mulVec,right_action,he]
  change w • (((∑ i : Fin 4,(kron a 1)^i.val*(kron 1 b.transpose)^(3-i.val))+
    ∑ k : Fin 3,SmallDet.coeff a (k.val+1) •
      (∑ i : Fin 3,if i.val≤k.val then
        (kron a 1)^i.val*(kron 1 b.transpose)^(k.val-i.val) else 0))).mulVec
      (vec (a*x-x*b))=0
  rw [Matrix.add_mulVec,hsum,hsum]
  simp only [Matrix.smul_mulVec,hsum]
  simp_rw [hstep]
  have hz := congrArg vec (weighted_dd a b x w hc)
  simpa [dd,Fin.sum_univ_succ,hstep,vec_smul,vec_add,vec_zero] using hz

theorem cross_weighted (h j n : M R 8) (g : Fin 2) (w : R)
    (hh : Even8 h) (hj : Even8 j)
    (hc : w • quartic (block (h*j) g) (block (h*j) (other g))=0) :
    w • (projector h j g).mulVec
      (vec (offBlock (CommutatorIdentities.cross h j n) g))=0 := by
  apply projector_weighted h j g _ (offBlock (n*j) g) w hc
  have he := congrArg (fun M : M R 8 => offBlock M g)
    (CommutatorIdentities.cross_normalized h j n)
  unfold offBlock CommutatorIdentities.bracket at he
  rw [blockAt8_right _ _ hj,blockAt8_sub,
    blockAt8_left _ _ (even8_mul hh hj),
    blockAt8_right _ _ (even8_mul hh hj)] at he
  exact he

theorem block_scalar (A B : M R 8) (q : R) (ha : Even8 A)
    (h : A*B=q • (1 : M R 8)) (g : Fin 2) :
    block A g*block B g=q • (1 : M R 4) := by
  have e := congrArg (fun Z : M R 8 => blockAt8 Z g g) h
  rw [blockAt8_left A B ha g g,blockAt8_smul] at e
  have h1 : blockAt8 (1 : M R 8) g g=1 := by
    ext i j
    fin_cases g <;> fin_cases i <;> fin_cases j <;>
      norm_num [blockAt8,Matrix.one_apply,Fin.ofNat]
  rw [h1] at e
  exact e

structure PhysicalPair (H B J I : M R 8) (q r : R) : Prop where
  evenH : Even8 H
  evenB : Even8 B
  evenJ : Even8 J
  evenI : Even8 I
  HJ : H*J=q • (1 : M R 8)
  JH : J*H=q • (1 : M R 8)
  BI : B*I=r • (1 : M R 8)
  IB : I*B=r • (1 : M R 8)
  detH : (block H 0).det=(block H 1).det
  detB : (block B 0).det=(block B 1).det
  detDifference : (block H 0-block B 0).det=(block H 1-block B 1).det
  trace : Matrix.trace (block (B*J) 0)=Matrix.trace (block (B*J) 1)
  reverseTrace : Matrix.trace (block (H*I) 0)=Matrix.trace (block (H*I) 1)

theorem pair_swapped {H B J I : M R 8} {q r : R}
    (h : PhysicalPair H B J I q r) : PhysicalPair B H I J r q := by
  refine ⟨h.evenB,h.evenH,h.evenI,h.evenJ,h.BI,h.IB,h.HJ,h.JH,
    h.detB,h.detH,?_,h.reverseTrace,h.trace⟩
  rw [show block B 0-block H 0= -(block H 0-block B 0) by abel,
    show block B 1-block H 1= -(block H 1-block B 1) by abel,
    Matrix.det_neg,Matrix.det_neg,h.detDifference]

theorem block_pair {H B J I : M R 8} {q r : R}
    (h : PhysicalPair H B J I q r) :
    Pair (block H 0) (block H 1) (block B 0) (block B 1)
      (block J 0) (block J 1) (block I 0) (block I 1) q r := by
  refine ⟨block_scalar H J q h.evenH h.HJ 0,
    block_scalar H J q h.evenH h.HJ 1,
    block_scalar J H q h.evenJ h.JH 0,
    block_scalar J H q h.evenJ h.JH 1,
    block_scalar B I r h.evenB h.BI 0,
    block_scalar B I r h.evenB h.BI 1,
    h.detH,h.detB,h.detDifference,?_,?_⟩
  · have e := h.trace
    change Matrix.trace (blockAt8 (B*J) 0 0)=Matrix.trace (blockAt8 (B*J) 1 1) at e
    rw [blockAt8_left B J h.evenB,blockAt8_left B J h.evenB] at e
    exact e
  · have e := h.reverseTrace
    change Matrix.trace (blockAt8 (H*I) 0 0)=Matrix.trace (blockAt8 (H*I) 1 1) at e
    rw [blockAt8_left H I h.evenH,blockAt8_left H I h.evenH] at e
    exact e

theorem pair_weighted_quartic {H B J I : M R 8} {q r : R}
    (h : PhysicalPair H B J I q r) (g : Fin 2) :
    weight q r • quartic (block (B*J) g) (block (B*J) (other g))=0 := by
  have e (t : Fin 2) : block (B*J) t=block B t*block J t :=
    blockAt8_left B J h.evenB t t
  obtain ⟨h0,h1,h2,h3⟩ := WeightedSpectralQuartic.weighted_coefficients
    _ _ _ _ _ _ _ _ q r (block_pair h)
  fin_cases g
  · rw [show other (0 : Fin 2)=1 by decide,e 0,e 1]
    exact weighted_quartic _ _ _ h0 h1 h2 (by rw [h3,sub_self,mul_zero])
  · rw [show other (1 : Fin 2)=0 by decide,e 0,e 1]
    exact weighted_quartic _ _ _
      (by linear_combination -h0) (by linear_combination -h1)
      (by linear_combination -h2) (by rw [h3,sub_self,mul_zero])

/-- Common weight for both charts, so the existing rank row
indexing needs no modification. -/
def commonWeight (q r : R) : R := q^6*r^6

theorem both_weighted_projectors {H B J I : M R 8} {q r : R}
    (h : PhysicalPair H B J I q r) (g : Fin 2) (N : M R 8) :
    commonWeight q r • (projector B J g).mulVec
      (vec (offBlock (CommutatorIdentities.cross B J N) g))=0 ∧
    commonWeight q r • (projector H I g).mulVec
      (vec (offBlock (CommutatorIdentities.cross H I N) g))=0 := by
  have hl := cross_weighted B J N g (weight q r) h.evenB h.evenJ
    (pair_weighted_quartic h g)
  have hm := cross_weighted H I N g (weight r q) h.evenH h.evenI
    (pair_weighted_quartic (pair_swapped h) g)
  constructor
  · have he := congrArg (fun v : Fin 16 → R => r^5 • v) hl
    simpa only [smul_smul,smul_zero,show r^5*weight q r=commonWeight q r by
      unfold weight commonWeight; ring] using he
  · have he := congrArg (fun v : Fin 16 → R => q^5 • v) hm
    simpa only [smul_smul,smul_zero,show q^5*weight r q=commonWeight q r by
      unfold weight commonWeight; ring] using he

end Brent.Paper2.Nonlinear.WeightedCrossProjector
