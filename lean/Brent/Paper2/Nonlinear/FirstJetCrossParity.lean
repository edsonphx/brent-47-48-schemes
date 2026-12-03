import Brent.Paper2.Nonlinear.FirstJetCrossData
import Brent.Paper2.Nonlinear.SourceEtaParity
import Mathlib.Tactic.NormNum

/-! The lower source block follows from the upper block by the original
source involution. This identity retains both reference derivatives. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial

open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionPolynomial FirstJetSlots FirstJetCoefficient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem source_flip_twice (p : Base K) : flip (flip p) = p := by
  cases p
  simp [PhysicalSource.flip]

private theorem reflection_VN_flip (p : Base K) : VN (flip p) = VN p := rfl
private theorem reflection_NN_flip (p : Base K) : NN (flip p) = NN p := rfl
private theorem reflection_F_flip (p : Base K) : F (flip p) = F p := rfl
private theorem reflection_lvN_flip (p : Base K) : lvN (flip p) = lvN p := rfl
private theorem graph_cgDen_flip (p : Base K) : cgDen (flip p) = cgDen p := rfl
private theorem graph_entry_flip (p : Base K) (h : Fin 4) :
    graphEntry (flip p) h = graphEntry p h := rfl
private theorem trace_weight_flip (p : Base K) :
    traceWeight (flip p) = traceWeight p := rfl
private theorem trace_M_flip (p : Base K) : traceM (flip p) = traceM p := rfl
private theorem trace_B_flip (p : Base K) : traceB (flip p) = traceB p := rfl
private theorem graph_J_flip (p : Base K) : Jgraph (flip p) = Jgraph p := rfl

theorem baseOf_flip (p : Base K) (g : Fin 2) :
    baseOf (flip p) g = baseOf p (1-g) := by
  fin_cases g <;> simp [baseOf, source_flip_twice]

theorem signOf_complement (g : Fin 2) :
    (signOf (1-g) : K) = -signOf g := by
  fin_cases g <;> norm_num [signOf]

theorem mRed_flip (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    mRed (flip p) h g i j = -mRed p h (1-g) i j := by
  simp only [mRed, baseOf_flip, signOf_complement, neg_mul, neg_neg]

theorem wRed_flip (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    wRed (flip p) h g i j = -wRed p h (1-g) i j := by
  simp only [wRed, baseOf_flip, signOf_complement, neg_mul, neg_neg]

theorem wd_flip (p : Base K) : wd (flip p) = -wd p := by
  simp only [wd, scale_factor, ratioD_flip]
  change (-p.r)*scale0 p*ratioD p = -(p.r*scale0 p*ratioD p)
  ring

theorem tm_flip (p : Base K) : tm (flip p) = tm p := by
  simp only [tm, trace_M_flip]
  change 4*(-p.s)*(-p.r)*(p.z+1)*traceM p =
    4*p.s*p.r*(p.z+1)*traceM p
  ring

theorem tb_flip (p : Base K) : tb (flip p) = tb p := by
  simp only [tb, trace_B_flip]
  change 4*(-p.s)*(-p.r)*(p.z+1)*traceB p =
    4*p.s*p.r*(p.z+1)*traceB p
  ring

theorem Wsum_flip (p : Base K) (h i : Fin 4) :
    Wsum (flip p) h i = Wsum p h i := by
  simp only [Wsum, source_flip_twice, add_comm]

theorem tw_flip (p : Base K) : tw (flip p) = tw p := by
  simp only [tw, trace_weight_flip, reflection_VN_flip, Wsum_flip]

theorem traceN_flip (p : Base K) : traceN (flip p) = traceN p := by
  simp only [traceN, graph_cgDen_flip, tw_flip, wd_flip,
    SourceEtaParity.etaDen_flip, tb_flip]
  change p.A*cgDen p*tw p + (-wd p)*(-EtaDivisionData.etaDen p)*tb p =
    p.A*cgDen p*tw p + wd p*EtaDivisionData.etaDen p*tb p
  ring

theorem etaPart_flip (p : Base K) : etaPart (flip p) = -etaPart p := by
  simp only [etaPart, reflection_NN_flip, graph_J_flip,
    SourceEtaParity.etaNumer_flip, Matrix.mul_neg]

theorem evenClear_flip (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    evenClear (flip p) h g i j = -evenClear p h (1-g) i j := by
  simp only [evenClear, reflection_VN_flip, reflection_lvN_flip,
    tm_flip, graph_cgDen_flip, wRed_flip, wd_flip,
    SourceEtaParity.etaDen_flip, traceN_flip, mRed_flip]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [flip]
  split_ifs <;> ring

theorem oddClear_flip (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    oddClear (flip p) h g i j = -oddClear p h (1-g) i j := by
  simp only [oddClear, reflection_NN_flip, reflection_F_flip,
    reflection_lvN_flip, tm_flip, graph_cgDen_flip, wRed_flip,
    traceN_flip, mRed_flip, wd_flip, etaPart_flip, Matrix.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [flip]
  ring

theorem crossPolynomial_flip (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    crossPolynomial (flip p) h g i j = -crossPolynomial p h (1-g) i j := by
  simp only [crossPolynomial, graph_entry_flip, evenClear_flip, oddClear_flip]
  ring

/-- It suffices to certify the original upper block for every source.
The source involution supplies the other block with no scalar hypothesis. -/
theorem cross_zero_of_upper (h : Fin 2) (i j : Fin 4)
    (upper : ∀ p : Base K, crossPolynomial p h 0 i j = 0)
    (p : Base K) (g : Fin 2) : crossPolynomial p h g i j = 0 := by
  fin_cases g
  · exact upper p
  · have hf := upper (flip p)
    rw [crossPolynomial_flip] at hf
    simpa using hf

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
