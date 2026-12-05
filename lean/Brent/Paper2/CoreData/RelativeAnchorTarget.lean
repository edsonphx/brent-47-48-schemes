import Brent.Paper2.CoreData.Chart
import Brent.Paper2.Spectral.Marked.Bindings
import Brent.Paper2.Graph.RelativeDerivative

/-! Reconstruction of the prescribed absolute target at the five
moduli of the published relative anchor. This is not yet the
deformed receiving pair at ruling parameter u=1. No archived
1024-entry aggregate table or sampled rank-zero identity is used. -/
namespace Brent.Paper2.ActualCore.RelativeAnchorTarget
open scoped BigOperators

def base : Core.Base → Rat := ![3/2,57/4,-2275/5696,3,15]

def values : Fin 59 → Rat :=
  ![0,1,2,-6,141129/22784,-34125/5696,-47043/5696,47043/11392,
    -141129/22784,-2,49/4,57/2,57/4,42859/1424,-2275/5696,
    -111475/22784,2442963/11392,-1,171/4,34125/2848,141129/5696,
    3,-1945125/11392,141129/11392,6915321/45568,-34125/2848,3/2,
    -6682149/11392,423387/22784,6682149/22784,-5835375/45568,-3/2,
    147/4,-5175625/16222208,7328889/11392,77634375/16222208,
    8044353/22784,2275/5696,-2793/16,2793/16,3249/16,42859/2848,
    1945125/5696,47043/5696,-334425/45568,-34125/1424,-8044353/91136,
    2227383/22784,-141129/11392,-2275/2848,34125/1424,2681451/45568,
    -2681451/45568,77634375/32444416,-8044353/45568,57,48735/8,855/2,-49/4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem dictionary_binding (i : Fin 59) :
    MvPolynomial.eval base (poly i)=values i := by
  fin_cases i <;> norm_num [base,poly,values]

def factor (x : Core.FactorSlot) : Rat :=
  values (pair x).1 / values (pair x).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem denominator_nonzero : ∀ x : Core.FactorSlot, values (pair x).2≠0 := by
  rintro ⟨s,m,i⟩
  revert i
  fin_cases s <;> cases m <;> decide +kernel

theorem fraction_binding (x : Core.FactorSlot) :
    MvPolynomial.eval base (num x)=factor x*MvPolynomial.eval base (den x) := by
  rw [num,den,dictionary_binding,dictionary_binding]
  exact (div_mul_cancel₀ _ (denominator_nonzero x)).symm

def target (e : Core.CoreEquation) : Rat :=
  ∑ s : Fin 16, factor (s,.u,e.1)*factor (s,.v,e.2.1)*factor (s,.w,e.2.2)

theorem target_binding (e : Core.CoreEquation) :
    MvPolynomial.eval base (targetNum e)=
      MvPolynomial.eval base (targetDen e)*target e := by
  simp only [targetNum,targetDen,map_sum,map_mul,map_prod,target]
  apply cleared_sum
  intro s
  simp only [termNum,termDen,map_mul]
  rw [fraction_binding,fraction_binding,fraction_binding]
  ring

def aggregate (g : Fin 2) (e : Core.CoreEquation) : Rat :=
  ∑ i : Fin 8, let s := MarkedSpectral.orderedLabel g i
    factor (s,.u,e.1)*factor (s,.v,e.2.1)*factor (s,.w,e.2.2)

theorem pair_total : ∀ e : Core.CoreEquation, aggregate 0 e+aggregate 1 e=target e := by
  intro e
  let v : Fin 16 → Rat := fun s =>
    factor (s,.u,e.1)*factor (s,.v,e.2.1)*factor (s,.w,e.2.2)
  let l : Fin 2 × Fin 8 → Fin 16 := fun x => MarkedSpectral.orderedLabel x.1 x.2
  have hl : Function.Bijective l := by
    constructor
    · rintro ⟨g,i⟩ ⟨h,j⟩ he
      obtain ⟨hg,hi⟩ := MarkedSpectral.label_unique g h i j he
      exact Prod.ext hg hi
    · intro s
      obtain ⟨g,i,he⟩ := MarkedSpectral.label_partition s
      exact ⟨(g,i),he⟩
  let L : Fin 2 × Fin 8 ≃ Fin 16 := Equiv.ofBijective l hl
  have hsum : (∑ x : Fin 2 × Fin 8, v (l x)) = ∑ s : Fin 16, v s :=
    L.sum_comp v
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
  exact hsum

end Brent.Paper2.ActualCore.RelativeAnchorTarget
