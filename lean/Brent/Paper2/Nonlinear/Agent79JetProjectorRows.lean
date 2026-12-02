import Brent.Paper2.Nonlinear.Agent79JetProjectorMoving
import Brent.Paper2.Nonlinear.Agent59JetSpectralDerivative
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryOperator

/-! Bind the two actual differentiated spectral projectors to the
original 160-column coefficient vector and row numbers 16--47.
The product rule is supplied by Agent59JetSpectral's derivative
theorem; only the original graph coefficient zeros and the exact
degree-two residual condition are needed to identify the derivative. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent79JetProjector
open PhysicalSource Agent26CrossBoundary Agent59JetSpectral
open CrossPolynomialOperator CrossProjectorBinding
open PhysicalReference (refR rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def spectralIndex (s : Fin 2) (i : Fin 16) : Fin 96 :=
  ⟨16+16*s.val+i.val,by have hs := s.isLt; have hi := i.isLt; omega⟩

def monVector (a : Fin 5 → Fin 16 → K) (c d : K) : Fin 16 → K :=
  fun i => ∑ k : Fin 5,CrossCoefficient.mon c d k*a k i

theorem matrix_monomial_sum (A : Matrix (Fin 16) (Fin 16) K)
    (a : Fin 5 → Fin 16 → K) (c d : K) (i : Fin 16) :
    (∑ k : Fin 5,∑ j : Fin 16,
      (CrossCoefficient.mon c d k*A i j)*a k j)=
      (A.mulVec (monVector a c d)) i := by
  rw [Finset.sum_comm]
  change (∑ j : Fin 16,∑ k : Fin 5,
      (CrossCoefficient.mon c d k*A i j)*a k j)=
    ∑ j : Fin 16,A i j*(∑ k : Fin 5,CrossCoefficient.mon c d k*a k j)
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem spectral_row_action (a : Data K) (g s : Fin 2) (c d : K)
    (v : Fin 2 → Fin 5 → Fin 16 → K) (i : Fin 16) :
    (∑ j : Fin 160,row a g c d (spectralIndex s i) j*packBoundary v j)=
      ((if s=0 then (sample a g c d).P else (sample a g c d).Q).mulVec
        (monVector (v s) c d)) i := by
  rw [pack_sum]
  have hi : (spectralIndex s i).val<48 := by
    change 16+16*s.val+i.val<48
    have hs := s.isLt
    have ht := i.isLt
    omega
  have hty : (Fin.ofNat 48 (spectralIndex s i).val).val/16=1+s.val := by
    change ((16+16*s.val+i.val)%48)/16=1+s.val
    have hs := s.isLt
    have ht := i.isLt
    omega
  have ht : Fin.ofNat 16 (Fin.ofNat 48 (spectralIndex s i).val).val=i := by
    apply Fin.ext
    change ((16+16*s.val+i.val)%48)%16=i.val
    have hs := s.isLt
    have hI := i.isLt
    omega
  have he (r : Fin 2) (k : Fin 5) (j : Fin 16) :
      Fin.ofNat 16 (column r k j).val=j := by
    apply Fin.ext
    exact column_entry r k j
  simp only [row,hi,if_true,CrossCoefficient.pointRow,hty,ht,column_ch,
    column_mon,he,pack_column]
  fin_cases s
  · simp [Fin.sum_univ_two]
    exact matrix_monomial_sum _ _ _ _ _
  · simp [Fin.sum_univ_two]
    exact matrix_monomial_sum _ _ _ _ _

/-- This is the exact archived row-major off-block entry. -/
theorem vector_entry (b : GraphBase K) (p l m : K) (h s g : Fin 2)
    (c d : DualNumber K) (i : Fin 16) :
    vec (offBlock (reducedMatrix b p l m h s c d) g) i=
      CubicReduction.eval (movingReduced b p l m h s
        (Fin.ofNat 8 (4*g.val+i.val/4))
        (Fin.ofNat 8 (4*(other g).val+i.val%4))) c d := by
  fin_cases g <;> fin_cases i <;> rfl

theorem vector_jet (b : GraphBase K) (p l m : K) (h s g : Fin 2)
    (c d : DualNumber K)
    (hGraph : ∀ i j,
      let n := movingReduced b p l m h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0)
    (hDegree : ∀ i j,
      let n := movingReduced b p l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (i : Fin 16) :
    (vec (offBlock (reducedMatrix b p l m h s c d) g) i).fst=0 ∧
    (vec (offBlock (reducedMatrix b p l m h s c d) g) i).snd=
      monVector (derivativeEntries b p l m h g s) c.fst d.fst i := by
  rw [vector_entry]
  let x := Fin.ofNat 8 (4*g.val+i.val/4)
  let y := Fin.ofNat 8 (4*(other g).val+i.val%4)
  let n := movingReduced b p l m h s x y
  obtain ⟨hc,hd,hcc,hcd,hdd⟩ := hGraph x y
  obtain ⟨h3,h21,h12,h03⟩ := hDegree x y
  change (CubicReduction.eval n c d).fst=0 ∧
    (CubicReduction.eval n c d).snd=_
  constructor
  · change jetFst (CubicReduction.eval n c d)=0
    simp [CubicReduction.eval,map_add,map_mul,map_pow,hc,hd,hcc,hcd,hdd,
      h3,h21,h12,h03]
  · exact derivative_eval n c d hc hd hcc hcd hdd ⟨h3,h21,h12,h03⟩

/-- Actual two-projector derivative equations. The derivative of the
weight and the derivative of the projector are charged by
actual_interior_derivative, where their terms vanish by the supplied
constant coefficients, not by assuming the projectors are fixed. -/
theorem spectral_derivative_rows {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (h g : Fin 2) (c d : DualNumber K)
    (hz : CubicReduction.eval (movingCubic b (rulingRatio b) l m) c d=0)
    (hGraph : ∀ s i j,
      let n := movingReduced b (rulingRatio b) l m h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0)
    (hDegree : ∀ s i j,
      let n := movingReduced b (rulingRatio b) l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (s : Fin 2) (i : Fin 16) :
    let a := physicalData b l m
    let w := WeightedCrossProjector.commonWeight (q a.left c.fst) (q a.right d.fst)
    w*(∑ j : Fin 160,row a g c.fst d.fst (spectralIndex s i) j*
      actualDerivativeVector b (rulingRatio b) l m h g j)=0 := by
  dsimp only
  let p := rulingRatio b
  have hJ (t : Fin 2) (k : Fin 16) :=
    vector_jet b p l m h t g c d (hGraph t) (hDegree t) k
  have hv (t : Fin 2) :
      ∀ k, (vec (offBlock (reducedMatrix b p l m h t c d) g) k).fst=0 :=
    fun k => (hJ t k).1
  have hvec (t : Fin 2) :
      (fun k => (vec (offBlock (reducedMatrix b p l m h t c d) g) k).snd)=
        monVector (derivativeEntries b p l m h g t) c.fst d.fst :=
    funext (fun k => (hJ t k).2)
  have hswap := actual_swap_rows b o.graph.physical
    (CubicBalance.donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.donor hR hO
    p l m o.refL o.refR o.gramL o.gramR h g c d hz
  have hspec := actual_projectors o hR hO hs hp h g c d hz
  have hd := actual_interior_derivative b p l m h g c d
    (hv 0) (hv 1) hswap hspec
  dsimp only at hd
  rw [hvec 0,hvec 1] at hd
  unfold actualDerivativeVector
  rw [spectral_row_action]
  fin_cases s
  · have he := congrFun hd.2.1 i
    simpa [smul_eq_mul] using he
  · have he := congrFun hd.2.2 i
    simpa [smul_eq_mul] using he

end
end Brent.Paper2.Nonlinear.Receiving.Agent79JetProjector
