import Brent.Paper2.Nonlinear.CrossPolynomialOperatorCore
import Brent.Paper2.Nonlinear.PolynomialRankTransfer
import Brent.Paper2.Nonlinear.CrossCoefficient
import Brent.Paper2.Nonlinear.RankWitnessCubic
import Brent.Paper2.Nonlinear.CrossRulingCubicNonvanishing
import Brent.Paper2.Nonlinear.ActualNumerators

/-! The original archived cross rank transfer and physical binding.
The symbolic operator is independently available in CrossPolynomialOperatorCore. -/
namespace Brent.Paper2.Nonlinear.CrossPolynomialOperator
open scoped BigOperators
open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

def ofWitness (a : CrossRuling.Ref) : Ref F :=
  ⟨a.r,a.u,a.j0,a.j1,a.s,a.b⟩

def witness (o : Fin 2) : Data F :=
  ⟨ofWitness (CrossRuling.leftRef o),ofWitness (CrossRuling.rightRef o),
    CrossRuling.ell o/CrossRuling.A,CrossRuling.mu o/CrossRuling.A⟩

theorem cache_eq {n : Nat} (a : CrossRuling.M n) : CrossRuling.cache a=a := by
  ext i j
  simp [CrossRuling.cache,Array.getD,Fin.isLt]

theorem projector_witness (h j : M F 8) (g : Fin 2) :
    projector h j g=CrossRuling.projector h j g := by
  simp [projector,CrossRuling.projector,cache_eq,block,CrossRuling.block,
    kron,CrossRuling.kron,other,CrossRuling.other]

theorem sample_witness (o g : Fin 2) (i : Fin 20) :
    sample (witness o) g (CrossRuling.points o i).1 (CrossRuling.points o i).2=
      (CrossCoefficient.witness o g).sample i := by
  simp [sample,CrossCoefficient.witness,CrossRuling.sample,cache_eq,
    projector_witness,block,CrossRuling.block,kron,CrossRuling.kron,
    other,CrossRuling.other,witness,ofWitness,H,J,q]

theorem cubic_witness (o : Fin 2) (c d : F) :
    cubic (witness o) c d=RankWitnessCubic.Cross.cubic o c d := rfl

def rowIndex (i : Fin 1008) : Fin 96 :=
  if i.val<960 then Fin.ofNat 96 (i.val%48)
  else Fin.ofNat 96 (48+i.val-960)

def sampleIndex (i : Fin 1008) : Fin 20 :=
  if i.val<960 then Fin.ofNat 20 (i.val/48) else 0

def point (o : Fin 2) (i : Fin 1008) : Fin 2 → F :=
  let t := CrossRuling.points o (sampleIndex i)
  ![t.1,t.2]

theorem witness_row (o g : Fin 2) (i : Fin 1008) (k : Fin 160) :
    row (witness o) g (CrossRuling.points o (sampleIndex i)).1
      (CrossRuling.points o (sampleIndex i)).2 (rowIndex i) k=
        CrossCoefficient.operator (CrossCoefficient.witness o g) i k := by
  have hi := i.isLt
  unfold rowIndex sampleIndex
  by_cases h : i.val<960
  · rw [if_pos h,if_pos h]
    have hm : i.val%48<48 := Nat.mod_lt _ (by decide)
    have he : i.val%48<96 := by omega
    simp only [row,CrossCoefficient.operator,h,if_true,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hm]
    rw [sample_witness]
    congr 1
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_mod]
  · rw [if_neg h,if_neg h]
    have he : 48+i.val-960<96 := by omega
    have hl : ¬48+i.val-960<48 := by omega
    simp only [row,CrossCoefficient.operator,h,if_false,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hl]
    by_cases h' : i.val<976
    · have h'' : 48+i.val-960<64 := by omega
      simp only [h',h'',if_true]
      have ha : 48+i.val-960-48=i.val-960 := by omega
      rw [ha]
      rfl
    · have h'' : ¬48+i.val-960<64 := by omega
      simp only [h',h'',if_false]
      have ha : 48+i.val-960-64=i.val-976 := by omega
      rw [ha]
      rfl

-- At (1,0) the two orders give 48 and 646 modulo 1021.
theorem cubic_nonzero_witness : ∀ o : Fin 2,
    RankWitnessCubic.Cross.cubic o 1 0≠0 :=
  CrossRulingCubicNonvanishing.original_axis_cubic_nonzero

/-- Direct coefficient descent from the actual polynomial row
expressions. The characteristic-zero vector may have arbitrary
coefficients in K, not merely elements regular at the witness. -/
theorem kernel {K : Type*} [Field K]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (a : Data R) (o g : Fin 2) (ha : a.map s=witness o)
    (v : Fin 160 → K)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (polyRow a g i k)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj (polyRow a g)
    (polyCubic a) _ rowIndex (point o) _ _ v hv
  · intro hz
    have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_polyCubic,ha,cubic_witness,map_zero] at he
    exact cubic_nonzero_witness o he
  · intro i
    unfold point
    rw [eval_polyCubic,ha,cubic_witness]
    exact (RankWitnessCubic.Cross.all_points o (sampleIndex i)).1
  · intro w hw
    have hM : (CrossRuling.operator o g).mulVec w=0 := by
      funext i
      have he := hw i
      simp only [point,eval_polyRow,ha,witness_row,
        CrossCoefficient.witness_operator] at he
      exact he
    apply Closure.mulVec_zero_of_unit_det (CrossRuling.minor o g)
      (Ne.isUnit (CrossRuling.minor_nonzero o g)) w
    funext i
    exact congrFun hM (CrossRuling.selected i)

/-- The characteristic-zero reference data, with the exact definitions
already used in the physical source and the numerator proof. -/
noncomputable def physicalRef {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l : K) : Ref K :=
  ⟨PhysicalReference.refR b l,PhysicalReference.refU b l,
    PhysicalReference.refJ0 b l,PhysicalReference.refJ1 b l,
    PhysicalReference.refS b l,PhysicalReference.refB b l⟩

noncomputable def physicalData {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l m : K) : Data K :=
  ⟨physicalRef b l,physicalRef b m,l/b.physical.A,m/b.physical.A⟩

end Brent.Paper2.Nonlinear.CrossPolynomialOperator
