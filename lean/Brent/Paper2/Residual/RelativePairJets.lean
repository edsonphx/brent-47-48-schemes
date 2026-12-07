import Brent.Paper2.Residual.RationalAnchorSliceBinding
import Brent.Paper2.Residual.RationalAnchorPowerJets
import Brent.Paper2.Archive.Ambient.SeriesJets
import Brent.Formal.FormalInverse
import Mathlib.Tactic.FinCases

/-! The polynomial relative pair chart at the actual u=1 anchor.
Each aggregate has 32 reference entries, 32 generator entries and
24 retained slice coefficients. The 176 variables are independent;
the reference/generator slices are not fitted after evaluation. -/
namespace Brent.Paper2.Residual.RelativePairChart
open scoped BigOperators
open RationalAnchor (I M parity retained)
open Spectral.TransferJacobian (row col elementary)
open MvPowerSeries
open Brent.Formal
open Archive.AmbientChart.SeriesJets

variable {R : Type*} [CommRing R]
abbrev Mat (R : Type*) := Matrix I I R

def index (g : Fin 2) (j : Fin 88) : Fin 176 :=
  ⟨88*g.val+j.val,by have := g.isLt; have := j.isLt; omega⟩

def ref (f : Rat →+* R) (x : Fin 176 → R) (g : Fin 2) : Mat R :=
  (RationalAnchor.ref g).map f+
    ∑ j : Fin 32,x (index g ⟨j.val,by omega⟩) • elementary 0 j

def gen (f : Rat →+* R) (x : Fin 176 → R) (g : Fin 2) : Mat R :=
  (RationalAnchor.gen g).map f+
    ∑ j : Fin 32,x (index g ⟨32+j.val,by omega⟩) • elementary 1 j

def weight (f : Rat →+* R) (x : Fin 176 → R)
    (g : Fin 2) (k : I) (l : Fin 4) : R :=
  f (RationalAnchor.coefficients g k l)+
    ∑ j : Fin 6, if retained j=k then
      x (index g ⟨64+4*j.val+l.val,by
        have := j.isLt; have := l.isLt; omega⟩) else 0

def pair (f : Rat →+* R) (x : Fin 176 → R)
    (g : Fin 2) (k : I) : Mat R :=
  ∑ l : Fin 4,weight f x g k l •
    (gen f x g^(2*l.val+parity k)*ref f x g)

def packedTotal (f : Rat →+* R) (x : Fin 176 → R)
    (i : Fin 256) : R :=
  let k := Fin.ofNat 8 (i.val/32)
  let j := Fin.ofNat 32 i.val
  (pair f x 0 k+pair f x 1 k) (row j) (col (parity k) j)

section Functorial
variable {S : Type*} [CommRing S]
theorem map_ref (f : Rat →+* R) (h : R →+* S)
    (x : Fin 176 → R) (g : Fin 2) :
    (ref f x g).map h=ref (h.comp f) (h ∘ x) g := by
  ext i j
  simp [ref,elementary,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,apply_ite]

theorem map_gen (f : Rat →+* R) (h : R →+* S)
    (x : Fin 176 → R) (g : Fin 2) :
    (gen f x g).map h=gen (h.comp f) (h ∘ x) g := by
  ext i j
  simp [gen,elementary,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,apply_ite]

theorem map_weight (f : Rat →+* R) (h : R →+* S)
    (x : Fin 176 → R) (g : Fin 2) (k : I) (l : Fin 4) :
    h (weight f x g k l)=weight (h.comp f) (h ∘ x) g k l := by
  simp [weight,map_sum,apply_ite]

theorem map_pair (f : Rat →+* R) (h : R →+* S)
    (x : Fin 176 → R) (g : Fin 2) (k : I) :
    (pair f x g k).map h=pair (h.comp f) (h ∘ x) g k := by
  have hp (l : Fin 4) :
      ((gen f x g^(2*l.val+parity k)*ref f x g)).map h=
        gen (h.comp f) (h ∘ x) g^(2*l.val+parity k)*
          ref (h.comp f) (h ∘ x) g := by
    rw [Matrix.map_mul,Matrix.map_pow,map_gen,map_ref]
  ext i j
  simp only [pair,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,map_sum,map_mul,map_weight]
  apply Finset.sum_congr rfl
  intro l hl
  rw [← Matrix.map_apply,hp]

theorem map_total (f : Rat →+* R) (h : R →+* S)
    (x : Fin 176 → R) (i : Fin 256) :
    h (packedTotal f x i)=packedTotal (h.comp f) (h ∘ x) i := by
  simp only [packedTotal,Matrix.add_apply,map_add]
  rw [← Matrix.map_apply,← Matrix.map_apply,map_pair,map_pair]

end Functorial

theorem ref_zero (g : Fin 2) : ref (RingHom.id Rat) 0 g=RationalAnchor.ref g := by
  simp [ref]
theorem gen_zero (g : Fin 2) : gen (RingHom.id Rat) 0 g=RationalAnchor.gen g := by
  simp [gen]
theorem weight_zero (g : Fin 2) (k : I) (l : Fin 4) :
    weight (RingHom.id Rat) 0 g k l=RationalAnchor.coefficients g k l := by
  simp [weight]

theorem pair_zero (g : Fin 2) (k : I) :
    pair (RingHom.id Rat) 0 g k=RationalAnchor.T g k := by
  simp only [pair,ref_zero,gen_zero,weight_zero]
  have h := Matrix.ext (RationalAnchor.basis_binding g k)
  simpa [RationalAnchor.fromBasis,RationalAnchor.basis,
    Nonlinear.Receiving.cache_eq,Fin.ofNat,Nat.mod_eq_of_lt,
    show parity k<2 by fin_cases k <;> decide] using h

/-- Direct dual-number evaluation of the exact polynomial chart.
The 172-square derivative is bound to the rational certificate. -/
def dual (j : Fin 176) : Fin 176 → DualNumber Rat :=
  fun l => ⟨0,if j=l then 1 else 0⟩


/-- Only the four retained coordinates of the original zero slice occur in
its coefficients. No reference or generator derivative is evaluated here. -/
theorem initial_weight (f : Rat →+* R) (x : Fin 176 → R) (l : Fin 4) :
    weight f x 0 0 l=x (index 0 ⟨64+l.val,by have := l.isLt; omega⟩) := by
  have hr : ∀ j : Fin 6, retained j=(0 : I) ↔ j=0 := by decide
  simp [weight,RationalAnchor.initial_coefficients_zero,hr]

theorem initial_slice_zero (f : Rat →+* R) (x : Fin 176 → R)
    (hx : ∀ l : Fin 4, x (index 0 ⟨64+l.val,by have := l.isLt; omega⟩)=0) :
    pair f x 0 0=0 := by
  simp only [pair,initial_weight,hx,zero_smul,Finset.sum_const_zero]

/-- Every other coordinate leaves the original receiver's zero slice
identically zero in the dual-number ring. -/
theorem initial_dual_slice_zero (p : Fin 176)
    (hp : p.val<64 ∨ 68≤p.val) :
    pair (Brent.Jets.constant Rat) (dual p) 0 0=0 := by
  apply initial_slice_zero
  intro l
  have hn : p≠index 0 ⟨64+l.val,by have := l.isLt; omega⟩ := by
    intro he
    have hv := congrArg Fin.val he
    change p.val=88*0+(64+l.val) at hv
    have := l.isLt
    rcases hp with hp|hp <;> omega
  apply TrivSqZeroExt.ext <;> simp [dual,hn]

/-! Exact first jets of the unchanged affine reference, generator and
retained-coefficient coordinates. The finite selector proofs use only
coordinate indices; all original rational matrices remain abstract. -/

private def refDirection (p : Fin 176) (g : Fin 2) : M :=
  ∑ j : Fin 32, (if p=index g ⟨j.val,by omega⟩ then (1 : Rat) else 0) •
    elementary 0 j

private def genDirection (p : Fin 176) (g : Fin 2) : M :=
  ∑ j : Fin 32, (if p=index g ⟨32+j.val,by have := j.isLt; omega⟩
    then (1 : Rat) else 0) • elementary 1 j

private def weightDirection (p : Fin 176) (g : Fin 2) (k : I) (l : Fin 4) : Rat :=
  ∑ j : Fin 6, if retained j=k then
    if p=index g ⟨64+4*j.val+l.val,by
      have := j.isLt; have := l.isLt; omega⟩ then 1 else 0
    else 0

private theorem ref_dual_components (p : Fin 176) (g : Fin 2) :
    Matrix.dualNumberEquiv (ref (Brent.Jets.constant Rat) (dual p) g)=
      (⟨RationalAnchor.ref g,refDirection p g⟩ : DualNumber M) := by
  apply TrivSqZeroExt.ext
  · apply Matrix.ext
    intro i j
    change (ref (Brent.Jets.constant Rat) (dual p) g i j).fst=
      RationalAnchor.ref g i j
    simp [ref,Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,apply_ite,Brent.Jets.constant,
      dual,elementary,TrivSqZeroExt.fst_sum]
  · apply Matrix.ext
    intro i j
    change (ref (Brent.Jets.constant Rat) (dual p) g i j).snd=
      refDirection p g i j
    simp [ref,refDirection,Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,apply_ite,Brent.Jets.constant,
      dual,elementary,TrivSqZeroExt.snd_sum]

private theorem gen_dual_components (p : Fin 176) (g : Fin 2) :
    Matrix.dualNumberEquiv (gen (Brent.Jets.constant Rat) (dual p) g)=
      (⟨RationalAnchor.gen g,genDirection p g⟩ : DualNumber M) := by
  apply TrivSqZeroExt.ext
  · apply Matrix.ext
    intro i j
    change (gen (Brent.Jets.constant Rat) (dual p) g i j).fst=
      RationalAnchor.gen g i j
    simp [gen,Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,apply_ite,Brent.Jets.constant,
      dual,elementary,TrivSqZeroExt.fst_sum]
  · apply Matrix.ext
    intro i j
    change (gen (Brent.Jets.constant Rat) (dual p) g i j).snd=
      genDirection p g i j
    simp [gen,genDirection,Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,apply_ite,Brent.Jets.constant,
      dual,elementary,TrivSqZeroExt.snd_sum]

private theorem weight_dual_components (p : Fin 176) (g : Fin 2) (k : I) (l : Fin 4) :
    weight (Brent.Jets.constant Rat) (dual p) g k l=
      (⟨RationalAnchor.coefficients g k l,weightDirection p g k l⟩ : DualNumber Rat) := by
  apply TrivSqZeroExt.ext <;>
    simp [weight,weightDirection,Brent.Jets.constant,dual,
      TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum,apply_ite]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem refDirection_select (g h : Fin 2) (j : Fin 88) :
    refDirection (index g j) h=
      if g=h ∧ j.val<32 then elementary 0 (Fin.ofNat 32 j.val) else 0 := by
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp [refDirection,index,Fin.sum_univ_succ,Fin.ofNat]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem genDirection_select (g h : Fin 2) (j : Fin 88) :
    genDirection (index g j) h=
      if g=h ∧ 32≤j.val ∧ j.val<64 then
        elementary 1 (Fin.ofNat 32 j.val) else 0 := by
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp [genDirection,index,Fin.sum_univ_succ,Fin.ofNat]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem weightDirection_select (g h : Fin 2) (j : Fin 88) (k : I)
    (B : Fin 4 → M) :
    (∑ l : Fin 4,weightDirection (index g j) h k l • B l)=
      if g=h ∧ 64≤j.val then
        if k=retained (Fin.ofNat 6 ((j.val-64)/4)) then
          B (Fin.ofNat 4 ((j.val-64)%4)) else 0
      else 0 := by
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp [weightDirection,index,Fin.sum_univ_succ,Fin.ofNat,ite_smul,eq_comm]

private theorem parity_lt (k : I) : parity k<2 := by
  change k.val/2%2<2
  exact Nat.mod_lt _ (by decide)

private theorem pair_dual_expansion (p : Fin 176) (g : Fin 2) (k : I) :
    (pair (Brent.Jets.constant Rat) (dual p) g k).map TrivSqZeroExt.snd=
      ∑ l : Fin 4,
        RationalAnchor.coefficients g k l •
          RationalAnchor.basisDerivative g (refDirection p g) (genDirection p g)
            (2*l.val+parity k)+
        weightDirection p g k l •
          RationalAnchor.basis g (Fin.ofNat 8 (2*l.val+parity k)) := by
  have hpower (l : Fin 4) :
      Matrix.dualNumberEquiv
        (gen (Brent.Jets.constant Rat) (dual p) g^(2*l.val+parity k)*
          ref (Brent.Jets.constant Rat) (dual p) g)=
        (⟨RationalAnchor.gen g,genDirection p g⟩ : DualNumber M)^(2*l.val+parity k)*
          ⟨RationalAnchor.ref g,refDirection p g⟩ := by
    rw [map_mul,map_pow,gen_dual_components,ref_dual_components]
  have hbound (l : Fin 4) : 2*l.val+parity k<8 := by
    have := l.isLt
    have := parity_lt k
    omega
  have hfirst (l : Fin 4) :
      (Matrix.dualNumberEquiv
        (gen (Brent.Jets.constant Rat) (dual p) g^(2*l.val+parity k)*
          ref (Brent.Jets.constant Rat) (dual p) g)).fst=
        RationalAnchor.basis g (Fin.ofNat 8 (2*l.val+parity k)) := by
    rw [hpower]
    simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,TrivSqZeroExt.fst_mk,
      RationalAnchor.basis,Nonlinear.Receiving.cache_eq,Fin.ofNat,
      Nat.mod_eq_of_lt (hbound l)]
  have hsecond (l : Fin 4) :
      (Matrix.dualNumberEquiv
        (gen (Brent.Jets.constant Rat) (dual p) g^(2*l.val+parity k)*
          ref (Brent.Jets.constant Rat) (dual p) g)).snd=
        RationalAnchor.basisDerivative g (refDirection p g) (genDirection p g)
          (2*l.val+parity k) := by
    rw [hpower]
    exact RationalAnchor.basisDerivative_dual g _ _ _ (Nat.le_of_lt (hbound l))
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,pair,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,TrivSqZeroExt.snd_sum,DualNumber.snd_mul,Matrix.add_apply]
  apply Finset.sum_congr rfl
  intro l _
  have hf := congrFun (congrFun (hfirst l) i) j
  have hs := congrFun (congrFun (hsecond l) i) j
  change ((gen (Brent.Jets.constant Rat) (dual p) g^(2*l.val+parity k)*
      ref (Brent.Jets.constant Rat) (dual p) g) i j).fst =
    RationalAnchor.basis g (Fin.ofNat 8 (2*l.val+parity k)) i j at hf
  change ((gen (Brent.Jets.constant Rat) (dual p) g^(2*l.val+parity k)*
      ref (Brent.Jets.constant Rat) (dual p) g) i j).snd =
    RationalAnchor.basisDerivative g (refDirection p g) (genDirection p g)
      (2*l.val+parity k) i j at hs
  simp only [weight_dual_components,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,hf,hs]

/-- The exact first jet of each original pair is its original rational
physical direction, with the unchanged 88-coordinate group ordering. -/
theorem pair_dual_direction (g h : Fin 2) (j : Fin 88) (k : I) :
    (pair (Brent.Jets.constant Rat) (dual (index g j)) h k).map TrivSqZeroExt.snd=
      if g=h then RationalAnchor.direction h j k else 0 := by
  rw [pair_dual_expansion,Finset.sum_add_distrib,weightDirection_select]
  simp_rw [refDirection_select,genDirection_select]
  by_cases hgh : g=h
  · subst h
    by_cases hj : j.val<64
    · by_cases h32 : j.val<32
      · have hn32 : ¬32≤j.val := by omega
        have hn64 : ¬64≤j.val := by omega
        simp [hj,h32,hn32,hn64,RationalAnchor.direction,Nonlinear.Receiving.cache_eq]
      · have hge32 : 32≤j.val := by omega
        have hn64 : ¬64≤j.val := by omega
        simp [hj,h32,hge32,hn64,RationalAnchor.direction,Nonlinear.Receiving.cache_eq]
    · have hge64 : 64≤j.val := by omega
      have hn32 : ¬j.val<32 := by omega
      simp [hj,hge64,hn32,RationalAnchor.direction,RationalAnchor.basisDerivative_zero,
        Fin.ofNat,Nat.mod_mod]
  · simp [hgh,RationalAnchor.basisDerivative_zero]

private theorem index_parts (g : Fin 2) (j : Fin 88) :
    Fin.ofNat 2 ((index g j).val/88)=g ∧
      Fin.ofNat 88 (index g j).val=j := by
  have hg := g.isLt
  have hj := j.isLt
  constructor <;> apply Fin.ext <;> simp only [index,Fin.ofNat] <;> omega

private theorem index_roundtrip (j : Fin 176) :
    index (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)=j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [index,Fin.ofNat]
  omega

private theorem physicalJac_entry (i : Fin 256) (j : Fin 176) :
    RationalAnchor.physicalJac i j=
      RationalAnchor.direction (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (i.val/32)) (row (Fin.ofNat 32 i.val))
        (col (parity (Fin.ofNat 8 (i.val/32))) (Fin.ofNat 32 i.val)) := by
  simp [RationalAnchor.physicalJac,Array.getD,Fin.isLt]

/-- The additional augmented coordinate is a retained coefficient of slice
seven. Other output slices have zero derivative independently of all anchor
matrix entries and inverses. -/
theorem physicalJac_augmented_column_zero (i : Fin 256) (hi : i.val/32≠7) :
    RationalAnchor.physicalJac i (172 : Fin 176)=0 := by
  have hk : (Fin.ofNat 8 (i.val/32) : I)≠7 := by
    intro he
    have hv := congrArg Fin.val he
    change (i.val/32)%8=7 at hv
    have := i.isLt
    omega
  rw [physicalJac_entry]
  change RationalAnchor.direction 1 (84 : Fin 88)
    (Fin.ofNat 8 (i.val/32)) _ _=0
  have hd : RationalAnchor.direction 1 (84 : Fin 88)
      (Fin.ofNat 8 (i.val/32))=0 := by
    rw [RationalAnchor.direction,if_neg (by decide : ¬(84 : Fin 88).val<64)]
    exact if_neg hk
  rw [hd]
  rfl

private theorem packedTotal_index_dual (i : Fin 256) (g : Fin 2) (j : Fin 88) :
    (packedTotal (Brent.Jets.constant Rat) (dual (index g j)) i).snd=
      RationalAnchor.physicalJac i (index g j) := by
  let k : I := Fin.ofNat 8 (i.val/32)
  let r := row (Fin.ofNat 32 i.val)
  let c := col (parity k) (Fin.ofNat 32 i.val)
  have h0 := congrFun (congrFun (pair_dual_direction g 0 j k) r) c
  have h1 := congrFun (congrFun (pair_dual_direction g 1 j k) r) c
  rw [physicalJac_entry,(index_parts g j).1,(index_parts g j).2]
  change ((pair (Brent.Jets.constant Rat) (dual (index g j)) 0 k+
    pair (Brent.Jets.constant Rat) (dual (index g j)) 1 k) r c).snd=
      RationalAnchor.direction g j k r c
  rw [Matrix.add_apply,TrivSqZeroExt.snd_add]
  change (pair (Brent.Jets.constant Rat) (dual (index g j)) 0 k r c).snd=
    (if g=0 then RationalAnchor.direction 0 j k else 0) r c at h0
  change (pair (Brent.Jets.constant Rat) (dual (index g j)) 1 k r c).snd=
    (if g=1 then RationalAnchor.direction 1 j k else 0) r c at h1
  rw [h0,h1]
  fin_cases g <;> simp

/-- The polynomial chart jet is the original rational physical Jacobian
at every original row and column, before taking any selected minor. -/
theorem packedTotal_dual_eq_physicalJac (i : Fin 256) (j : Fin 176) :
    (packedTotal (Brent.Jets.constant Rat) (dual j) i).snd=
      RationalAnchor.physicalJac i j := by
  have h := packedTotal_index_dual i (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)
  rw [index_roundtrip] at h
  exact h

theorem dual_minor_symbolic (i j : Fin 172) :
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  rw [packedTotal_dual_eq_physicalJac]
  simp only [RationalAnchor.physicalMinor,Nonlinear.Receiving.cache_eq,
    Matrix.submatrix_apply]

/- Each original row-block statement now follows from the symbolic jet
identity for all original rows and columns. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_0 : ∀ i : Fin 172, i.val / 8 = 0 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_1 : ∀ i : Fin 172, i.val / 8 = 1 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_2 : ∀ i : Fin 172, i.val / 8 = 2 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_3 : ∀ i : Fin 172, i.val / 8 = 3 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_4 : ∀ i : Fin 172, i.val / 8 = 4 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_5 : ∀ i : Fin 172, i.val / 8 = 5 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_6 : ∀ i : Fin 172, i.val / 8 = 6 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_7 : ∀ i : Fin 172, i.val / 8 = 7 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_8 : ∀ i : Fin 172, i.val / 8 = 8 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_9 : ∀ i : Fin 172, i.val / 8 = 9 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_10 : ∀ i : Fin 172, i.val / 8 = 10 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_11 : ∀ i : Fin 172, i.val / 8 = 11 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_12 : ∀ i : Fin 172, i.val / 8 = 12 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_13 : ∀ i : Fin 172, i.val / 8 = 13 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_14 : ∀ i : Fin 172, i.val / 8 = 14 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_15 : ∀ i : Fin 172, i.val / 8 = 15 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_16 : ∀ i : Fin 172, i.val / 8 = 16 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_17 : ∀ i : Fin 172, i.val / 8 = 17 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_18 : ∀ i : Fin 172, i.val / 8 = 18 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_19 : ∀ i : Fin 172, i.val / 8 = 19 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_20 : ∀ i : Fin 172, i.val / 8 = 20 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_21 : ∀ i : Fin 172, i.val / 8 = 21 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  intro i _ j
  exact dual_minor_symbolic i j

theorem dual_minor_rows : ∀ b, b < 22 → ∀ i : Fin 172, i.val / 8 = b → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j
  | 0, _ => dual_minor_rows_0
  | 1, _ => dual_minor_rows_1
  | 2, _ => dual_minor_rows_2
  | 3, _ => dual_minor_rows_3
  | 4, _ => dual_minor_rows_4
  | 5, _ => dual_minor_rows_5
  | 6, _ => dual_minor_rows_6
  | 7, _ => dual_minor_rows_7
  | 8, _ => dual_minor_rows_8
  | 9, _ => dual_minor_rows_9
  | 10, _ => dual_minor_rows_10
  | 11, _ => dual_minor_rows_11
  | 12, _ => dual_minor_rows_12
  | 13, _ => dual_minor_rows_13
  | 14, _ => dual_minor_rows_14
  | 15, _ => dual_minor_rows_15
  | 16, _ => dual_minor_rows_16
  | 17, _ => dual_minor_rows_17
  | 18, _ => dual_minor_rows_18
  | 19, _ => dual_minor_rows_19
  | 20, _ => dual_minor_rows_20
  | 21, _ => dual_minor_rows_21
  | b+22, h => absurd h (by omega)

theorem dual_minor_binding : ∀ i j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := fun i j =>
  dual_minor_rows (i.val / 8) (by have := i.isLt; omega) i rfl j

abbrev Free := Fin 6 ⊕ Fin 4
abbrev Normal := Fin 172
abbrev Vars := Free ⊕ Normal
abbrev PS := MvPowerSeries Vars Rat

def pairVar (j : Fin 176) : Vars :=
  if h : j.val<172 then Sum.inr ⟨j.val,h⟩
  else Sum.inl (Sum.inr ⟨j.val-172,by have := j.isLt; omega⟩)

theorem normal_index (j : Normal) :
    pairVar (RationalAnchor.physicalCols j)=Sum.inr j := by
  simp [pairVar,RationalAnchor.physicalCols,j.isLt]

theorem pairVar_normal_iff (j : Normal) (l : Fin 176) :
    pairVar l=Sum.inr j ↔ l=RationalAnchor.physicalCols j := by
  unfold pairVar
  split
  · simp only [Sum.inr.injEq,Fin.ext_iff,RationalAnchor.physicalCols]
  · rename_i h
    simp only [Sum.inl_ne_inr,false_iff]
    intro he
    have hh := congrArg Fin.val he
    simp [RationalAnchor.physicalCols] at hh
    omega

noncomputable def x (j : Fin 176) : PS := X (pairVar j)

noncomputable def total : Fin 256 → PS := packedTotal C x

theorem total_mark (i : Fin 256) :
    constantCoeff (total i)=packedTotal (RingHom.id Rat) 0 i := by
  rw [total,map_total]
  congr 1
  · ext r; simp
  · funext j; simp [x]

theorem total_normal (i j : Fin 172) :
    first (Sum.inr j : Vars) (total (ActualAnchor.selected i))=
      RationalAnchor.physicalMinor i j := by
  have hx : (jet (Sum.inr j : Vars)).comp C=Brent.Jets.constant Rat := by
    ext q
    exact jet_C _ q
  have hvars : jet (Sum.inr j : Vars) ∘ x=
      dual (RationalAnchor.physicalCols j) := by
    funext l
    ext
    · simp [x,dual]
    · simp [x,dual,first_X,eq_comm,pairVar_normal_iff]
  have h := map_total C (jet (Sum.inr j : Vars)) x (ActualAnchor.selected i)
  rw [hx,hvars] at h
  exact (congrArg (fun v : DualNumber Rat => v.snd) h).trans
    (dual_minor_binding i j)

end Brent.Paper2.Residual.RelativePairChart
