import Brent.Paper2.Residual.RationalAnchorPhysical
import Brent.Paper2.Archive.Ambient.SeriesJets
import Brent.Formal.FormalInverse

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

/- Checked by the kernel eight rows at a time instead of evaluating all
172 rows in the elaborator with `decide`. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_0 : ∀ i : Fin 172, i.val / 8 = 0 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_1 : ∀ i : Fin 172, i.val / 8 = 1 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_2 : ∀ i : Fin 172, i.val / 8 = 2 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_3 : ∀ i : Fin 172, i.val / 8 = 3 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_4 : ∀ i : Fin 172, i.val / 8 = 4 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_5 : ∀ i : Fin 172, i.val / 8 = 5 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_6 : ∀ i : Fin 172, i.val / 8 = 6 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_7 : ∀ i : Fin 172, i.val / 8 = 7 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_8 : ∀ i : Fin 172, i.val / 8 = 8 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_9 : ∀ i : Fin 172, i.val / 8 = 9 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_10 : ∀ i : Fin 172, i.val / 8 = 10 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_11 : ∀ i : Fin 172, i.val / 8 = 11 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_12 : ∀ i : Fin 172, i.val / 8 = 12 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_13 : ∀ i : Fin 172, i.val / 8 = 13 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_14 : ∀ i : Fin 172, i.val / 8 = 14 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_15 : ∀ i : Fin 172, i.val / 8 = 15 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_16 : ∀ i : Fin 172, i.val / 8 = 16 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_17 : ∀ i : Fin 172, i.val / 8 = 17 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_18 : ∀ i : Fin 172, i.val / 8 = 18 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_19 : ∀ i : Fin 172, i.val / 8 = 19 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_20 : ∀ i : Fin 172, i.val / 8 = 20 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_minor_rows_21 : ∀ i : Fin 172, i.val / 8 = 21 → ∀ j : Fin 172,
    (packedTotal (Brent.Jets.constant Rat) (dual (RationalAnchor.physicalCols j))
      (ActualAnchor.selected i)).snd=RationalAnchor.physicalMinor i j := by
  decide +kernel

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
