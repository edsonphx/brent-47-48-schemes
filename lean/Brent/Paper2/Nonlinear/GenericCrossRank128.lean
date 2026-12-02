import Brent.Paper2.Nonlinear.OddRankActual
import Brent.Paper2.Nonlinear.RankCoefficient

/-! C195-F, GENERIC restricted cross rank. The 160-column graph
derivative system must not be used at a generic moving root.
The generic system uses the 48 interior templates and the two
already eliminated pure-axis blocks (32 scalar coordinates).

At the archived F_1013 moving-root mark (1,803), the selected
128 x 128 restricted minors have determinant residues 996 and
674, respectively. The canonical Lean certificate checks the 128-square restricted
minors; the 32 axis coordinates are eliminated symbolically.
No graph diagonal or graph ruling equation occurs in this operator. -/
namespace Brent.Paper2.Nonlinear.GenericCrossRank128
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open OddRankSource
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

def axisColumn (i : Fin 32) : Fin 160 :=
  ⟨if i.val<16 then i.val else 80+i.val,by
    have hi := i.isLt
    split <;> omega⟩

def selected : Fin 128 → Fin 576 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,240,241,242,243,244,245,246,247,248,249,250,251,256,257,258,259,288,289,290,291,292,293,294,295,296,297,298,299]

-- Use explicit zero coordinates instead of choosing arbitrary
-- diagonal parameters; the two unused fields do not enter any row.
def view {R : Type*} [Zero R] (a : OddRankPolynomial.Data R) : Data R :=
  ⟨a.left,a.right,0,0⟩

def witness : Data E := view OddRankWitness.witness

def coords (i : Fin 160) : E × E :=
  if h : i.val<128 then
    OddRuling.points ⟨(selected ⟨i.val,h⟩).val/48,by
      have hi := (selected ⟨i.val,h⟩).isLt
      omega⟩
  else OddRuling.points 0

def rowIndex (i : Fin 160) : Fin 80 :=
  ⟨if h : i.val<128 then (selected ⟨i.val,h⟩).val%48
    else 48+i.val-128,by
      have hi := i.isLt
      split
      · have hh := Nat.mod_lt (selected ⟨i.val,‹i.val<128›⟩).val (by decide : 0<48)
        omega
      · omega⟩

def point (i : Fin 160) : Fin 2 → E := ![(coords i).1,(coords i).2]

def row80 {R : Type*} [CommRing R] (a : Data R) (g : Fin 2)
    (c d : R) (i : Fin 80) (k : Fin 160) : R :=
  if h : i.val<48 then row a g c d ⟨i.val,by omega⟩ k
  else if k=axisColumn ⟨i.val-48,by have hi := i.isLt; omega⟩ then 1 else 0

def polyRow80 {R : Type*} [CommRing R] (a : Data R) (g : Fin 2)
    (i : Fin 80) (k : Fin 160) : MvPolynomial (Fin 2) R :=
  if h : i.val<48 then polyRow a g ⟨i.val,by omega⟩ k
  else if k=axisColumn ⟨i.val-48,by have hi := i.isLt; omega⟩ then 1 else 0

theorem eval_row80 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Data R) (g : Fin 2) (c d : S)
    (i : Fin 80) (k : Fin 160) :
    eval ![c,d] (MvPolynomial.map f (polyRow80 a g i k))=
      row80 (a.map f) g c d i k := by
  unfold polyRow80 row80
  split
  · rw [dif_pos ‹i.val<48›,eval_polyRow]
  · rw [dif_neg ‹¬i.val<48›]
    split <;> simp

theorem map_row80 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Data R) (g : Fin 2) (i : Fin 80) (k : Fin 160) :
    MvPolynomial.map f (polyRow80 a g i k)=polyRow80 (a.map f) g i k := by
  unfold polyRow80
  split
  · rw [dif_pos ‹i.val<48›,RankCoefficient.map_poly_row]
  · rw [dif_neg ‹¬i.val<48›]
    split <;> simp

def retained (i : Fin 128) : Fin 160 :=
  ⟨if i.val < 80 then i.val + 16 else i.val + 32, by
    have h := i.isLt
    split <;> omega⟩

def splitColumn (j : Fin 160) : Fin 128 ⊕ Fin 32 :=
  if h : j.val < 16 then
    .inr ⟨j.val, by omega⟩
  else if h' : j.val < 96 then
    .inl ⟨j.val - 16, by omega⟩
  else if h'' : j.val < 112 then
    .inr ⟨j.val - 80, by omega⟩
  else
    .inl ⟨j.val - 32, by have hj := j.isLt; omega⟩

theorem partition_left : Function.LeftInverse splitColumn
    (Sum.elim retained axisColumn) := by decide

theorem partition_right : Function.RightInverse splitColumn
    (Sum.elim retained axisColumn) := by decide

def partition : (Fin 128 ⊕ Fin 32) ≃ Fin 160 :=
  ⟨Sum.elim retained axisColumn, splitColumn, partition_left, partition_right⟩

theorem selected_injective : Function.Injective selected := by decide

def restrictedMinor (g : Fin 2) : OddRuling.M 128 :=
  OddRuling.cache fun i k =>
    row80 witness g (coords ⟨i.val, by omega⟩).1
      (coords ⟨i.val, by omega⟩).2
      (rowIndex ⟨i.val, by omega⟩) (retained k)

def restrictedInverse (g : Fin 2) : OddRuling.M 128 :=
  OddRuling.inv (restrictedMinor g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restricted_inverse_entries_0 : ∀ g : Fin 2, g.val = 0 → ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restricted_inverse_entries_1 : ∀ g : Fin 2, g.val = 1 → ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j := by decide +kernel

/-- One root per kernel check, so each declaration holds one elimination. -/
theorem restricted_inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j := by
  intro g
  have hg := g.isLt
  by_cases h : g.val = 0
  · exact restricted_inverse_entries_0 g h
  · exact restricted_inverse_entries_1 g (by omega)

theorem restricted_det_ne (g : Fin 2) : (restrictedMinor g).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext (restricted_inverse_entries g))
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h
  exact zero_ne_one h

theorem restricted_entry (g : Fin 2) (i k : Fin 128) :
    restrictedMinor g i k =
      row80 witness g (coords ⟨i.val, by omega⟩).1
        (coords ⟨i.val, by omega⟩).2
        (rowIndex ⟨i.val, by omega⟩) (retained k) := by
  unfold restrictedMinor
  rw [OddRankWitness.cache_eq]

/-- Direct residue kernel: first eliminate the exact axis coordinates,
then apply the true 128-square minor. No padded inverse is consumed. -/
theorem residue_kernel (g : Fin 2) (w : Fin 160 → E)
    (hw : ∀ i : Fin 160,
      (∑ k : Fin 160, row80 witness g (coords i).1 (coords i).2
        (rowIndex i) k * w k) = 0) : w = 0 := by
  have ha (i : Fin 32) : w (axisColumn i) = 0 := by
    let j : Fin 160 := ⟨128+i.val, by have hi := i.isLt; omega⟩
    have hj0 : ¬j.val < 128 := by dsimp [j]; omega
    have hj : rowIndex j = ⟨48+i.val, by have hi := i.isLt; omega⟩ := by
      apply Fin.ext
      unfold rowIndex
      simp only [dif_neg hj0]
      change 48+(128+i.val)-128=48+i.val
      omega
    have hrow (k : Fin 160) :
        row80 witness g (coords j).1 (coords j).2 (rowIndex j) k =
          (if k=axisColumn i then 1 else 0) := by
      rw [hj]
      unfold row80
      have hn : ¬(48+i.val)<48 := by omega
      simp only [dif_neg hn]
      have hidx : (⟨48+i.val-48, by have hi := i.isLt; omega⟩ : Fin 32)=i := by
        apply Fin.ext
        omega
      rw [hidx]
    have h := hw j
    simp only [hrow, ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_eq_single (axisColumn i)] at h
    · simpa using h
    · intro k _ hk
      simp [hk]
    · simp
  have hr : (restrictedMinor g).mulVec (fun k => w (retained k)) = 0 := by
    funext i
    let j : Fin 160 := ⟨i.val, by omega⟩
    let f : Fin 160 → E := fun k =>
      row80 witness g (coords j).1 (coords j).2 (rowIndex j) k * w k
    have hsum : (∑ k : Fin 160, f k) = 0 := hw j
    have hp : (∑ k : Fin 128 ⊕ Fin 32, f (partition k)) = 0 := by
      rw [Equiv.sum_comp partition f]
      exact hsum
    rw [Fintype.sum_sum_type] at hp
    have haxis : (∑ k : Fin 32, f (partition (.inr k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      change row80 witness g (coords j).1 (coords j).2 (rowIndex j)
        (axisColumn k) * w (axisColumn k) = 0
      rw [ha, mul_zero]
    rw [haxis, add_zero] at hp
    change (∑ k : Fin 128, restrictedMinor g i k * w (retained k)) = 0
    change (∑ k : Fin 128,
      row80 witness g (coords j).1 (coords j).2 (rowIndex j)
        (retained k) * w (retained k)) = 0 at hp
    simpa only [restricted_entry, j] using hp
  have hz := Closure.mulVec_zero_of_unit_det (restrictedMinor g)
    (Ne.isUnit (restricted_det_ne g)) _ hr
  funext j
  obtain ⟨k, rfl⟩ := partition.surjective j
  cases k with
  | inl k => exact congrFun hz k
  | inr k => exact ha k

/-- Padded matrix retained as an interface, not as a second
computational rank certificate. -/
def minor (g : Fin 2) : OddRuling.M 160 :=
  OddRuling.cache fun i k =>
    row80 witness g (coords i).1 (coords i).2 (rowIndex i) k

theorem minor_entry (g : Fin 2) (i k : Fin 160) :
    minor g i k=row80 witness g (coords i).1 (coords i).2 (rowIndex i) k := by
  unfold minor
  rw [OddRankWitness.cache_eq]

theorem minor_kernel (g : Fin 2) (v : Fin 160 → E)
    (hv : (minor g).mulVec v = 0) : v = 0 := by
  apply residue_kernel g v
  intro i
  have h := congrFun hv i
  change (∑ k : Fin 160, minor g i k * v k) = 0 at h
  simpa only [minor_entry] using h

theorem minor_nonzero (g : Fin 2) : (minor g).det ≠ 0 := by
  have hi : Function.Injective (minor g).mulVec := by
    intro v w h
    apply sub_eq_zero.mp
    apply minor_kernel g
    rw [Matrix.mulVec_sub, h, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

noncomputable def inverse (g : Fin 2) : OddRuling.M 160 := (minor g)⁻¹

theorem inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 160,
    (inverse g*minor g) i j=(1 : OddRuling.M 160) i j := by
  intro g i j
  exact congrFun (congrFun
    (Matrix.nonsing_inv_mul (minor g) (Ne.isUnit (minor_nonzero g))) i) j

theorem cubic_binding (c d : E) :
    cubic witness c d=RankWitnessCubic.Odd.cubic c d :=
  OddRankWitness.cubic_binding c d

theorem witness_points (i : Fin 160) :
    cubic witness (coords i).1 (coords i).2=0 := by
  rw [cubic_binding]
  unfold coords
  split
  · exact (RankWitnessCubic.Odd.all_points _).1
  · exact (RankWitnessCubic.Odd.all_points 0).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cubic_nonzero : cubic witness 1 0≠0 := by decide +kernel

/-- Exact coefficient transfer using only the interior equations
and the two pure-axis zero conditions. No graph row is retained. -/
theorem kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* E) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (g : Fin 2) (ha : a.map s=witness)
    (v : Fin 160 → L)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a)∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (polyRow80 a g i k)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj (polyRow80 a g)
    (polyCubic a) _ rowIndex point _ _ v hv
  · intro hz
    have h := congrArg (eval (![1,0] : Fin 2 → E)) hz
    rw [eval_polyCubic,ha,map_zero] at h
    exact cubic_nonzero h
  · intro i
    unfold point
    rw [eval_polyCubic,ha]
    exact witness_points i
  · intro w hw
    apply residue_kernel g w
    intro i
    have h := hw i
    simpa only [point,eval_row80,ha] using h

noncomputable section

def actual : Data K := view OddRankActual.physical

theorem lift_actual :
    ∃ a : Data (Local ()), a.map (emb ())=actual ∧ a.map (mark ())=witness := by
  obtain ⟨a,ha,hm⟩ := OddRankActual.lift_data ()
  refine ⟨view a,?_,?_⟩
  · have h := congrArg view ha
    simpa [view,Data.map,OddRankPolynomial.Data.map,actual] using h
  · have h := congrArg view hm
    simpa [view,Data.map,OddRankPolynomial.Data.map,witness] using h

theorem actual_reference :
    actual.left=physicalRef base firstRoot ∧
    actual.right=physicalRef base secondRoot := ⟨rfl,rfl⟩

theorem actual_interior_row (g : Fin 2) (i : Fin 48) (k : Fin 160) :
    polyRow actual g ⟨i.val,by omega⟩ k=
      polyRow (physicalData base firstRoot secondRoot) g ⟨i.val,by omega⟩ k := by
  unfold polyRow row
  rw [if_pos (show i.val<48 from i.isLt),if_pos (show i.val<48 from i.isLt)]
  rfl

theorem actual_cubic :
    polyCubic actual=polyCubic (physicalData base firstRoot secondRoot) := rfl

theorem actual_kernel (g : Fin 2) (v : Fin 160 → K)
    (interior : ∀ i : Fin 48,
      polyCubic (physicalData base firstRoot secondRoot) ∣
      ∑ k : Fin 160,v k • polyRow (physicalData base firstRoot secondRoot)
        g ⟨i.val,by omega⟩ k)
    (axes : ∀ i : Fin 32,v (axisColumn i)=0) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_actual
  apply kernel (mark ()) (emb ()) (emb_inj ()) a g hm v
  intro i
  simp only [RankCoefficient.map_poly_cubic,map_row80,he]
  by_cases h : i.val<48
  · have hi := interior ⟨i.val,h⟩
    rw [← actual_cubic] at hi
    unfold polyRow80
    simp only [dif_pos h]
    simpa only [actual_interior_row g (⟨i.val,h⟩ : Fin 48)] using hi
  · have hi : i.val-48<32 := by have hh := i.isLt; omega
    have hz : (∑ k : Fin 160,v k • polyRow80 actual g i k)=0 := by
      simp only [polyRow80,dif_neg h,smul_ite,smul_zero]
      rw [Finset.sum_eq_single (axisColumn ⟨i.val-48,hi⟩)]
      · simp [axes]
      · intro k _ hk
        simp [hk]
      · simp
    rw [hz]
    exact dvd_zero _

end
end Brent.Paper2.Nonlinear.GenericCrossRank128
