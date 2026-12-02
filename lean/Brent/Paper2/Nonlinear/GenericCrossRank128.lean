import Brent.Paper2.Nonlinear.Agent30OddRankActual
import Brent.Paper2.Nonlinear.Agent27RankCoefficient

/-! C195-F, GENERIC restricted cross rank. The 160-column graph
derivative system must not be used at a generic moving root.
The generic system uses the 48 interior templates and the two
already eliminated pure-axis blocks (32 scalar coordinates).

At the archived F_1013 moving-root mark (1,803), the selected
128 x 128 restricted minors have determinant residues 996 and
674, respectively. The Lean certificate checks the equivalent
160 x 160 system with the missing unit-coordinate rows appended.
No graph diagonal or graph ruling equation occurs in this operator. -/
namespace Brent.Paper2.Nonlinear.GenericCrossRank128
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open Agent30OddRankSource
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

def axisColumn (i : Fin 32) : Fin 160 :=
  ⟨if i.val<16 then i.val else 80+i.val,by
    have hi := i.isLt
    split <;> omega⟩

def selected : Fin 128 → Fin 576 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,240,241,242,243,244,245,246,247,248,249,250,251,256,257,258,259,288,289,290,291,292,293,294,295,296,297,298,299]

-- Use explicit zero coordinates instead of choosing arbitrary
-- diagonal parameters; the two unused fields do not enter any row.
def view {R : Type*} [Zero R] (a : Agent30OddRankPolynomial.Data R) : Data R :=
  ⟨a.left,a.right,0,0⟩

def witness : Data E := view Agent30OddRankWitness.witness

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
  · rw [dif_pos ‹i.val<48›,Agent27RankCoefficient.map_poly_row]
  · rw [dif_neg ‹¬i.val<48›]
    split <;> simp

/-- Cache all rows before replaying Gaussian inversion. -/
def minor (g : Fin 2) : OddRuling.M 160 :=
  OddRuling.cache fun i k =>
    row80 witness g (coords i).1 (coords i).2 (rowIndex i) k

def inverse (g : Fin 2) : OddRuling.M 160 := OddRuling.inv (minor g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 160,
    (inverse g*minor g) i j=(1 : OddRuling.M 160) i j := by decide

theorem minor_nonzero (g : Fin 2) : (minor g).det≠0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext (inverse_entries g))
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem minor_entry (g : Fin 2) (i k : Fin 160) :
    minor g i k=row80 witness g (coords i).1 (coords i).2 (rowIndex i) k := by
  unfold minor
  rw [Agent30OddRankWitness.cache_eq]

theorem cubic_binding (c d : E) :
    cubic witness c d=RankWitnessCubic.Odd.cubic c d :=
  Agent30OddRankWitness.cubic_binding c d

theorem witness_points (i : Fin 160) :
    cubic witness (coords i).1 (coords i).2=0 := by
  rw [cubic_binding]
  unfold coords
  split
  · exact (RankWitnessCubic.Odd.all_points _).1
  · exact (RankWitnessCubic.Odd.all_points 0).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cubic_nonzero : cubic witness 1 0≠0 := by decide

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
    apply Closure.mulVec_zero_of_unit_det (minor g)
      (Ne.isUnit (minor_nonzero g)) w
    funext i
    have h := hw i
    simp only [point,eval_row80,ha] at h
    change (∑ k : Fin 160,minor g i k*w k)=0
    simpa only [minor_entry] using h

noncomputable section

def actual : Data K := view Agent30OddRankActual.physical

theorem lift_actual :
    ∃ a : Data (Local ()), a.map (emb ())=actual ∧ a.map (mark ())=witness := by
  obtain ⟨a,ha,hm⟩ := Agent30OddRankActual.lift_data ()
  refine ⟨view a,?_,?_⟩
  · have h := congrArg view ha
    simpa [view,Data.map,Agent30OddRankPolynomial.Data.map,actual] using h
  · have h := congrArg view hm
    simpa [view,Data.map,Agent30OddRankPolynomial.Data.map,witness] using h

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
  simp only [Agent27RankCoefficient.map_poly_cubic,map_row80,he]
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
