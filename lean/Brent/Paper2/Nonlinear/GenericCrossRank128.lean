import Brent.Paper2.Nonlinear.GenericCrossRank128Minor
import Brent.Paper2.Nonlinear.Cross128Certificate0
import Brent.Paper2.Nonlinear.Cross128Certificate1
import Brent.Paper2.Residual.GaussianInverseCorrectness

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
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

/-- A kernel-checked left inverse of each restricted minor. -/
theorem restricted_left_inverse (g : Fin 2) :
    ∃ B : OddRuling.M 128, B * restrictedMinor g = 1 := by
  have hg := g.isLt
  by_cases h : g.val = 0
  · have hg0 : g = 0 := Fin.ext h
    subst hg0
    exact ⟨Witness0.leftInverse, by
      rw [Witness0.minor_eq_table]
      exact Witness0.left_inverse_mul⟩
  · have hg1 : g = 1 := Fin.ext (by omega)
    subst hg1
    exact ⟨Witness1.leftInverse, by
      rw [Witness1.minor_eq_table]
      exact Witness1.left_inverse_mul⟩

/-- The original Gaussian inverse is a left inverse. The elimination is not
run in the kernel: its correctness theorem is applied to the certificate. -/
theorem restricted_inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j := by
  intro g i j
  obtain ⟨B, hB⟩ := restricted_left_inverse g
  have h := Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
    (restrictedMinor g) B hB
  exact congrFun (congrFun h i) j

theorem restricted_det_ne (g : Fin 2) : (restrictedMinor g).det ≠ 0 := by
  obtain ⟨B, hB⟩ := restricted_left_inverse g
  exact Residual.MatrixCertificate.det_ne_zero_of_left_inverse _ B hB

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
  obtain ⟨B, hB⟩ := restricted_left_inverse g
  have hz : (fun k => w (retained k)) = 0 := by
    calc
      (fun k => w (retained k)) = (B * restrictedMinor g).mulVec (fun k => w (retained k)) := by
        rw [hB, Matrix.one_mulVec]
      _ = 0 := by
        rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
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
