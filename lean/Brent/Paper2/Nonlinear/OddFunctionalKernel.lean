import Brent.Paper2.Nonlinear.OddRankAlternative

/-! Independent row elimination of the complete 1472 x 448 retained
operator over ZMod 1013. The explicit normalized null vector certifies
the upper bound as well as the 447-row lower bound of development contributor.
All assertions in this module are about the residue operator only:
in particular no cubic coefficient is inferred zero in characteristic
zero from this certificate.

The kernel has support in exactly four coefficient blocks per chart
and parity grade; none of its cubic slots is nonzero. Hence no extra
functional supported only on cubic columns can close this modular
operator. This is a useful exclusion of candidate rank shortcuts.
-/
namespace Brent.Paper2.Nonlinear.OddFunctional

open scoped BigOperators
open OddRuling (F)
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def entries : Array F := #[
  1,471,669,211,818,523,526,252,93,880,41,441,319,637,829,98,
  586,773,734,295,54,937,80,308,407,401,911,425,310,294,854,751,
  60,37,241,493,549,778,714,344,689,522,309,228,447,283,387,929,
  624,822,242,531,420,863,632,934,321,457,971,819,359,1012,191,217,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  691,836,357,766,868,617,905,443,758,505,392,255,32,611,30,126,
  273,411,582,543,941,381,672,209,808,554,890,196,569,277,710,514,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  185,877,500,309,716,243,490,154,472,5,321,349,671,69,196,781,
  25,990,126,217,272,690,760,511,134,48,600,388,59,713,8,142,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  565,155,434,779,743,40,265,466,92,240,810,347,583,644,85,492,
  958,593,116,944,90,734,92,538,345,765,1,1,916,620,719,135,
  410,898,540,753,400,329,357,279,251,752,240,155,283,9,600,489,
  270,748,734,136,549,256,181,555,51,976,767,270,605,370,671,967,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  344,976,148,254,452,253,476,836,863,278,952,746,951,66,479,654,
  27,662,785,463,18,739,947,28,274,347,398,248,39,67,612,247,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  969,506,641,758,441,346,938,135,234,910,689,381,237,211,873,871,
  556,17,379,615,849,320,380,918,15,989,410,336,477,420,22,439,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]

def nullVector (j : Fin 448) : F := entries.getD j.val 0

theorem normalized : nullVector 0 = 1 := by decide +kernel

def retained (v : Fin 448 → F) : Prop :=
  ∀ i : Fin 1504, i.val < 1472 → OddRuling.operator.mulVec v i = 0

/-- Direct residual certificate against every retained row, including
the rows not selected in development contributor's minor. -/
theorem null_retained : retained nullVector := by
  decide +kernel

theorem null_nonzero : nullVector ≠ 0 := by
  intro h
  have e := congrFun h (0 : Fin 448)
  rw [normalized] at e
  exact one_ne_zero e

theorem null_support (j : Fin 448) :
    nullVector j ≠ 0 ↔
      (j.val / 112 % 2 = 0 ∧ j.val / 16 % 7 < 4) ∨
      (j.val / 112 % 2 = 1 ∧
        (j.val / 16 % 7 = 0 ∨ j.val / 16 % 7 = 1 ∨
         j.val / 16 % 7 = 3 ∨ j.val / 16 % 7 = 4)) := by
  revert j
  decide +kernel

theorem null_cubic (j : Fin 448) (hj : 5 ≤ j.val / 16 % 7) :
    nullVector j = 0 := by
  by_contra h
  have e := (null_support j).mp h
  omega

theorem selected_retained :
    ∀ i : Fin 448, i.val < 447 → (OddRuling.selected i).val < 1472 := by
  decide +kernel

/-- The first 447 selected rows suffice. Keeping this predicate separate
from the full retained operator avoids requiring all 1472 rows when
only the selected polynomial equations are available. -/
def selectedKernel (v : Fin 448 → F) : Prop :=
  ∀ i : Fin 448, i.val < 447 → OddRuling.operator.mulVec v (OddRuling.selected i) = 0

theorem retained_selected (v : Fin 448 → F) (h : retained v) :
    selectedKernel v := by
  intro i hi
  exact h (OddRuling.selected i) (selected_retained i hi)

theorem selected_coordinate_injective (v : Fin 448 → F)
    (h : selectedKernel v) (h0 : v 0 = 0) : v = 0 := by
  apply Closure.mulVec_zero_of_unit_det OddRankAlternative.minor
    (Ne.isUnit OddRankAlternative.minor_nonzero) v
  funext i
  change (∑ j : Fin 448, OddRankAlternative.minor i j * v j) = 0
  simp only [OddRankAlternative.minor, OddRankWitness.cache_eq]
  by_cases hi : i.val < 447
  · simp only [hi, if_true]
    exact h i hi
  · simp only [hi, if_false]
    rw [Finset.sum_eq_single (0 : Fin 448)]
    · simp [h0]
    · intro j _ hj
      simp [hj]
    · simp

theorem retained_coordinate_injective (v : Fin 448 → F)
    (h : retained v) (h0 : v 0 = 0) : v = 0 :=
  selected_coordinate_injective v (retained_selected v h) h0

/-- Rank 447 plus the normalized null vector identifies the kernel of
the selected rows, without a second square inverse certificate. -/
theorem selected_eq (v : Fin 448 → F) (h : selectedKernel v) :
    v = fun j => v 0 * nullVector j := by
  let w : Fin 448 → F := fun j => v j - v 0 * nullVector j
  have hw : selectedKernel w := by
    intro i hi
    change (∑ j : Fin 448, OddRuling.operator (OddRuling.selected i) j *
      (v j - v 0 * nullVector j)) = 0
    have hv : (∑ j : Fin 448, OddRuling.operator (OddRuling.selected i) j * v j) = 0 := h i hi
    have hn : (∑ j : Fin 448, OddRuling.operator (OddRuling.selected i) j * nullVector j) = 0 :=
      null_retained (OddRuling.selected i) (selected_retained i hi)
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e : (∑ j : Fin 448, OddRuling.operator (OddRuling.selected i) j *
        (v 0 * nullVector j)) =
        v 0 * (∑ j : Fin 448, OddRuling.operator (OddRuling.selected i) j * nullVector j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hv,e,hn,mul_zero,sub_zero]
  have hz : w 0 = 0 := by simp [w,normalized]
  have e := selected_coordinate_injective w hw hz
  funext j
  exact sub_eq_zero.mp (congrFun e j)

/-- Exact one-dimensional kernel description, without relying on an
integer rank receipt or a modular upper-bound transfer. -/
theorem retained_iff (v : Fin 448 → F) :
    retained v ↔ v = fun j => v 0 * nullVector j := by
  constructor
  · intro h
    exact selected_eq v (retained_selected v h)
  · intro h i hi
    have e : (∑ j : Fin 448, OddRuling.operator i j * (v 0 * nullVector j)) =
        v 0 * (∑ j : Fin 448, OddRuling.operator i j * nullVector j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      OddRuling.operator.mulVec v i =
          ∑ j : Fin 448, OddRuling.operator i j * (v 0 * nullVector j) := by
            change (∑ j : Fin 448, OddRuling.operator i j * v j) = _
            apply Finset.sum_congr rfl
            intro j _
            rw [congrFun h j]
      _ = v 0 * (∑ j : Fin 448, OddRuling.operator i j * nullVector j) := e
      _ = 0 := by rw [show (∑ j : Fin 448, OddRuling.operator i j *
          nullVector j) = 0 from null_retained i hi,mul_zero]


/-- A nonzero functional on the normalized null vector closes the
selected 447 rows. The physical vanishing of the functional must
still be established over characteristic zero independently. -/
theorem selected_functional_closes (a v : Fin 448 → F)
    (ha : (∑ j : Fin 448, a j * nullVector j) ≠ 0)
    (hv : selectedKernel v) (h : (∑ j : Fin 448, a j * v j) = 0) : v = 0 := by
  have hv' := selected_eq v hv
  have e : (∑ j : Fin 448, a j * v j) =
      v 0 * (∑ j : Fin 448, a j * nullVector j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [congrFun hv' j]
    ring
  rw [h] at e
  exact selected_coordinate_injective v hv
    ((mul_eq_zero.mp e.symm).resolve_right ha)

/-- Any coefficient functional with nonzero pairing against this
explicit null direction replaces the last quadratic ruling row
at the residue mark. Characteristic-zero physical vanishing and a
legitimate common-ring lift must be supplied separately. -/
theorem functional_closes (a v : Fin 448 → F)
    (ha : (∑ j : Fin 448, a j * nullVector j) ≠ 0)
    (hv : retained v) (h : (∑ j : Fin 448, a j * v j) = 0) : v = 0 := by
  exact selected_functional_closes a v ha (retained_selected v hv) h

/-- Pure cubic functionals cannot supply the missing row at this
specialization, even if their physical vanishing is established. -/
theorem cubic_functional_fails (a : Fin 448 → F)
    (ha : ∀ j, j.val / 16 % 7 < 5 → a j = 0) :
    (∑ j : Fin 448, a j * nullVector j) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val / 16 % 7 < 5
  · rw [ha j hj,zero_mul]
  · rw [null_cubic j (by omega),mul_zero]

end Brent.Paper2.Nonlinear.OddFunctional
