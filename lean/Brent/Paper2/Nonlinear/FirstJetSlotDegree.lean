import Brent.Paper2.Nonlinear.FirstJetSlotRemainder
import Brent.Paper2.Nonlinear.DonorDivisionSourceDegree

/-! Separate quartic source degree of the original slot remainder.
The integer sample coefficients depend only on the graph coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
open PhysicalSource FirstJetSlots
open DonorResolventSourceDegree DonorDivisionSourceDegree QuarticMatrixSampling
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem quartic_sub {V : Type*} [AddCommGroup V] [Module K V]
    {f g : K → V} (hf : Quartic f) (hg : Quartic g) :
    Quartic (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    quartic_add hf (quartic_smul (-1 : K) hg)

private theorem quartic_neg_argument {V : Type*} [AddCommGroup V] [Module K V]
    {f : K → V} (hf : Quartic f) : Quartic (fun x => f (-x)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨![c 0,-c 1,c 2,-c 3,c 4],?_⟩
  intro x
  rw [hc (-x)]
  simp [quartic,smul_add,smul_neg,neg_smul] <;> module

private theorem quartic_entry {m n : Type*} {f : K → Matrix m n K}
    (hf : Quartic f) (i : m) (j : n) : Quartic (fun x => f x i j) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k i j,?_⟩
  intro x
  rw [hc x]
  simp only [quartic,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem word_first_quartic (p : Base K) (d : Fin 2) (h : Fin 4) :
    Quartic (fun s => word (sourceAt p s p.r) d h) :=
  quartic_of_mul (quotient_first_quadratic p d) (pencil_first p h)

theorem difference_first_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun s => difference (sourceAt p s p.r) d h i) := by
  have hf : Quartic (fun s => word (flip (sourceAt p s p.r)) d h i i) :=
    quartic_entry (quartic_neg_argument (word_first_quartic (flip p) d h)) i i
  exact quartic_sub (quartic_entry (word_first_quartic p d h) i i) hf

theorem slots_first_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun s => s*p.r*
      (∑ j : Fin 4,slot (sourceAt p s p.r) j*zslot (sourceAt p s p.r) d h i j)) := by
  refine ⟨![0,p.r^2*zslot p d h i 0,
    p.r*zslot p d h i 1+p.r^3*zslot p d h i 2,
    p.r^2*zslot p d h i 3,0],?_⟩
  intro s
  simp_rw [zslot_sourceAt]
  simp [quartic,slot,sourceAt,Fin.sum_univ_four,smul_eq_mul] <;> ring

theorem residue_first_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun s => residue (sourceAt p s p.r) d h i) := by
  simpa only [residue,smul_eq_mul] using
    quartic_sub (quartic_smul (12 : K) (difference_first_quartic p d h i))
      (slots_first_quartic p d h i)

theorem word_second_quartic (p : Base K) (d : Fin 2) (h : Fin 4) :
    Quartic (fun r => word (sourceAt p p.s r) d h) :=
  quartic_of_mul (quotient_second_quadratic p d) (pencil_second p h)

theorem difference_second_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun r => difference (sourceAt p p.s r) d h i) := by
  have hf : Quartic (fun r => word (flip (sourceAt p p.s r)) d h i i) :=
    quartic_entry (quartic_neg_argument (word_second_quartic (flip p) d h)) i i
  exact quartic_sub (quartic_entry (word_second_quartic p d h) i i) hf

theorem slots_second_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun r => p.s*r*
      (∑ j : Fin 4,slot (sourceAt p p.s r) j*zslot (sourceAt p p.s r) d h i j)) := by
  refine ⟨![0,p.s^2*zslot p d h i 1,
    p.s*zslot p d h i 0+p.s^3*zslot p d h i 3,
    p.s^2*zslot p d h i 2,0],?_⟩
  intro r
  simp_rw [zslot_sourceAt]
  simp [quartic,slot,sourceAt,Fin.sum_univ_four,smul_eq_mul] <;> ring

theorem residue_second_quartic (p : Base K) (d : Fin 2) (h i : Fin 4) :
    Quartic (fun r => residue (sourceAt p p.s r) d h i) := by
  simpa only [residue,smul_eq_mul] using
    quartic_sub (quartic_smul (12 : K) (difference_second_quartic p d h i))
      (slots_second_quartic p d h i)

theorem residue_zero_of_grid (p : Base K) (d : Fin 2) (h i : Fin 4)
    (hz : ∀ a b : Fin 5,residue (sourceAt p (nodes a) (nodes b)) d h i=0) :
    residue p d h i=0 := by
  have hx (r : K) : Quartic (fun s => residue (sourceAt p s r) d h i) :=
    residue_first_quartic (sourceAt p p.s r) d h i
  have hy (s : K) : Quartic (fun r => residue (sourceAt p s r) d h i) :=
    residue_second_quartic (sourceAt p s p.r) d h i
  have he := zero_of_separate_quartic
    (fun s r => residue (sourceAt p s r) d h i) hx hy hz p.s p.r
  simpa only [sourceAt_self] using he

end Brent.Paper2.Nonlinear.Receiving.FirstJetSlotRemainder
