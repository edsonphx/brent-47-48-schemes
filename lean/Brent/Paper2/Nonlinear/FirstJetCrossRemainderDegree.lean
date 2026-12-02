import Brent.Paper2.Nonlinear.FirstJetCrossRemainderData
import Brent.Paper2.Nonlinear.DonorEvenResolventSourceDegree

/-! Exact separate source degree of the reduced first-jet cross remainder. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource GraphReflection FirstJetGraphDirections
open FirstJetSlots FirstJetTraceEta DonorDivisionPolynomial
open DonorResolventSourceDegree DonorDivisionSourceDegree QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem quadratic_sub {V : Type*} [AddCommGroup V] [Module K V]
    {f g : K → V} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    quadratic_add hf (quadratic_smul (-1 : K) hg)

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

theorem etaLinear_first (p : Base K) :
    Quadratic (fun x => etaLinearForm (sourceAt p x p.r)) := by
  exact quadratic_sub
    (quadratic_add
      (quadratic_smul (p.A*(p.z+1)^2) (DonorEvenResolvent.etaDen_first p))
      (quadratic_entry (eta_first p) 0 1))
    (quadratic_smul p.A (quadratic_entry (eta_first p) 1 0))

private theorem evenMix_first (p : Base K) (M : M2 (K:=K)) (h : Fin 2) :
    Quadratic (fun x => evenMix (sourceAt p x p.r) M h) :=
  quadratic_add (quadratic_smul (M h 0) (pencil_first p 0))
    (quadratic_smul (M h 1) (pencil_first p 1))

private theorem oddMix_first (p : Base K) (M : M2 (K:=K)) (h : Fin 2) :
    Quadratic (fun x => mix (sourceAt p x p.r) M h) :=
  quadratic_add (quadratic_smul (M h 0) (pencil_first p 2))
    (quadratic_smul (M h 1) (pencil_first p 3))

private theorem sourceAction_first (p : Base K) :
    Quadratic (fun x => sourceAction (sourceAt p x p.r)) :=
  quadratic_smul (p.A*p.w) (quotient_first_quadratic p 0)

theorem evenCore_first (p : Base K) (h : Fin 2) :
    Quartic (fun x => evenCore (sourceAt p x p.r) h) := by
  simpa only [evenCore,smul_smul] using quartic_add
    (quartic_smul (2*p.z*(p.z+1))
      (quartic_of_mul (sourceAction_first p)
        (evenMix_first p (evenDirection p) h)))
    (quartic_smul (p.z+2)
      (quartic_of_smul (etaLinear_first p) (evenMix_first p (VN p) h)))

theorem oddCore_first (p : Base K) (h : Fin 2) :
    Quartic (fun x => oddCore (sourceAt p x p.r) h) := by
  simpa only [oddCore,smul_smul] using quartic_sub
    (quartic_smul (2*p.z*(p.z+1)^2)
      (quartic_of_mul (sourceAction_first p)
        (oddMix_first p (oddDirection p) h)))
    (quartic_smul (p.z+2)
      (quartic_of_smul (etaLinear_first p)
        (oddMix_first p (adj (NN p)) h)))

theorem remainder_first_quartic (p : Base K) (h : Fin 2) (i j : Fin 4) :
    Quartic (fun x => remainder (sourceAt p x p.r) h i j) := by
  have he0 := quartic_entry (evenCore_first p 0) i j
  have he1 := quartic_entry (evenCore_first p 1) i j
  have ho := quartic_entry (oddCore_first p h) i j
  have hf0 : Quartic (fun x => evenCore (flip (sourceAt p x p.r)) 0 i j) :=
    quartic_entry (quartic_neg_argument (evenCore_first (flip p) 0)) i j
  have hf1 : Quartic (fun x => evenCore (flip (sourceAt p x p.r)) 1 i j) :=
    quartic_entry (quartic_neg_argument (evenCore_first (flip p) 1)) i j
  exact quartic_add
    (quartic_smul
      (graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i) ho)
    (quartic_smul (p.z+1)
      (quartic_sub
        (quartic_smul (graphEntry p (Fin.ofNat 4 (h.val+2)) j)
          (quartic_sub (quartic_smul (graphEntry p 1 i) he0)
            (quartic_smul (graphEntry p 0 i) he1)))
        (quartic_smul (graphEntry p (Fin.ofNat 4 (h.val+2)) i)
          (quartic_sub (quartic_smul (graphEntry p 1 j) hf0)
            (quartic_smul (graphEntry p 0 j) hf1)))))

theorem etaLinear_second (p : Base K) :
    Quadratic (fun x => etaLinearForm (sourceAt p p.s x)) := by
  exact quadratic_sub
    (quadratic_add
      (quadratic_smul (p.A*(p.z+1)^2) (DonorEvenResolvent.etaDen_second p))
      (quadratic_entry (eta_second p) 0 1))
    (quadratic_smul p.A (quadratic_entry (eta_second p) 1 0))

private theorem evenMix_second (p : Base K) (M : M2 (K:=K)) (h : Fin 2) :
    Quadratic (fun x => evenMix (sourceAt p p.s x) M h) :=
  quadratic_add (quadratic_smul (M h 0) (pencil_second p 0))
    (quadratic_smul (M h 1) (pencil_second p 1))

private theorem oddMix_second (p : Base K) (M : M2 (K:=K)) (h : Fin 2) :
    Quadratic (fun x => mix (sourceAt p p.s x) M h) :=
  quadratic_add (quadratic_smul (M h 0) (pencil_second p 2))
    (quadratic_smul (M h 1) (pencil_second p 3))

private theorem sourceAction_second (p : Base K) :
    Quadratic (fun x => sourceAction (sourceAt p p.s x)) :=
  quadratic_smul (p.A*p.w) (quotient_second_quadratic p 0)

theorem evenCore_second (p : Base K) (h : Fin 2) :
    Quartic (fun x => evenCore (sourceAt p p.s x) h) := by
  simpa only [evenCore,smul_smul] using quartic_add
    (quartic_smul (2*p.z*(p.z+1))
      (quartic_of_mul (sourceAction_second p)
        (evenMix_second p (evenDirection p) h)))
    (quartic_smul (p.z+2)
      (quartic_of_smul (etaLinear_second p) (evenMix_second p (VN p) h)))

theorem oddCore_second (p : Base K) (h : Fin 2) :
    Quartic (fun x => oddCore (sourceAt p p.s x) h) := by
  simpa only [oddCore,smul_smul] using quartic_sub
    (quartic_smul (2*p.z*(p.z+1)^2)
      (quartic_of_mul (sourceAction_second p)
        (oddMix_second p (oddDirection p) h)))
    (quartic_smul (p.z+2)
      (quartic_of_smul (etaLinear_second p)
        (oddMix_second p (adj (NN p)) h)))

theorem remainder_second_quartic (p : Base K) (h : Fin 2) (i j : Fin 4) :
    Quartic (fun x => remainder (sourceAt p p.s x) h i j) := by
  have he0 := quartic_entry (evenCore_second p 0) i j
  have he1 := quartic_entry (evenCore_second p 1) i j
  have ho := quartic_entry (oddCore_second p h) i j
  have hf0 : Quartic (fun x => evenCore (flip (sourceAt p p.s x)) 0 i j) :=
    quartic_entry (quartic_neg_argument (evenCore_second (flip p) 0)) i j
  have hf1 : Quartic (fun x => evenCore (flip (sourceAt p p.s x)) 1 i j) :=
    quartic_entry (quartic_neg_argument (evenCore_second (flip p) 1)) i j
  exact quartic_add
    (quartic_smul
      (graphEntry p 0 i*graphEntry p 1 j-graphEntry p 0 j*graphEntry p 1 i) ho)
    (quartic_smul (p.z+1)
      (quartic_sub
        (quartic_smul (graphEntry p (Fin.ofNat 4 (h.val+2)) j)
          (quartic_sub (quartic_smul (graphEntry p 1 i) he0)
            (quartic_smul (graphEntry p 0 i) he1)))
        (quartic_smul (graphEntry p (Fin.ofNat 4 (h.val+2)) i)
          (quartic_sub (quartic_smul (graphEntry p 1 j) hf0)
            (quartic_smul (graphEntry p 0 j) hf1)))))

theorem remainder_zero_of_grid (p : Base K) (h : Fin 2) (i j : Fin 4)
    (hq : ∀ a b : Fin 5, remainder (sourceAt p (nodes a) (nodes b)) h i j=0) :
    remainder p h i j=0 := by
  have hx (r : K) : Quartic (fun s => remainder (sourceAt p s r) h i j) :=
    remainder_first_quartic (sourceAt p p.s r) h i j
  have hy (s : K) : Quartic (fun r => remainder (sourceAt p s r) h i j) :=
    remainder_second_quartic (sourceAt p s p.r) h i j
  have hz := zero_of_separate_quartic
    (fun s r => remainder (sourceAt p s r) h i j) hx hy hq p.s p.r
  simpa only [sourceAt_self] using hz

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
