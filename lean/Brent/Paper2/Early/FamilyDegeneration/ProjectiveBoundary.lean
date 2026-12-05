import Brent.Paper2.Early.FamilyDegeneration.ChartResidue
import Brent.Paper2.Early.FamilyDegeneration.CrossTransport
import Brent.Paper2.Early.FamilyDegeneration.LwhWitnesses
import Brent.Paper2.Early.FamilyDegeneration.LoopData

/-! Projective separation of all 48 residual summands. The two-mode
criterion is exactly vanishing of all two-by-two coordinate wedges;
no assumption about distinct individual coordinates is used. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ProjectiveBoundary
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart (core modePair primCoord homCoord)
open Brent.Paper2.Early.FamilyDegeneration.CrossTransport
open Brent.Paper2.Early.FamilyDegeneration.ChartResidue (WedgeZero)
open scoped BigOperators
open Matrix

variable {F : Type*} [Field F]

abbrev Table (F : Type*) := Fin 48 → Fin 3 → V16 F
def Rel (x y : V16 F) : Prop := ∃ z : F, z ≠ 0 ∧ y = z • x

theorem rel_refl (x : V16 F) : Rel x x := ⟨1,one_ne_zero,(one_smul F x).symm⟩

theorem rel_symm {x y : V16 F} (h : Rel x y) : Rel y x := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  rw [e,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem rel_trans {x y z : V16 F} (h : Rel x y) (g : Rel y z) : Rel x z := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,f⟩ := g
  exact ⟨b*a,mul_ne_zero hb ha,by rw [f,e,smul_smul]⟩

theorem rel_nonzero {x y : V16 F} (h : Rel x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨a,ha,e⟩ := h
  intro hy
  apply hx
  calc
    x = a⁻¹ • y := by rw [e,smul_smul,inv_mul_cancel₀ ha,one_smul]
    _ = 0 := by rw [hy,smul_zero]

theorem rel_wedge {x y : V16 F} (h : Rel x y) : WedgeZero x y := by
  obtain ⟨a,_,e⟩ := h
  intro i j
  rw [e]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem nonzero_coordinate {x : V16 F} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  apply hx
  funext i
  exact h i

theorem wedge_rel {x y : V16 F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : WedgeZero x y) : Rel x y := by
  obtain ⟨i,hi⟩ := nonzero_coordinate hx
  have ha : y i ≠ 0 := by
    intro e
    apply hy
    funext j
    have h' := h i j
    rw [e,mul_zero,sub_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hi
  refine ⟨y i/x i,div_ne_zero ha hi,?_⟩
  funext j
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [hi]
  linear_combination h i j

theorem rel_map (M : M16 F) {x y : V16 F} (h : Rel x y) :
    Rel (M *ᵥ x) (M *ᵥ y) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,by rw [e,Matrix.mulVec_smul]⟩

theorem rel_unmap (M N : M16 F) (hNM : N*M=1) {x y : V16 F}
    (h : Rel (M *ᵥ x) (M *ᵥ y)) : Rel x y := by
  have e := rel_map N h
  simpa only [Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec] using e

theorem map_nonzero (M N : M16 F) (hNM : N*M=1) {x : V16 F}
    (hx : x ≠ 0) : M *ᵥ x ≠ 0 := by
  intro e
  apply hx
  have he := congrArg (fun v => N *ᵥ v) e
  simpa [Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec] using he

structure Good (X : Table F) : Prop where
  nonzero : ∀ s m, X s m ≠ 0
  separate : ∀ s r : Fin 48, s ≠ r → ∀ m n : Fin 3, m ≠ n →
    ¬ (Rel (X s m) (X r m) ∧ Rel (X s n) (X r n))

theorem good_projective {X Y : Table F} (hX : Good X)
    (h : ∀ s m, Rel (X s m) (Y s m)) : Good Y := by
  constructor
  · intro s m
    exact rel_nonzero (h s m) (hX.nonzero s m)
  · intro s r hsr m n hmn e
    exact hX.separate s r hsr m n hmn
      ⟨rel_trans (rel_trans (h s m) e.1) (rel_symm (h r m)),
       rel_trans (rel_trans (h s n) e.2) (rel_symm (h r n))⟩

theorem core_injective : Function.Injective core := by
  intro i j
  revert i j
  decide +kernel

theorem pair_covered (m n : Fin 3) (h : m ≠ n) :
    ∃ p : Fin 3, ((modePair p).1 = m ∧ (modePair p).2 = n) ∨
      ((modePair p).1 = n ∧ (modePair p).2 = m) := by
  revert h
  fin_cases m <;> fin_cases n <;> decide +kernel

theorem pairs_intersect (a b m n : Fin 3) (hab : a ≠ b) (hmn : m ≠ n) :
    a=m ∨ a=n ∨ b=m ∨ b=n := by
  revert hab hmn
  fin_cases a <;> fin_cases b <;> fin_cases m <;> fin_cases n <;> decide +kernel

/-- Extend the sorted core collision certificates to all distinct
term and mode orders. -/
theorem core_separate (V : Fin 16 → Fin 3 → V16 F)
    (hV : ∀ i j, i < j → ∀ p : Fin 3,
      ¬ (WedgeZero (V i (modePair p).1) (V j (modePair p).1) ∧
         WedgeZero (V i (modePair p).2) (V j (modePair p).2)))
    (i j : Fin 16) (hij : i ≠ j) (m n : Fin 3) (hmn : m ≠ n) :
    ¬ (Rel (V i m) (V j m) ∧ Rel (V i n) (V j n)) := by
  intro h
  obtain ⟨p,hp⟩ := pair_covered m n hmn
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · apply hV i j hlt p
    rcases hp with ⟨hm,hn⟩ | ⟨hn,hm⟩
    · rw [hm,hn]
      exact ⟨rel_wedge h.1,rel_wedge h.2⟩
    · rw [hn,hm]
      exact ⟨rel_wedge h.2,rel_wedge h.1⟩
  · apply hV j i hgt p
    rcases hp with ⟨hm,hn⟩ | ⟨hn,hm⟩
    · rw [hm,hn]
      exact ⟨rel_wedge (rel_symm h.1),rel_wedge (rel_symm h.2)⟩
    · rw [hn,hm]
      exact ⟨rel_wedge (rel_symm h.2),rel_wedge (rel_symm h.1)⟩

/-- Actual LWH vectors, with the original (nontransposed) third mode. -/
def base (t : F) : Table F :=
  fun s m a => eval t (factor Brent.Paper2.Early.RationalFamilies.Lwh.family m
    (PrimitiveChart.entry a) s)/eval t Brent.Paper2.Early.RationalFamilies.Lwh.family.den

theorem entry_eq (a : Fin 16) : PrimitiveChart.entry a = Frames.entry a := by
  fin_cases a <;> rfl

theorem base_wedge (t : F) (ht : t ≠ 0) (h2 : (2:F) ≠ 0)
    (s r : Fin 48) (hsr : s < r) (m : Fin 3) :
    ∃ a b : Fin 16, base t s m a * base t r m b -
      base t s m b * base t r m a ≠ 0 := by
  obtain ⟨a,b,h⟩ := Brent.Paper2.Early.FamilyDegeneration.Lwh.modeWedge_nonzero t ht h2 m s r hsr
  refine ⟨Frames.index a.1 a.2,Frames.index b.1 b.2,?_⟩
  simpa [base,entry_eq,Frames.entry_index,Brent.Paper2.Early.FamilyDegeneration.Lwh.modePoint] using h

theorem base_good (t : F) (ht : t ≠ 0) (h2 : (2:F) ≠ 0) : Good (base t) := by
  constructor
  · intro s m e
    let r : Fin 48 := if s=0 then 1 else 0
    have hsr : s ≠ r := by
      by_cases h : s=0 <;> simp [r,h]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · obtain ⟨a,b,h⟩ := base_wedge t ht h2 s r hlt m
      rw [e] at h
      exact h (by simp)
    · obtain ⟨a,b,h⟩ := base_wedge t ht h2 r s hgt m
      rw [e] at h
      exact h (by simp)
  · intro s r hsr m n hmn h
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · obtain ⟨a,b,hne⟩ := base_wedge t ht h2 s r hlt m
      exact hne (rel_wedge h.1 a b)
    · obtain ⟨a,b,hne⟩ := base_wedge t ht h2 r s hgt m
      exact hne (rel_wedge (rel_symm h.1) a b)

section Surface
variable [CharZero F]

theorem base_eq_lwhVec (t : F) (s : Fin 48) (m : Fin 3) :
    base t s m = lwhVec t s m := rfl

theorem omitted_hom_eq (D : CrossData) (C : CrossCertified D)
    (s : Fin 16) (hs : core s ∉ D.support) (m : Fin 3) (h : F) :
    homCoord D.chart (0:F) s m = primCoord D.chart h s m := by
  funext a
  have hc := C.omitted s hs m a
  have hd : (D.chart.primitive s m a).length ≤ 1 := by
    have e := C.chart.degrees s m a
    change (D.chart.primitive s m a).length ≤ D.chart.degree s m+1 at e
    rw [hc.2.2.2] at e
    exact e
  unfold homCoord primCoord
  rw [hc.2.2.2]
  generalize hp : D.chart.primitive s m a = p at hd ⊢
  cases p with
  | nil => simp [PrimitiveChart.reverseHom,eval]
  | cons x q =>
    have hq : q = [] := by
      apply List.length_eq_zero.mp
      simp at hd
      omega
    subst q
    simp [PrimitiveChart.reverseHom,eval]

theorem omitted_rel (D : CrossData) (C : CrossCertified D)
    (V : Fin 16 → Fin 3 → V16 F)
    (hV : (∃ h : F, V=primCoord D.chart h) ∨ V=homCoord D.chart (0:F))
    (t : F) (ht : t ≠ 0) (s : Fin 16) (hs : core s ∉ D.support) (m : Fin 3) :
    Rel (V s m) (pullback (D.maps m) t (core s) m) := by
  rcases hV with ⟨h,rfl⟩ | rfl
  · exact omitted_projective D C t h ht s hs m
  · rw [omitted_hom_eq D C s hs m 0]
    exact omitted_projective D C t 0 ht s hs m

theorem moving_dot_zero (D : CrossData) (C : CrossCertified D)
    (V : Fin 16 → Fin 3 → V16 F)
    (hV : (∃ h : F, V=primCoord D.chart h) ∨ V=homCoord D.chart (0:F))
    (s : Fin 16) (hs : core s ∈ D.support) (m : Fin 3) (i : Fin 8) :
    dot (D.covector m i) (V s m)=0 := by
  rcases hV with ⟨h,rfl⟩ | rfl
  · exact dot_primitive_zero D C h s hs m i
  · exact dot_infinity_zero D C s hs m i

/-- All fixed-fixed, core-core, and moving-outsider pairs are separated.
The moving term hypothesis is its actual transported projective limit;
the fixed term hypothesis is its actual residual LWH factor. -/
theorem good_surface (D : CrossData) (C : CrossCertified D)
    (hS : D.support ⊆ coreSet) (t : F) (ht : t ≠ 0)
    (V : Fin 16 → Fin 3 → V16 F)
    (hV : (∃ h : F, V=primCoord D.chart h) ∨ V=homCoord D.chart (0:F))
    (hPrim : ∀ i m, ∃ a, V i m a ≠ 0)
    (hPair : ∀ i j, i < j → ∀ p : Fin 3,
      ¬ (WedgeZero (V i (modePair p).1) (V j (modePair p).1) ∧
         WedgeZero (V i (modePair p).2) (V j (modePair p).2)))
    (Y : Table F)
    (hFix : ∀ s, s ∉ D.support → ∀ m, Rel (base t s m) (Y s m))
    (hMove : ∀ i, core i ∈ D.support → ∀ m,
      Rel (forward (D.maps m) t *ᵥ V i m) (Y (core i) m)) :
    Good Y := by
  have hBase := base_good t ht (by norm_num)
  have hCore (i : Fin 16) (m : Fin 3) :
      Rel (V i m) (backward (D.maps m) t *ᵥ Y (core i) m) := by
    by_cases hs : core i ∈ D.support
    · have e := rel_map (backward (D.maps m) t) (hMove i hs m)
      simpa only [Matrix.mulVec_mulVec,backward_forward _ (C.maps m) t ht,
        Matrix.one_mulVec] using e
    · have e := omitted_rel D C V hV t ht i hs m
      have f := rel_map (backward (D.maps m) t) (hFix (core i) hs m)
      exact rel_trans e (by simpa only [base_eq_lwhVec,pullback] using f)
  have hOutside (i : Fin 16) (hi : core i ∈ D.support)
      (s : Fin 48) (hs : s ∉ coreSet) (j : Fin 2) :
      ¬ Rel (Y (core i) (D.outside s j).mode) (Y s (D.outside s j).mode) := by
    let w := D.outside s j
    have hs' : s ∉ D.support := fun e => hs (hS e)
    intro e
    have e' := rel_map (backward (D.maps w.mode) t) e
    have f := rel_map (backward (D.maps w.mode) t) (hFix s hs' w.mode)
    have rel := rel_trans (rel_trans (hCore i w.mode) e') (rel_symm f)
    have hzero := moving_dot_zero D C V hV i hi w.mode w.covector
    have hne := outside_dot_nonzero D C t ht s hs j
    have rel' : Rel (V i w.mode) (pullback (D.maps w.mode) t s w.mode) := by
      simpa only [base_eq_lwhVec,pullback] using rel
    obtain ⟨z,_,hz⟩ := rel'
    exact covector_excludes_proportional _ _ _ hzero hne ⟨z,hz⟩
  have hMovingPair (i : Fin 16) (hi : core i ∈ D.support)
      (s : Fin 48) (hs : core i ≠ s) (m n : Fin 3) (hmn : m ≠ n) :
      ¬ (Rel (Y (core i) m) (Y s m) ∧ Rel (Y (core i) n) (Y s n)) := by
    intro e
    by_cases hsc : s ∈ coreSet
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hsc
      have hij : i ≠ j := by intro h; exact hs (h.symm ▸ hj)
      subst s
      apply core_separate V hPair i j hij m n hmn
      constructor
      · exact rel_trans (rel_trans (hCore i m) (rel_map _ e.1))
          (rel_symm (hCore j m))
      · exact rel_trans (rel_trans (hCore i n) (rel_map _ e.2))
          (rel_symm (hCore j n))
    · have hd := C.outsideModes s hsc
      rcases pairs_intersect (D.outside s 0).mode (D.outside s 1).mode m n hd hmn with h|h|h|h
      · exact hOutside i hi s hsc 0 (by rw [h]; exact e.1)
      · exact hOutside i hi s hsc 0 (by rw [h]; exact e.2)
      · exact hOutside i hi s hsc 1 (by rw [h]; exact e.1)
      · exact hOutside i hi s hsc 1 (by rw [h]; exact e.2)
  constructor
  · intro s m
    by_cases hs : s ∈ D.support
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hS hs)
      subst s
      have hn : V i m ≠ 0 := by
        obtain ⟨a,ha⟩ := hPrim i m
        intro e
        exact ha (by rw [e]; rfl)
      exact rel_nonzero (hMove i hs m)
        (map_nonzero _ _ (backward_forward _ (C.maps m) t ht) hn)
    · exact rel_nonzero (hFix s hs m) (hBase.nonzero s m)
  · intro s r hsr m n hmn e
    by_cases hs : s ∈ D.support
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hS hs)
      subst s
      exact hMovingPair i hs r hsr m n hmn e
    · by_cases hr : r ∈ D.support
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hS hr)
        subst r
        exact hMovingPair j hr s hsr.symm m n hmn
          ⟨rel_symm e.1,rel_symm e.2⟩
      · exact hBase.separate s r hsr m n hmn
          ⟨rel_trans (rel_trans (hFix s hs m) e.1) (rel_symm (hFix r hr m)),
           rel_trans (rel_trans (hFix s hs n) e.2) (rel_symm (hFix r hr n))⟩

end Surface
end Brent.Paper2.Early.FamilyDegeneration.ProjectiveBoundary
