import Brent.Paper2.Residual.RelativeSpectralCoordinates

/-!
Centered coordinates of the actual graded spectral chart. The
input is a regular pair of physical aggregates. Its reference and
generator are extracted from slices 4 and 6, and each of the six
retained coefficient vectors is computed from the first four
packed rows. All 176 chart coordinates are thereby determined.

Commutation and grading of the physical aggregates remain the
nonlinear theorem's inputs. This module derives their spectral
expansion and the all-orders polynomial chart equality.
-/
namespace Brent.Paper2.Residual.RelativeCenteredPair

open scoped BigOperators
open Nonlinear RegularAt RelativeSpectralCoordinates
open Spectral.TransferJacobian (row col elementary)
open RationalAnchor (I parity retained)

abbrev Mat (R : Type*) := Matrix I I R
def grade (k : I) : Fin 2 := ⟨parity k,by
  change k.val/2%2<2
  omega⟩

def slot (i j : I) : Fin 32 := ⟨4*i.val+j.val%4,by
  have := i.isLt
  omega⟩

theorem slot_row (i j : I) : row (slot i j)=i := by
  apply Fin.ext
  simp [slot,row,Fin.ofNat]
  omega

theorem slot_col (e : Fin 2) (i j : I)
    (h : (i.val/4+j.val/4)%2=e.val) : col e.val (slot i j)=j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have he := e.isLt
  simp [slot,col,Fin.ofNat]
  omega

theorem row_col_injective (e : Fin 2) (p q : Fin 32)
    (hr : row p=row q) (hc : col e.val p=col e.val q) : p=q := by
  have h₁ := congrArg Fin.val hr
  have h₂ := congrArg Fin.val hc
  have hp := p.isLt
  have hq := q.isLt
  simp [row,col,Fin.ofNat] at h₁ h₂
  apply Fin.ext
  omega

theorem row_col_grade (e : Fin 2) (p : Fin 32) :
    ((row p).val/4+(col e.val p).val/4)%2=e.val := by
  have hp := p.isLt
  have he := e.isLt
  simp [row,col,Fin.ofNat]
  omega

theorem graded_expansion {K : Type*} [CommRing K] (e : Fin 2)
    (A : Mat K) (hA : Graded e.val A) :
    (∑ j : Fin 32,A (row j) (col e.val j) • elementary e.val j)=A := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,elementary]
  by_cases hg : (i.val/4+j.val/4)%2=e.val
  · rw [Finset.sum_eq_single (slot i j)]
    · simp [slot_row,slot_col e i j hg]
    · intro p _ hp
      by_cases he : i=row p ∧ j=col e.val p
      · exfalso
        apply hp
        exact row_col_injective e p (slot i j)
          (he.1.symm.trans (slot_row i j).symm)
          (he.2.symm.trans (slot_col e i j hg).symm)
      · simp [he]
    · simp
  · rw [hA i j hg]
    apply Finset.sum_eq_zero
    intro p _
    have he : ¬ (i=row p ∧ j=col e.val p) := by
      rintro ⟨rfl,rfl⟩
      exact hg (row_col_grade e p)
    simp [he]

theorem graded_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {e : Nat} {A : Mat R} (h : Graded e A) :
    Graded e (A.map f) := by
  intro i j hij
  simp [h i j hij]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_ref_grade (g : Fin 2) : Graded 0 (RationalAnchor.ref g) := by
  have h : ∀ i j : I, (i.val/4+j.val/4)%2≠0 →
      RationalAnchor.ref g i j=0 := by fin_cases g <;> decide +kernel
  exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_gen_grade (g : Fin 2) : Graded 1 (RationalAnchor.gen g) := by
  have h : ∀ i j : I, (i.val/4+j.val/4)%2≠1 →
      RationalAnchor.gen g i j=0 := by fin_cases g <;> decide +kernel
  exact h

theorem anchor_ref_nonzero (g : Fin 2) : (RationalAnchor.ref g).det≠0 :=
  InverseReplay.det_nonzero _ (Matrix.ext (RationalAnchor.reference_units g))

section Field
variable {K : Type*} [Field K] [DecidableEq K]

def reference (T : Fin 2 → I → Mat K) (g : Fin 2) : Mat K := T g 4

def generator (T : Fin 2 → I → Mat K) (g : Fin 2) : Mat K :=
  T g 6*Receiving.inv (reference T g)

noncomputable def coefficient (T : Fin 2 → I → Mat K)
    (g : Fin 2) (k : I) : Fin 4 → K :=
  recovered (generator T g) (reference T g) (T g k) (grade k)

theorem reference_anchor (g : Fin 2) :
    reference RationalAnchor.T g=RationalAnchor.ref g := rfl

theorem generator_anchor (g : Fin 2) :
    generator RationalAnchor.T g=RationalAnchor.gen g := by
  simp [generator,reference,RationalAnchor.gen,RationalAnchor.ref,Receiving.cache_eq]

theorem coefficient_anchor (g : Fin 2) (k : I) :
    coefficient RationalAnchor.T g k=RationalAnchor.coefficients g k := by
  rw [coefficient,generator_anchor,reference_anchor,recovered,rowBasis_anchor]
  congr 1
  funext i
  simp only [rowData,RationalAnchor.packed,grade]
  fin_cases k <;> fin_cases i <;> rfl

end Field

section Source
variable {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
variable (C : Context R K)

/-- This is the interface to nonlinear compatibility: genuine
physical slices with their exact residues, and normalized
commutators. No spectral coefficients are supplied as hypotheses. -/
structure RegularPair where
  T : Fin 2 → I → Mat K
  regular : ∀ g k, MatAt C (T g k) (RationalAnchor.T g k)
  graded : ∀ g k, Graded (parity k) (T g k)
  genGrade : ∀ g, Graded 1 (generator T g)
  commutes : ∀ g k, Commute (generator T g)
    (T g k*Receiving.inv (reference T g))

variable (P : RegularPair C)

theorem ref_regular (g : Fin 2) :
    MatAt C (reference P.T g) (RationalAnchor.ref g) :=
  P.regular g 4

theorem gen_regular (g : Fin 2) :
    MatAt C (generator P.T g) (RationalAnchor.gen g) := by
  rw [← generator_anchor g]
  exact matrix_mul C (P.regular g 6)
    (matrix_inv C (ref_regular C P g) (anchor_ref_nonzero g))

theorem ref_nonzero (g : Fin 2) : (reference P.T g).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular C (ref_regular C P g) (anchor_ref_nonzero g))).ne_zero

theorem cyclic_unit (g : Fin 2) : IsUnit (krylov (generator P.T g)) :=
  det_unit_of_regular C (krylov_regular C (gen_regular C P g))
    (krylov_anchor_nonzero g)

theorem basis_nonzero (g e : Fin 2) :
    (rowBasis (generator P.T g) (reference P.T g) e).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (det_unit_of_regular C
    (rowBasis_regular C (gen_regular C P g) (ref_regular C P g) e)
    (rowBasis_anchor_nonzero g e))).ne_zero

theorem coeff_regular (g : Fin 2) (k : I) (l : Fin 4) :
    At C (coefficient P.T g k l) (RationalAnchor.coefficients g k l) := by
  rw [← coefficient_anchor g k]
  unfold coefficient
  rw [generator_anchor,reference_anchor]
  exact recovered_regular C (gen_regular C P g) (ref_regular C P g)
    (P.regular g k) (grade k) (rowBasis_anchor_nonzero g (grade k)) l

theorem expansion (g : Fin 2) (k : I) :
    P.T g k=∑ l : Fin 4,coefficient P.T g k l •
      (generator P.T g^(2*l.val+parity k)*reference P.T g) :=
  recovered_slice _ _ _ (grade k) (P.genGrade g)
    (P.graded g 4) (P.graded g k) (ref_nonzero C P g)
    (cyclic_unit C P g) (P.commutes g k) (basis_nonzero C P g (grade k))

variable (f : Rat →+* R) (hf : C.mark.comp f=RingHom.id Rat)

def localCoordinate (g : Fin 2) (j : Fin 88) : R :=
  if h : j.val<32 then
    let i : Fin 32 := ⟨j.val,h⟩
    RegularAt.lift C (ref_regular C P g (row i) (col 0 i))-
      f (RationalAnchor.ref g (row i) (col 0 i))
  else if h' : j.val<64 then
    let i : Fin 32 := ⟨j.val-32,by omega⟩
    RegularAt.lift C (gen_regular C P g (row i) (col 1 i))-
      f (RationalAnchor.gen g (row i) (col 1 i))
  else
    let k := retained (Fin.ofNat 6 ((j.val-64)/4))
    let l : Fin 4 := Fin.ofNat 4 ((j.val-64)%4)
    RegularAt.lift C (coeff_regular C P g k l)-
      f (RationalAnchor.coefficients g k l)

noncomputable def centered (j : Fin 176) : R :=
  localCoordinate C P f (Fin.ofNat 2 (j.val/88)) (Fin.ofNat 88 j.val)

theorem localCoordinate_mark (g : Fin 2) (j : Fin 88) :
    C.mark (localCoordinate C P f g j)=0 := by
  have hm (q : Rat) : C.mark (f q)=q := DFunLike.congr_fun hf q
  unfold localCoordinate
  split
  · simp only [map_sub,RegularAt.lift_mark,hm,sub_self]
  · split <;> simp only [map_sub,RegularAt.lift_mark,hm,sub_self]

theorem centered_mark (j : Fin 176) : C.mark (centered C P f j)=0 :=
  localCoordinate_mark C P f hf _ _

theorem centered_index (g : Fin 2) (j : Fin 88) :
    centered C P f (RelativePairChart.index g j)=localCoordinate C P f g j := by
  have hg : Fin.ofNat 2 ((RelativePairChart.index g j).val/88)=g := by
    apply Fin.ext
    have := g.isLt
    have := j.isLt
    simp [RelativePairChart.index,Fin.ofNat]
    omega
  have hj : Fin.ofNat 88 (RelativePairChart.index g j).val=j := by
    apply Fin.ext
    have := j.isLt
    simp [RelativePairChart.index,Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [centered,hg,hj]

theorem ref_centered (g : Fin 2) :
    RelativePairChart.ref (C.emb.comp f) (C.emb ∘ centered C P f) g=
      reference P.T g := by
  unfold RelativePairChart.ref
  have he (j : Fin 32) :
      C.emb (centered C P f (RelativePairChart.index g ⟨j.val,by omega⟩))=
        (reference P.T g-(RationalAnchor.ref g).map (C.emb.comp f))
          (row j) (col 0 j) := by
    rw [centered_index,localCoordinate,dif_pos j.isLt,map_sub,RegularAt.lift_emb]
    rfl
  simp only [Function.comp_apply,he]
  have hgrade : Graded 0
      (reference P.T g-(RationalAnchor.ref g).map (C.emb.comp f)) :=
    graded_sub (P.graded g 4) (graded_map _ (anchor_ref_grade g))
  rw [graded_expansion (0 : Fin 2) _ hgrade]
  abel

theorem gen_centered (g : Fin 2) :
    RelativePairChart.gen (C.emb.comp f) (C.emb ∘ centered C P f) g=
      generator P.T g := by
  unfold RelativePairChart.gen
  have he (j : Fin 32) :
      C.emb (centered C P f (RelativePairChart.index g ⟨32+j.val,by omega⟩))=
        (generator P.T g-(RationalAnchor.gen g).map (C.emb.comp f))
          (row j) (col 1 j) := by
    rw [centered_index,localCoordinate,dif_neg (by omega),dif_pos (by omega),
      map_sub,RegularAt.lift_emb]
    have hj : (32+j.val-32 : Nat)=j.val := by omega
    simp only [hj,Matrix.sub_apply,Matrix.map_apply,RingHom.comp_apply]
  simp only [Function.comp_apply,he]
  have hgrade : Graded 1
      (generator P.T g-(RationalAnchor.gen g).map (C.emb.comp f)) :=
    graded_sub (P.genGrade g) (graded_map _ (anchor_gen_grade g))
  rw [graded_expansion (1 : Fin 2) _ hgrade]
  abel

theorem retained_injective : Function.Injective retained := by decide

theorem weight_retained (g : Fin 2) (k : Fin 6) (l : Fin 4) :
    RelativePairChart.weight (C.emb.comp f) (C.emb ∘ centered C P f)
      g (retained k) l=coefficient P.T g (retained k) l := by
  unfold RelativePairChart.weight
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
    simp only [Function.comp_apply,centered_index,localCoordinate,
      dif_neg (by have := k.isLt; have := l.isLt; omega : ¬64+4*k.val+l.val<32),
      dif_neg (by have := k.isLt; have := l.isLt; omega : ¬64+4*k.val+l.val<64)]
    have hk : Fin.ofNat 6 ((64+4*k.val+l.val-64)/4)=k := by
      apply Fin.ext
      have := k.isLt
      have := l.isLt
      simp [Fin.ofNat]
      omega
    have hl : Fin.ofNat 4 ((64+4*k.val+l.val-64)%4)=l := by
      apply Fin.ext
      have := l.isLt
      simp [Fin.ofNat]
      omega
    rw [hk,hl,map_sub,RegularAt.lift_emb]
    simp only [RingHom.comp_apply]
    abel
  · intro j _ hj
    rw [if_neg (fun he => hj (retained_injective he))]
  · simp

theorem retained_not_four : ∀ k : Fin 6, retained k≠4 := by decide
theorem retained_not_six : ∀ k : Fin 6, retained k≠6 := by decide
theorem retained_cover (k : I) :
    k=4 ∨ k=6 ∨ ∃ j : Fin 6,retained j=k := by
  fin_cases k <;> decide

theorem pair_centered (g : Fin 2) (k : I) :
    RelativePairChart.pair (C.emb.comp f) (C.emb ∘ centered C P f) g k=P.T g k := by
  unfold RelativePairChart.pair
  rw [ref_centered,gen_centered]
  rcases retained_cover k with h|h|⟨j,rfl⟩
  · subst k
    simp [RelativePairChart.weight,retained_not_four,fixed_weights_four,
      reference,parity,ActualAnchor.parity]
  · subst k
    simp [RelativePairChart.weight,retained_not_six,fixed_weights_six,
      generator,reference,parity,ActualAnchor.parity,
      Matrix.mul_assoc,Receiving.inv_left _ (ref_nonzero C P g)]
  · simp only [weight_retained]
    exact (expansion C P g (retained j)).symm

/-- The polynomial chart in the regular ring has the same full
physical tensors as the input, after embedding. -/
theorem chart_pair_emb (g : Fin 2) (k : I) :
    (RelativePairChart.pair f (centered C P f) g k).map C.emb=P.T g k := by
  rw [RelativePairChart.map_pair,pair_centered]

theorem chart_total_emb (i : Fin 256) :
    C.emb (RelativePairChart.packedTotal f (centered C P f) i)=
      let k := Fin.ofNat 8 (i.val/32)
      let j := Fin.ofNat 32 i.val
      (P.T 0 k+P.T 1 k) (row j) (col (parity k) j) := by
  rw [RelativePairChart.map_total]
  simp only [RelativePairChart.packedTotal,pair_centered]

theorem chart_receiver_emb :
    (RelativeAugmentedChart.receiver f (centered C P f)).map C.emb=
      RelativeTransport.full (P.T 0) := by
  rw [RelativeAugmentedChart.map_receiver]
  ext i j
  simp only [RelativeAugmentedChart.receiver,RelativeTransport.full,pair_centered]

theorem chart_minor_zero
    (h : Geometry.ActualReceiverMinor.minor (RelativeTransport.full (P.T 0))=0) :
    RelativeAugmentedChart.receiverMinor f (centered C P f)=0 := by
  apply C.inj
  rw [map_zero,RelativeAugmentedChart.map_minor]
  unfold RelativeAugmentedChart.receiverMinor
  have he := chart_receiver_emb C P f
  rw [RelativeAugmentedChart.map_receiver] at he
  rw [he,h]

end Source
end Brent.Paper2.Residual.RelativeCenteredPair
