import Brent.Paper2.Early.Tessar.GaugeArc
import Brent.Paper2.Early.Tessar.CrossTransport1
import Brent.Paper2.Early.Tessar.CrossTransport2
import Brent.Paper2.Early.Tessar.CrossTransport3
import Brent.Paper2.Early.Tessar.CrossTransport4
import Brent.Paper2.Early.Helios.Surface1
import Brent.Paper2.Early.Helios.Surface2
import Brent.Paper2.Early.Helios.Surface3
import Brent.Paper2.Early.Helios.Surface4

/-! Actual four-surface valuation-arc exclusion. The chart tensor
integrality premise is derived by undoing the genuine integral
vertex gauges and Laurent transports. It is not an additional
assumption on the arc. -/
namespace Brent.Paper2.Early.Tessar.SurfaceArc
open Brent.Paper2.Early.Helios
open Brent.Paper2.Early.Invariants
open Brent.Paper2.Early.Tessar.PrimitiveChart (core coord primTerm primCoord homCoord)
open Brent.Paper2.Early.Tessar.CrossTransport
open Brent.Paper2.Early.Tessar.Residue
open Brent.Paper2.Early.Tessar.GaugeArc
open Brent.Paper2.Early.Tessar.ProjectiveBoundary
open Brent.Paper2.Early.Tessar.ValuationFrame (Mat Integral)
open scoped BigOperators
open Matrix

def data (c : Fin 4) : CrossData :=
  (![CrossTransport.Chart1.data,CrossTransport.Chart2.data,
     CrossTransport.Chart3.data,CrossTransport.Chart4.data] : Fin 4 → CrossData) c

theorem certified (c : Fin 4) : CrossCertified (data c) := by
  fin_cases c
  · exact CrossTransport.Chart1.certified
  · exact CrossTransport.Chart2.certified
  · exact CrossTransport.Chart3.certified
  · exact CrossTransport.Chart4.certified

theorem support_eq (c : Fin 4) : (data c).support = FixedWords.support c.succ := by
  fin_cases c <;> rfl

theorem support_core (c : Fin 4) : (data c).support ⊆ coreSet := by
  fin_cases c <;> decide +kernel

def omittedQ (c : Fin 4) : ℤ := ![4096,32768,2251799813685248,4096] c

theorem omittedQ_nonzero (c : Fin 4) : omittedQ c ≠ 0 := by
  fin_cases c <;> decide +kernel

theorem omitted_q (c : Fin 4) (s : Fin 16) (hs : core s ∉ (data c).support) :
    (data c).chart.q s = [omittedQ c] := by
  revert hs
  fin_cases c <;> fin_cases s <;> decide +kernel

def correction (c : Fin 4) (s : Fin 48) : Weight :=
  (![Surface1.correction,Surface2.correction,Surface3.correction,Surface4.correction] :
    Fin 4 → Fin 48 → Weight) c s

section Field
variable {F : Type*} [Field F] [CharZero F]

def transport (c : Fin 4) (t : F) : LinearMaps F where
  u := ((data c).maps 0).map.at t
  v := ((data c).maps 1).map.at t
  w := ((data c).maps 2).map.at t

def correctionAt (c : Fin 4) (t : F) (s : Fin 48) (m : Fin 3) : F :=
  if m=0 then 1 else if m=1 then (correction c s).at t else (correction c s).inv.at t

theorem correction_product (c : Fin 4) (t : F) (ht : t ≠ 0) (s : Fin 48) :
    correctionAt c t s 0*correctionAt c t s 1*correctionAt c t s 2=1 := by
  change 1*(correction c s).at t*(correction c s).inv.at t=1
  rw [one_mul,Weight.mul_inv _ t ht]

def surface (c : Fin 4) (t h : F) : Dec F :=
  patch (data c).support (point Frames.family t)
    (scalePair (fun s => (correction c s).at t) (fun s => (correction c s).inv.at t)
      (applyMaps (transport c t) (point (data c).chart.family h)))

theorem actual_surface (c : Fin 4) (t h : F) :
    surface c t h =
      (![Surface1.surface t h,Surface2.surface t h,
        Surface3.surface t h,Surface4.surface t h] : Fin 4 → Dec F) c := by
  fin_cases c <;> rfl

def table (c : Fin 4) (t h : F) : Cyclic F :=
  FixedWords.cyclicOfDec (surface c t h)

theorem fixed_table (c : Fin 4) (t h : F) :
    FixedWords.FixedTable c.succ t (table c t h) := by
  unfold table surface
  rw [support_eq]
  exact FixedWords.fixedTable_patch c.succ t _

def entryEquiv : Fin 16 ≃ Entry where
  toFun := Frames.entry
  invFun a := Frames.index a.1 a.2
  left_inv := Frames.index_entry
  right_inv a := Frames.entry_index a.1 a.2

theorem sum_map (D : InverseData) (t : F) (a : Fin 16) (f : Entry → F) :
    (∑ b : Entry, D.map.at t (Frames.entry a) b * f b) =
      (forward D t *ᵥ (fun b => f (Frames.entry b))) a := by
  rw [← entryEquiv.sum_comp (fun b => D.map.at t (Frames.entry a) b*f b)]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [forward_entry,entry_eq,entry_eq]
  rfl

/-- Entry-by-entry equality with the genuine patched Helios surface. -/
theorem moving_flat (c : Fin 4) (t h : F) (s : Fin 16)
    (hs : core s ∈ (data c).support) (m : Fin 3) :
    flat m (table c t h (core s) m) =
      correctionAt c t (core s) m •
        (forward ((data c).maps m) t *ᵥ coord (data c).chart h s m) := by
  funext a
  have e (j : Fin 16) : PrimitiveChart.entry j = Frames.entry j := entry_eq j
  fin_cases m
  · simp only [flat, table, surface, FixedWords.cyclicOfDec, patch, hs, if_true,
      scalePair, applyMaps, transport, correctionAt, Pi.smul_apply, smul_eq_mul,
      show (0 : Fin 3) ≠ 2 by decide, if_false]
    change (∑ b : Entry, ((data c).maps 0).map.at t (Frames.entry a) b *
        (point (data c).chart.family h).u (core s) b) =
      (1:F) * (forward ((data c).maps 0) t *ᵥ coord (data c).chart h s 0) a
    -- patch is on the moving support; unfold only the selected coordinate.
    simp only [one_mul]
    rw [sum_map]
    congr 1
    funext j
    simp [coord,point,factor,e]
  · simp only [flat, table, surface, FixedWords.cyclicOfDec, patch, hs, if_true,
      scalePair, applyMaps, transport, correctionAt, Pi.smul_apply, smul_eq_mul,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, if_false]
    change (correction c (core s)).at t *
      (∑ b : Entry, ((data c).maps 1).map.at t (Frames.entry a) b *
        (point (data c).chart.family h).v (core s) b) =
      (correction c (core s)).at t *
        (forward ((data c).maps 1) t *ᵥ coord (data c).chart h s 1) a
    rw [sum_map]
    congr 2
    funext j
    simp [coord,point,factor,e]
  · simp only [flat, table, surface, FixedWords.cyclicOfDec, patch, hs, if_true,
      scalePair, applyMaps, transport, correctionAt, Pi.smul_apply, smul_eq_mul,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
    change (correction c (core s)).inv.at t *
      (∑ b : Entry, ((data c).maps 2).map.at t (Frames.entry a) b *
        (point (data c).chart.family h).w (core s) b) =
      (correction c (core s)).inv.at t *
        (forward ((data c).maps 2) t *ᵥ coord (data c).chart h s 2) a
    rw [sum_map]
    congr 2
    funext j
    simp [coord,point,factor,e]

end Field

section ResidueField
variable {K : Type*} [Field K] [CharZero K] (R : ValuationSubring K)
variable [CharZero (k R)]

def VecAt (x : V16 K) (y : V16 (k R)) : Prop := ∀ a, At R (x a) (y a)

theorem vec_unique {x : V16 K} {y z : V16 (k R)}
    (hy : VecAt R x y) (hz : VecAt R x z) : y=z := by
  funext a
  exact at_unique R (hy a) (hz a)

theorem vec_smul {x : V16 K} {y : V16 (k R)} {a : K} {b : k R}
    (ha : At R a b) (hx : VecAt R x y) : VecAt R (a • x) (b • y) :=
  fun i => at_mul R ha (hx i)

theorem vec_mul {M : M16 K} {N : M16 (k R)} {x : V16 K} {y : V16 (k R)}
    (hM : MatAt R M N) (hx : VecAt R x y) : VecAt R (M *ᵥ x) (N *ᵥ y) := by
  intro i
  unfold Matrix.mulVec dotProduct
  exact at_sum R Finset.univ _ _ (fun j _ => at_mul R (hM i j) (hx j))

theorem forward_at (D : InverseData) (C : InverseCertified D) (t : K) (t0 : k R)
    (h : At R t t0) (ht0 : t0 ≠ 0) : MatAt R (forward D t) (forward D t0) :=
  fun i j => at_mul R (at_inv R (at_eval R h _) (den_ne D C t0 ht0)) (at_eval R h _)

theorem backward_at (D : InverseData) (C : InverseCertified D) (t : K) (t0 : k R)
    (h : At R t t0) (ht0 : t0 ≠ 0) : MatAt R (backward D t) (backward D t0) :=
  fun i j => at_mul R (at_div R (at_eval R h _) (at_eval R h _) (pivot_ne D t0 ht0))
    (at_eval R h _)

theorem omitted_term_regular (c : Fin 4) (h : K)
    (hd : eval h (data c).chart.family.den ≠ 0) (s : Fin 16)
    (hs : core s ∉ (data c).support) (a b d : Fin 16) :
    Regular R (PrimitiveChart.term (data c).chart h s a b d) := by
  let D := data c
  let C := certified c
  have hcoord (m : Fin 3) (i : Fin 16) :
      At R (primCoord D.chart h s m i) (primCoord D.chart (0:k R) s m i) := by
    have hp := C.omitted s hs m i
    have hdeg := C.chart.degrees s m i
    change (D.chart.primitive s m i).length ≤ D.chart.degree s m+1 at hdeg
    rw [hp.2.2.2] at hdeg
    have e := eval_constant (D.chart.primitive s m i) hdeg h (0:K)
    change At R (eval h (D.chart.primitive s m i))
      (eval (0:k R) (D.chart.primitive s m i))
    rw [e]
    exact at_eval R (at_zero R) _
  have hq : At R (eval h (D.chart.q s)) (omittedQ c : k R) := by
    change At R (eval h ((data c).chart.q s)) _
    rw [omitted_q c s hs]
    simpa [eval] using at_int R (omittedQ c)
  have hqn : (omittedQ c : k R) ≠ 0 := by exact_mod_cast omittedQ_nonzero c
  have he := PrimitiveChart.term_cleared D.chart C.chart h s a b d hd
  have hqK := at_nonzero R hq hqn
  have hEq : PrimitiveChart.term D.chart h s a b d =
      primTerm D.chart h s a b d / eval h (D.chart.q s) := by
    apply (eq_div_iff hqK).2
    simpa [mul_comm] using he
  rw [hEq]
  exact ⟨_,at_div R (at_mul R (at_mul R (hcoord 0 a) (hcoord 1 b)) (hcoord 2 d)) hq hqn⟩

/-- After stripping the actual vertex gauges, undoing the Laurent
transport recovers the three scaled original chart factors. -/
theorem moved_chart_at (c : Fin 4) (t h : K) (t0 : k R) (ht : t ≠ 0)
    (htR : At R t t0) (ht0 : t0 ≠ 0)
    {G : Fin 3 → (Mat K)ˣ} {l : Fin 48 → Fin 3 → K}
    (N : Normalized R (table c t h) G l)
    (s : Fin 16) (hs : core s ∈ (data c).support) (m : Fin 3) :
    VecAt R ((N.alpha (core s) m * correctionAt c t (core s) m) •
      coord (data c).chart h s m)
      (backward ((data c).maps m) t0 *ᵥ flatTable N.Z0 (core s) m) := by
  let D := data c
  let C := certified c
  have hZ : VecAt R (flat m (N.alpha (core s) m • table c t h (core s) m))
      (flatTable N.Z0 (core s) m) := fun a => flat_at R (N.scaledAt (core s) m) m a
  have he := vec_mul R (backward_at R (D.maps m) (C.maps m) t t0 htR ht0) hZ
  rw [flat_smul,moving_flat c t h s hs m,smul_smul,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,backward_forward _ (C.maps m) t ht,Matrix.one_mulVec] at he
  exact he

theorem beta_product (c : Fin 4) (t h : K) (ht : t ≠ 0)
    {G : Fin 3 → (Mat K)ˣ} {l : Fin 48 → Fin 3 → K}
    (N : Normalized R (table c t h) G l) (s : Fin 16) :
    (N.alpha (core s) 0*correctionAt c t (core s) 0) *
    (N.alpha (core s) 1*correctionAt c t (core s) 1) *
    (N.alpha (core s) 2*correctionAt c t (core s) 2)=1 := by
  calc
    _ = (N.alpha (core s) 0*N.alpha (core s) 1*N.alpha (core s) 2) *
      (correctionAt c t (core s) 0*correctionAt c t (core s) 1*correctionAt c t (core s) 2) := by ring
    _ = _ := by rw [N.prodOne,correction_product c t ht,one_mul]

theorem chart_integral (c : Fin 4) (t h : K) (t0 : k R) (ht : t ≠ 0)
    (htR : At R t t0) (ht0 : t0 ≠ 0) (hd : eval h (data c).chart.family.den ≠ 0)
    {G : Fin 3 → (Mat K)ˣ} {l : Fin 48 → Fin 3 → K}
    (N : Normalized R (table c t h) G l) :
    ChartResidue.IntegralTerms R (data c).chart h := by
  intro s a b d
  by_cases hs : core s ∈ (data c).support
  · let beta := fun m => N.alpha (core s) m*correctionAt c t (core s) m
    have h0 := moved_chart_at R c t h t0 ht htR ht0 N s hs 0 a
    have h1 := moved_chart_at R c t h t0 ht htR ht0 N s hs 1 b
    have h2 := moved_chart_at R c t h t0 ht htR ht0 N s hs 2 d
    have e : (beta 0*coord (data c).chart h s 0 a) *
        (beta 1*coord (data c).chart h s 1 b) *
        (beta 2*coord (data c).chart h s 2 d) =
          PrimitiveChart.term (data c).chart h s a b d := by
      calc
        _ = (beta 0*beta 1*beta 2) * PrimitiveChart.term (data c).chart h s a b d := by
          unfold PrimitiveChart.term
          ring
        _ = _ := by rw [show beta 0*beta 1*beta 2=1 from beta_product R c t h ht N s,one_mul]
    have hat := at_mul R (at_mul R h0 h1) h2
    change At R ((beta 0*coord (data c).chart h s 0 a)*
      (beta 1*coord (data c).chart h s 1 b)*(beta 2*coord (data c).chart h s 2 d)) _ at hat
    rw [e] at hat
    exact ⟨_,hat⟩
  · exact omitted_term_regular R c h hd s hs a b d

theorem moving_rel (c : Fin 4) (t h : K) (t0 : k R) (ht : t ≠ 0)
    (htR : At R t t0) (ht0 : t0 ≠ 0)
    {G : Fin 3 → (Mat K)ˣ} {l : Fin 48 → Fin 3 → K}
    (N : Normalized R (table c t h) G l)
    (L : ChartResidue.Limit R (data c).chart h) (s : Fin 16)
    (hs : core s ∈ (data c).support) (m : Fin 3) :
    Rel (forward ((data c).maps m) t0 *ᵥ L.v0 s m) (flatTable N.Z0 (core s) m) := by
  let D := data c
  let C := certified c
  let beta := fun j => N.alpha (core s) j*correctionAt c t (core s) j
  let gamma := fun j => beta j*L.scalar s j
  have hAt (j : Fin 3) : VecAt R (gamma j • L.v s j)
      (backward (D.maps j) t0 *ᵥ flatTable N.Z0 (core s) j) := by
    intro a
    have e := moved_chart_at R c t h t0 ht htR ht0 N s hs j a
    change At R (beta j*coord D.chart h s j a) _ at e
    rw [L.factorization s j a,← mul_assoc] at e
    exact e
  have hReg (j : Fin 3) : Regular R (gamma j) := by
    obtain ⟨a,ha⟩ := L.primitive s j
    exact scalar_of_primitive R (L.atV s j a) ha ⟨_,hAt j a⟩
  obtain ⟨q,hq,hprod⟩ := L.productUnit s
  have e : gamma 0*gamma 1*gamma 2=L.scalar s 0*L.scalar s 1*L.scalar s 2 := by
    calc
      _ = (beta 0*beta 1*beta 2)*(L.scalar s 0*L.scalar s 1*L.scalar s 2) := by
        unfold gamma
        ring
      _ = _ := by rw [show beta 0*beta 1*beta 2=1 from beta_product R c t h ht N s,one_mul]
  have hunit : At R (gamma 0*gamma 1*gamma 2) q := by rw [e]; exact hprod
  obtain ⟨b,hb,hbn⟩ := unitScalars R gamma hReg hunit hq
  have hres := vec_unique R (hAt m) (vec_smul R (hb m) (L.atV s m))
  refine ⟨b m,hbn m,?_⟩
  have hh := congrArg (fun v => forward (D.maps m) t0 *ᵥ v) hres
  rw [Matrix.mulVec_mulVec,forward_backward _ (C.maps m) t0 ht0,
    Matrix.one_mulVec,Matrix.mulVec_smul] at hh
  exact hh

/-- Actual valuation-arc exclusion for all four two-parameter surfaces.
Every input is a genuine surface parameter or symmetry parameter. -/
theorem surface_arc (c : Fin 4) (t h : K) (ht : t ≠ 0)
    (hd : eval h (data c).chart.family.den ≠ 0)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m=1)
    (hI : ∀ s m, Integral R.toSubring (act G l (table c t h) s m)) :
    ∃ Y : Cyclic (k R), (∀ s m, MatAt R (act G l (table c t h) s m) (Y s m)) ∧
      Good (flatTable Y) := by
  have h2 : (2:k R) ≠ 0 := by norm_num
  obtain ⟨h2K,h2i⟩ := two_integral R h2
  obtain ⟨hT,hG⟩ := FixedWords.t_unit_and_gauges R c.succ t ht h2K h2i
    _ (fixed_table c t h) G l hl hI
  obtain ⟨t0,htR⟩ := regular_of_mem R hT.1
  have ht0 := at_unit_residue R htR hT.2 ht
  obtain ⟨N⟩ := normalized_exists R _ G l hl hI hG
  have hChart := chart_integral R c t h t0 ht htR ht0 hd N
  obtain ⟨L⟩ := ChartResidue.limit_exists R _ (certified c).chart h hd hChart
  refine ⟨N.Y0,N.movedAt,normalized_good R N ?_⟩
  have hFormula : (∃ a : k R, L.v0=primCoord (data c).chart a) ∨
      L.v0=homCoord (data c).chart (0:k R) := by
    rcases L.formula with ⟨a,_,e⟩ | ⟨_,e⟩
    · exact Or.inl ⟨a,e⟩
    · exact Or.inr e
  apply good_surface (data c) (certified c) (support_core c) t0 ht0
    L.v0 hFormula L.primitive L.noTwo (flatTable N.Z0)
  · intro s hs m
    apply fixed_rel R N t t0 htR ht0 h2 s _ m
    intro j
    apply fixed_table c t h s _ j
    rwa [← support_eq c]
  · intro s hs m
    exact moving_rel R c t h t0 ht htR ht0 N L s hs m

end ResidueField
end Brent.Paper2.Early.Tessar.SurfaceArc
