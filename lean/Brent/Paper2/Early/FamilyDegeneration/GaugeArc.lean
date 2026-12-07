import Brent.Paper2.Early.FamilyDegeneration.FixedWords
import Brent.Paper2.Early.FamilyDegeneration.ProjectiveBoundary

/-! Strip the scalar homotheties from the actual vertex gauge and
specialize the resulting invertible integral matrices. This connects
the frame argument to the actual residue factors. -/
namespace Brent.Paper2.Early.FamilyDegeneration.GaugeArc
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.Invariants
open Brent.Paper2.Early.FamilyDegeneration.ValuationFrame
open Brent.Paper2.Early.FamilyDegeneration.Residue
open Brent.Paper2.Early.FamilyDegeneration.ProjectiveBoundary
open scoped BigOperators

abbrev Cyclic (F : Type*) := Fin 48 → Fin 3 → Mat F

section Flat
variable {F : Type*} [Field F]

/-- Flatten to the actual non-transposed Brent coordinate order. -/
def flat (m : Fin 3) (A : Mat F) : Fin 16 → F :=
  fun a => if m = 2 then A (Frames.entry a).2 (Frames.entry a).1
    else A (Frames.entry a).1 (Frames.entry a).2

def flatTable (X : Cyclic F) : Table F := fun s m => flat m (X s m)

theorem flat_injective (m : Fin 3) : Function.Injective (flat (F := F) m) := by
  intro A B h
  ext i j
  by_cases hm : m=2
  · have e := congrFun h (Frames.index j i)
    simpa [flat,hm,Frames.entry_index] using e
  · have e := congrFun h (Frames.index i j)
    simpa [flat,hm,Frames.entry_index] using e

theorem flat_zero (m : Fin 3) : flat m (0 : Mat F) = 0 := by
  funext a
  simp [flat]

theorem flat_smul (m : Fin 3) (c : F) (A : Mat F) : flat m (c • A) = c • flat m A := by
  funext a
  by_cases hm : m=2 <;> simp [flat,hm]

theorem flat_base (t : F) (s : Fin 48) (m : Fin 3) :
    flat m (cyclicPoint Frames.family t s m) = base t s m := by
  funext a
  rw [base,entry_eq]
  fin_cases m <;> rfl

/-- Invertible vertex operations cannot introduce a zero factor or
a two-mode projective collision. -/
theorem good_vertex (Y Z : Cyclic F) (B C : Fin 3 → Mat F)
    (hBC : ∀ m, B m * C m = 1) (hCB : ∀ m, C m * B m = 1)
    (hY : ∀ s m, Y s m = B m * Z s m * C (m+1))
    (hZ : Good (flatTable Z)) : Good (flatTable Y) := by
  have back (s : Fin 48) (m : Fin 3) : C m * Y s m * B (m+1) = Z s m := by
    rw [hY]
    calc
      _ = (C m * B m) * Z s m * (C (m+1)*B (m+1)) := by simp only [mul_assoc]
      _ = _ := by rw [hCB,hCB,one_mul,mul_one]
  constructor
  · intro s m h
    have hy : Y s m = 0 := flat_injective m (h.trans (flat_zero m).symm)
    have e := back s m
    rw [hy,mul_zero,zero_mul] at e
    exact hZ.nonzero s m (by change flat m (Z s m)=0; rw [← e,flat_zero])
  · intro s r hsr m n hmn h
    have transport (j : Fin 3) (e : Rel (flatTable Y s j) (flatTable Y r j)) :
        Rel (flatTable Z s j) (flatTable Z r j) := by
      obtain ⟨z,hz,he⟩ := e
      have hy : Y r j = z • Y s j := flat_injective j (by
        simpa only [flatTable,flat_smul] using he)
      refine ⟨z,hz,?_⟩
      have ee := back r j
      rw [hy,Matrix.mul_smul,Matrix.smul_mul,back] at ee
      change flat j (Z r j)=z • flat j (Z s j)
      rw [← ee,flat_smul]
    exact hZ.separate s r hsr m n hmn ⟨transport m h.1,transport n h.2⟩

end Flat

variable {K : Type*} [Field K] (R : ValuationSubring K)

theorem flat_at {A : Mat K} {A0 : Mat (k R)} (h : MatAt R A A0)
    (m : Fin 3) (a : Fin 16) : At R (flat m A a) (flat m A0 a) := by
  by_cases hm : m=2
  · simpa [flat,hm] using h (Frames.entry a).2 (Frames.entry a).1
  · simpa [flat,hm] using h (Frames.entry a).1 (Frames.entry a).2

theorem regular_flat {A : Mat K} (h : Integral R.toSubring A)
    (m : Fin 3) (a : Fin 16) : Regular R (flat m A a) := by
  apply regular_of_mem R
  by_cases hm : m=2 <;> simp [flat,hm,h]

theorem base_at (t : K) (t0 : k R) (ht : At R t t0)
    (ht0 : t0 ≠ 0) (h2 : (2:k R) ≠ 0) (s : Fin 48) (m : Fin 3) :
    MatAt R (cyclicPoint Frames.family t s m)
      (cyclicPoint Frames.family t0 s m) := by
  intro i j
  exact at_div R (at_eval R ht _) (at_eval R ht _)
    (Frames.denominator_ne t0 ht0 h2)

theorem unitScalars (a : Fin 3 → K) (ha : ∀ m, Regular R (a m))
    {q : k R} (hp : At R (a 0*a 1*a 2) q) (hq : q ≠ 0) :
    ∃ b : Fin 3 → k R, (∀ m, At R (a m) (b m)) ∧ ∀ m, b m ≠ 0 := by
  obtain ⟨b0,b1,b2,h0,h1,h2,n0,n1,n2⟩ :=
    three_scalars R (ha 0) (ha 1) (ha 2) hp hq
  refine ⟨![b0,b1,b2],?_,?_⟩
  · intro m
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
  · intro m
    fin_cases m
    · exact n0
    · exact n1
    · exact n2

structure Normalized (X : Cyclic K) (G : Fin 3 → (Mat K)ˣ)
    (l : Fin 48 → Fin 3 → K) where
  alpha : Fin 48 → Fin 3 → K
  prodOne : ∀ s, alpha s 0 * alpha s 1 * alpha s 2 = 1
  Z0 : Cyclic (k R)
  Y0 : Cyclic (k R)
  B0 : Fin 3 → Mat (k R)
  C0 : Fin 3 → Mat (k R)
  BC : ∀ m, B0 m * C0 m = 1
  CB : ∀ m, C0 m * B0 m = 1
  scaledAt : ∀ s m, MatAt R (alpha s m • X s m) (Z0 s m)
  movedAt : ∀ s m, MatAt R (act G l X s m) (Y0 s m)
  action : ∀ s m, Y0 s m = B0 m * Z0 s m * C0 (m+1)

/-- A homothety of each vertex basis changes only the allowed
product-one term scalars, so the residue gauges remain invertible. -/
theorem normalized_exists (X : Cyclic K) (G : Fin 3 → (Mat K)ˣ)
    (l : Fin 48 → Fin 3 → K) (hl : ∀ s, ∏ m, l s m = 1)
    (hI : ∀ s m, Integral R.toSubring (act G l X s m))
    (hG : ∀ m : Fin 3, ∃ a : K, a ≠ 0 ∧
      Integral R.toSubring (a⁻¹ • (G m : Mat K)) ∧
      Integral R.toSubring (a • (↑(G m)⁻¹ : Mat K))) :
    Nonempty (Normalized R X G l) := by
  classical
  choose a ha hB hC using hG
  let B : Fin 3 → Mat K := fun m => (a m)⁻¹ • (G m : Mat K)
  let C : Fin 3 → Mat K := fun m => a m • (↑(G m)⁻¹ : Mat K)
  let alpha : Fin 48 → Fin 3 → K := fun s m => l s m * a m / a (m+1)
  have hInv (m : Fin 3) : B m * C m=1 ∧ C m * B m=1 :=
    homothety_inverse (G m) (a m) (ha m)
  have hProd (s : Fin 48) : alpha s 0*alpha s 1*alpha s 2=1 := by
    have e := hl s
    rw [Fin.prod_univ_three] at e
    change (l s 0*a 0/a 1)*(l s 1*a 1/a 2)*(l s 2*a 2/a 0)=1
    calc
      _ = l s 0*l s 1*l s 2 := by field_simp [ha 0,ha 1,ha 2] <;> ring
      _ = _ := e
  have hAct (s : Fin 48) (m : Fin 3) :
      act G l X s m = B m * (alpha s m • X s m) * C (m+1) := by
    unfold act B C alpha
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    field_simp [ha m,ha (m+1)] <;> ring
  have hBack (s : Fin 48) (m : Fin 3) :
      C m * act G l X s m * B (m+1) = alpha s m • X s m := by
    rw [hAct]
    calc
      _ = (C m * B m) * (alpha s m • X s m) * (C (m+1)*B (m+1)) := by
        simp only [mul_assoc]
      _ = _ := by rw [(hInv m).2,(hInv (m+1)).2,one_mul,mul_one]
  have hScaled (s : Fin 48) (m : Fin 3) : Integral R.toSubring (alpha s m • X s m) := by
    rw [← hBack]
    exact integral_mul _ (integral_mul _ (hC m) (hI s m)) (hB (m+1))
  choose B0 hB0 using fun m => matAt_exists R (B m) (hB m)
  choose C0 hC0 using fun m => matAt_exists R (C m) (hC m)
  choose Z0 hZ0 using fun s m => matAt_exists R (alpha s m • X s m) (hScaled s m)
  choose Y0 hY0 using fun s m => matAt_exists R (act G l X s m) (hI s m)
  have hInv0 (m : Fin 3) : B0 m*C0 m=1 ∧ C0 m*B0 m=1 :=
    matAt_inverse_pair R (hB0 m) (hC0 m) (hInv m).1 (hInv m).2
  refine ⟨{alpha:=alpha,prodOne:=hProd,Z0:=Z0,Y0:=Y0,B0:=B0,C0:=C0,
    BC:=fun m => (hInv0 m).1,CB:=fun m => (hInv0 m).2,
    scaledAt:=hZ0,movedAt:=hY0,action:=?_}⟩
  intro s m
  have e := matAt_mul R (matAt_mul R (hB0 m) (hZ0 s m)) (hC0 (m+1))
  rw [← hAct] at e
  exact matAt_unique R (hY0 s m) e

theorem normalized_good {X : Cyclic K} {G : Fin 3 → (Mat K)ˣ}
    {l : Fin 48 → Fin 3 → K} (N : Normalized R X G l)
    (h : Good (flatTable N.Z0)) : Good (flatTable N.Y0) :=
  good_vertex N.Y0 N.Z0 N.B0 N.C0 N.BC N.CB N.action h

/-- For every fixed LWH term, the normalized scalar on each of the
three primitive factors has nonzero residue. -/
theorem fixed_rel {X : Cyclic K} {G : Fin 3 → (Mat K)ˣ}
    {l : Fin 48 → Fin 3 → K} (N : Normalized R X G l)
    (t : K) (t0 : k R) (ht : At R t t0) (ht0 : t0 ≠ 0)
    (h2 : (2:k R) ≠ 0) (s : Fin 48)
    (hX : ∀ m, X s m = cyclicPoint Frames.family t s m) :
    ∀ m, Rel (base t0 s m) (flatTable N.Z0 s m) := by
  have hAt (m : Fin 3) : MatAt R (X s m) (cyclicPoint Frames.family t0 s m) := by
    rw [hX]
    exact base_at R t t0 ht ht0 h2 s m
  have hReg (m : Fin 3) : Regular R (N.alpha s m) := by
    obtain ⟨i,hi⟩ := nonzero_coordinate ((base_good t0 ht0 h2).nonzero s m)
    have hp := flat_at R (hAt m) m i
    rw [flat_base] at hp
    have hscale := flat_at R (N.scaledAt s m) m i
    rw [flat_smul] at hscale
    exact scalar_of_primitive R hp hi ⟨_,hscale⟩
  have hp : At R (N.alpha s 0*N.alpha s 1*N.alpha s 2) 1 := by
    rw [N.prodOne]
    exact at_one R
  obtain ⟨b,hb,hbn⟩ := unitScalars R (N.alpha s) hReg hp one_ne_zero
  intro m
  have e := matAt_unique R (N.scaledAt s m) (matAt_smul R (hb m) (hAt m))
  refine ⟨b m,hbn m,?_⟩
  change flat m (N.Z0 s m)=b m • base t0 s m
  rw [e,flat_smul,flat_base]

theorem two_integral (h2 : (2:k R) ≠ 0) :
    (2:K) ≠ 0 ∧ (2:K)⁻¹ ∈ R := by
  have e : At R (2:K) (2:k R) := by simpa using at_nat R 2
  exact ⟨at_nonzero R e h2,at_mem R (at_inv R e h2)⟩

/-- Complete valuation-arc boundary exclusion for the actual LWH
family over every residue characteristic different from two. -/
theorem lwh_arc (t : K) (ht : t ≠ 0) (h2 : (2:k R) ≠ 0)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m=1)
    (hI : ∀ s m, Integral R.toSubring (act G l (cyclicPoint Frames.family t) s m)) :
    ∃ Y : Cyclic (k R), (∀ s m, MatAt R
      (act G l (cyclicPoint Frames.family t) s m) (Y s m)) ∧ Good (flatTable Y) := by
  obtain ⟨h2K,h2i⟩ := two_integral R h2
  have hFixed : FixedWords.FixedTable 0 t (cyclicPoint Frames.family t) :=
    fun _ _ _ => rfl
  obtain ⟨hT,hG⟩ := FixedWords.t_unit_and_gauges R 0 t ht h2K h2i
    _ hFixed G l hl hI
  obtain ⟨t0,ht0⟩ := regular_of_mem R hT.1
  have hn := at_unit_residue R ht0 hT.2 ht
  obtain ⟨N⟩ := normalized_exists R _ G l hl hI hG
  refine ⟨N.Y0,N.movedAt,normalized_good R N ?_⟩
  apply good_projective (base_good t0 hn h2)
  intro s m
  exact fixed_rel R N t t0 ht0 hn h2 s (fun _ => rfl) m

end Brent.Paper2.Early.FamilyDegeneration.GaugeArc
