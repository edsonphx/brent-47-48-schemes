import Brent.Paper2.BinaryScheme.BinaryGeometry
import Brent.Paper2.BinaryScheme.GammaEquivalence
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-! A rank-multiset invariant valid over arbitrary field extensions.
The equivalence relation permits even independent units on each factor,
so includes the actual connected and discrete Brent symmetries. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme
open scoped BigOperators

abbrev FactorMatrix (K : Type*) := Matrix Vertex Vertex K
abbrev CyclicTable (K : Type*) := Term47 → Fin 3 → FactorMatrix K

def cyclicOf {K : Type*} (d : Decomposition K Vertex Term47) : CyclicTable K :=
  fun s m i j => if m = 0 then d.u s (i,j)
    else if m = 1 then d.v s (i,j) else d.w s (j,i)

def cyclicOver {K : Type*} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    CyclicTable K := fun s m => (cyclicFactor p s m).map f

theorem cyclicOf_binaryOver {K : Type*} [Field K] (f : ZMod 2 →+* K)
    (p : BinaryPoint) :
    cyclicOf (binaryOver f p) = cyclicOver f p := by
  funext s m i j
  by_cases h0 : m = 0
  · simp [cyclicOf,cyclicOver,cyclicFactor,binaryOver,Decomposition.map,h0]
  · by_cases h1 : m = 1 <;>
      simp [cyclicOf,cyclicOver,cyclicFactor,binaryOver,Decomposition.map,h0,h1]

def vectorOf (v : Fin 16) (i : Vertex) : ZMod 2 :=
  if v.val.testBit i.val then 1 else 0

theorem vectorOf_surjective : Function.Surjective vectorOf := by decide +kernel

def binaryImage (A : M2) : Finset (Vertex → ZMod 2) :=
  Finset.univ.image (fun v : Fin 16 => A.mulVec (vectorOf v))

def imageCard (A : M2) : Nat := (binaryImage A).card

theorem imageCard_eq (A : M2) : imageCard A = 2 ^ A.rank := by
  have hm (v : Vertex → ZMod 2) :
      v ∈ binaryImage A ↔ v ∈ LinearMap.range A.mulVecLin := by
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
      exact ⟨vectorOf i,hi⟩
    · rintro ⟨u,hu⟩
      obtain ⟨i,rfl⟩ := vectorOf_surjective u
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hu⟩
  let e : ↥(binaryImage A) ≃ ↥(LinearMap.range A.mulVecLin) :=
    { toFun := fun v => ⟨v.val,(hm v.val).mp v.property⟩
      invFun := fun v => ⟨v.val,(hm v.val).mpr v.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  letI : Fintype (LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  calc
    imageCard A = Fintype.card ↥(binaryImage A) := (Fintype.card_coe _).symm
    _ = Fintype.card ↥(LinearMap.range A.mulVecLin) := Fintype.card_congr e
    _ = 2 ^ A.rank := by
      simpa only [ZMod.card,Matrix.rank] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.range A.mulVecLin)))

def cardTableRaw : BinaryPoint → Array Nat
  | .at47 => #[2, 2, 4, 4, 4, 4, 4, 4, 4, 2, 8, 2, 2, 2, 4, 2, 8, 2, 4, 4, 4, 8, 2, 2, 4, 4, 4, 4, 4, 4, 2, 8, 2, 8, 2, 2, 8, 2, 2, 2, 8, 4, 4, 4, 8, 2, 8, 8, 4, 4, 4, 8, 2, 8, 4, 4, 8, 2, 8, 8, 2, 8, 4, 4, 4, 8, 4, 4, 8, 8, 2, 4, 8, 8, 4, 2, 8, 4, 2, 8, 8, 4, 4, 8, 8, 2, 4, 8, 2, 8, 2, 2, 16, 4, 4, 8, 2, 2, 2, 8, 2, 4, 2, 2, 8, 8, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 8, 2, 8, 2, 8, 4, 2, 8, 4, 8, 2, 4, 8, 8, 4, 2, 8, 4, 8, 8, 4, 8, 2, 4]
  | .km47 => #[2, 4, 8, 8, 4, 8, 2, 4, 2, 4, 2, 4, 8, 8, 8, 2, 4, 2, 2, 4, 8, 8, 2, 2, 8, 2, 8, 8, 4, 2, 2, 4, 8, 2, 8, 8, 4, 4, 4, 8, 4, 2, 4, 4, 4, 8, 2, 2, 8, 2, 2, 4, 4, 4, 8, 2, 2, 2, 4, 2, 8, 4, 2, 8, 2, 2, 2, 2, 2, 2, 8, 8, 4, 2, 4, 4, 8, 4, 2, 8, 8, 2, 8, 8, 2, 4, 8, 2, 2, 2, 4, 4, 4, 2, 8, 2, 4, 8, 4, 4, 4, 4, 2, 4, 8, 8, 4, 2, 8, 4, 2, 2, 16, 8, 4, 4, 4, 8, 2, 2, 8, 4, 8, 2, 8, 2, 4, 4, 4, 4, 4, 4, 2, 4, 2, 2, 8, 8, 2, 8, 8]
  | .c3 => #[2, 4, 8, 8, 8, 8, 2, 4, 2, 2, 4, 8, 8, 2, 2, 2, 4, 2, 2, 2, 2, 4, 8, 4, 2, 4, 8, 2, 8, 8, 8, 4, 8, 8, 4, 2, 8, 4, 2, 4, 2, 4, 4, 4, 4, 2, 8, 2, 2, 4, 2, 4, 2, 4, 2, 2, 2, 8, 8, 8, 8, 4, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 8, 2, 8, 4, 2, 8, 4, 2, 2, 2, 8, 8, 8, 2, 4, 2, 4, 2, 4, 8, 2, 4, 8, 2, 8, 8, 8, 4, 2, 8, 4, 2, 4, 2, 4, 4, 2, 4, 2, 2, 8, 8, 2, 2, 2, 4, 8, 8, 4, 8, 2, 4, 8, 4, 4, 4, 2, 4, 8, 8, 8, 2, 8, 4, 2]
  | .c4 => #[2, 4, 8, 8, 4, 2, 2, 4, 2, 4, 4, 4, 2, 8, 2, 4, 8, 4, 8, 8, 2, 8, 4, 2, 2, 2, 8, 2, 2, 8, 8, 8, 8, 2, 4, 8, 2, 4, 8, 2, 4, 8, 8, 2, 2, 4, 8, 4, 8, 8, 2, 8, 4, 2, 4, 4, 4, 8, 2, 8, 8, 8, 2, 2, 8, 8, 4, 4, 4, 2, 4, 2, 8, 4, 2, 4, 4, 4, 2, 8, 8, 4, 4, 4, 4, 8, 4, 2, 8, 8, 8, 2, 2, 2, 8, 2, 2, 2, 2, 2, 4, 2, 2, 2, 8, 4, 8, 4, 2, 8, 2, 8, 2, 8, 4, 4, 4, 4, 8, 4, 4, 8, 4, 8, 2, 8, 8, 4, 2, 8, 4, 2, 2, 4, 8, 2, 4, 8, 8, 2, 2]
  | .c5 => #[2, 2, 2, 2, 4, 4, 4, 8, 2, 2, 4, 4, 4, 8, 2, 8, 2, 8, 16, 8, 8, 8, 2, 2, 4, 8, 2, 8, 2, 2, 4, 4, 4, 4, 4, 4, 4, 8, 2, 2, 8, 2, 8, 2, 2, 8, 8, 2, 4, 8, 2, 2, 2, 8, 4, 2, 2, 4, 2, 8, 4, 2, 8, 8, 8, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 8, 2, 8, 4, 8, 2, 4, 2, 8, 8, 2, 8, 4, 2, 2, 2, 2, 8, 4, 8, 8, 4, 2, 8, 2, 2, 8, 4, 4, 4, 4, 2, 8, 2, 4, 4, 2, 8, 2, 4, 2, 2, 4, 2, 8, 4, 4, 4, 8, 8, 2, 2, 4, 4, 2, 8, 2, 4, 8, 8, 4, 8, 8]
  | .gamma47B => #[2, 2, 4, 2, 2, 4, 2, 2, 4, 4, 4, 4, 4, 4, 4, 2, 8, 2, 4, 4, 2, 4, 4, 2, 2, 8, 8, 2, 8, 4, 2, 8, 4, 4, 4, 4, 8, 2, 8, 8, 2, 4, 4, 4, 4, 2, 8, 2, 4, 4, 2, 2, 8, 4, 4, 4, 2, 8, 2, 4, 8, 2, 2, 2, 8, 4, 2, 8, 8, 4, 4, 4, 8, 2, 8, 8, 2, 4, 4, 4, 4, 8, 2, 8, 8, 2, 4, 2, 8, 2, 2, 2, 2, 8, 8, 4, 4, 4, 2, 8, 2, 4, 8, 2, 2, 2, 8, 4, 8, 8, 4, 2, 2, 8, 4, 4, 2, 8, 2, 4, 8, 2, 2, 2, 8, 8, 2, 2, 8, 8, 8, 16, 2, 8, 4, 8, 8, 4, 2, 2, 8]

def cardTable (p : BinaryPoint) (s : Term47) (m : Fin 3) : Nat :=
  (cardTableRaw p).getD (3*s.val+m.val) 0

def computedCode (p : BinaryPoint) (s : Term47) : Nat :=
  ∑ m : Fin 3, (cardTable p s m)^2

def computedCount (p : BinaryPoint) (c : Nat) : Nat :=
  ∑ s : Term47, if computedCode p s = c then 1 else 0

def expectedProfile : BinaryPoint → Nat × Nat × Nat
  | .at47 => (3, 7, 0)
  | .km47 => (2, 8, 2)
  | .c3 => (2, 6, 5)
  | .c4 => (1, 9, 0)
  | .c5 => (1, 9, 6)
  | .gamma47B => (1, 9, 6)

section Invariance
variable {K : Type*} [Field K]

def RankRel (X Y : CyclicTable K) : Prop :=
  ∃ σ : Equiv.Perm Term47, ∀ s : Term47,
    ∃ τ : Equiv.Perm (Fin 3), ∀ m : Fin 3,
      (Y s m).rank = (X (σ s) (τ m)).rank

theorem rankRel_refl (X : CyclicTable K) : RankRel X X :=
  ⟨Equiv.refl _,fun _ => ⟨Equiv.refl _,fun _ => rfl⟩⟩

theorem rankRel_trans {X Y Z : CyclicTable K}
    (hXY : RankRel X Y) (hYZ : RankRel Y Z) : RankRel X Z := by
  obtain ⟨σ,hσ⟩ := hXY
  obtain ⟨τ,hτ⟩ := hYZ
  refine ⟨τ.trans σ,fun s => ?_⟩
  obtain ⟨ρ,hρ⟩ := hτ s
  obtain ⟨π,hπ⟩ := hσ (τ s)
  refine ⟨ρ.trans π,fun m => ?_⟩
  exact (hρ m).trans (hπ (ρ m))

theorem rankRel_symm {X Y : CyclicTable K} (hXY : RankRel X Y) :
    RankRel Y X := by
  obtain ⟨σ,hσ⟩ := hXY
  refine ⟨σ.symm,fun s => ?_⟩
  obtain ⟨τ,hτ⟩ := hσ (σ.symm s)
  refine ⟨τ.symm,fun m => ?_⟩
  have h := (hτ (τ.symm m)).symm
  simpa only [Equiv.apply_symm_apply] using h

private theorem rank_smul_unit (a : Kˣ) (A : FactorMatrix K) :
    ((a : K) • A).rank = A.rank := by
  have h1 : (a : K) • A = ((a : K) • (1 : FactorMatrix K)) * A := by simp
  have h2 : A = ((↑a⁻¹ : K) • (1 : FactorMatrix K)) * ((a : K) • A) := by
    simp [smul_smul]
  apply le_antisymm
  · rw [h1]
    exact Matrix.rank_mul_le_right _ _
  · calc
      A.rank = (((↑a⁻¹ : K) • (1 : FactorMatrix K)) * ((a : K) • A)).rank :=
        congrArg Matrix.rank h2
      _ ≤ ((a : K) • A).rank := Matrix.rank_mul_le_right _ _

theorem rank_factor_move (A : FactorMatrix K)
    (a : Kˣ) (L R : (FactorMatrix K)ˣ) (t : Bool) :
    ((a : K) • ((L : FactorMatrix K) *
      (if t then Aᵀ else A) * (R : FactorMatrix K))).rank = A.rank := by
  have hL : IsUnit (L : FactorMatrix K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp L.isUnit
  have hR : IsUnit (R : FactorMatrix K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp R.isUnit
  rw [rank_smul_unit,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL]
  cases t <;> simp [Matrix.rank_transpose]

def FactorMoves (X Y : CyclicTable K) : Prop :=
  ∃ σ : Equiv.Perm Term47, ∀ s : Term47,
    ∃ τ : Equiv.Perm (Fin 3), ∀ m : Fin 3,
      ∃ (a : Kˣ) (L R : (FactorMatrix K)ˣ) (t : Bool),
        Y s m = (a : K) • ((L : FactorMatrix K) *
          (if t then (X (σ s) (τ m))ᵀ else X (σ s) (τ m)) *
          (R : FactorMatrix K))

theorem factorMoves_rankRel {X Y : CyclicTable K} (h : FactorMoves X Y) :
    RankRel X Y := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,fun s => ?_⟩
  obtain ⟨τ,hτ⟩ := hσ s
  refine ⟨τ,fun m => ?_⟩
  obtain ⟨a,L,R,t,he⟩ := hτ m
  rw [he,rank_factor_move]

/-- Base-four code, without carry (three factors). Codes 12,72,36
denote sorted triples 111,113,122 respectively. -/
noncomputable def rankCode (X : CyclicTable K) (s : Term47) : Nat :=
  ∑ m : Fin 3, (2 ^ (X s m).rank : Nat)^2

noncomputable def rankCount (X : CyclicTable K) (c : Nat) : Nat :=
  ∑ s : Term47, if rankCode X s = c then 1 else 0

noncomputable def rankProfile (X : CyclicTable K) : Nat × Nat × Nat :=
  (rankCount X 12,rankCount X 72,rankCount X 36)

theorem rankCount_invariant {X Y : CyclicTable K} (h : RankRel X Y) (c : Nat) :
    rankCount Y c = rankCount X c := by
  obtain ⟨σ,hσ⟩ := h
  have hc (s : Term47) : rankCode Y s = rankCode X (σ s) := by
    obtain ⟨τ,hτ⟩ := hσ s
    unfold rankCode
    simp_rw [hτ]
    exact τ.sum_comp (fun m : Fin 3 => (2 ^ (X (σ s) m).rank : Nat)^2)
  unfold rankCount
  simp_rw [hc]
  exact σ.sum_comp (fun s : Term47 => if rankCode X s = c then 1 else 0)

theorem rankProfile_invariant {X Y : CyclicTable K} (h : RankRel X Y) :
    rankProfile Y = rankProfile X := by
  simp only [rankProfile,rankCount_invariant h]
end Invariance
end Brent.Paper2.BinaryOrbit
