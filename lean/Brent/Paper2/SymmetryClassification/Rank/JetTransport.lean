import Brent.Paper2.SymmetryClassification.Rank.FieldAction
import Brent.FamilyTangents
import Brent.EmbeddingDimension
import Brent.Paper2.Jacobian

/-! Identify the actual Jacobian kernel with solution lifts to the
dual numbers. A fixed gauge acts linearly on these lifts, including
in characteristic three. No dimension or smoothness hypothesis is used. -/
namespace Brent.Paper2.SymmetryClassification.FieldAction
open TrivSqZeroExt
open scoped BigOperators

variable {K : Type*} [Field K]

def jet (p : Dec K) (v : V48 → K) : Dec (DualNumber K) :=
  ⟨fun s a => ⟨p.u s a,v (s,.u,a)⟩,
    fun s a => ⟨p.v s a,v (s,.v,a)⟩,
    fun s a => ⟨p.w s a,v (s,.w,a)⟩⟩

theorem jet_base (p : Dec K) (v : V48 → K) : (jet p v).constantPart = p := rfl
theorem jet_tangent (p : Dec K) (v : V48 → K) :
    (jet p v).tangentPart = ofCoords v := rfl

theorem differential_eq (p : Dec K) (v : V48 → K) (e : E48) :
    differential p v e = p.jacobianEntry (ofCoords v) e.1 e.2.1 e.2.2 := by
  rw [Decomposition.jacobianEntry_eq_sum,coordinates_ofCoords]
  simp only [differential,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem jet_fst_entry (p : Dec K) (v : V48 → K) (a b c : MatEntry) :
    ((jet p v).entry a b c).fst = p.entry a b c := by
  simp [Decomposition.entry,jet,fst_sum,fst_mul]

theorem jet_snd_entry (p : Dec K) (v : V48 → K) (a b c : MatEntry) :
    ((jet p v).entry a b c).snd = differential p v (a,b,c) := by
  rw [Decomposition.snd_entry,jet_base,jet_tangent,differential_eq]

private theorem target_fst (a b c : MatEntry) :
    (matrixMultiplicationEntry (DualNumber K) a b c).fst =
      matrixMultiplicationEntry K a b c := by
  unfold matrixMultiplicationEntry
  split_ifs <;> rfl

private theorem target_snd (a b c : MatEntry) :
    (matrixMultiplicationEntry (DualNumber K) a b c).snd = 0 := by
  unfold matrixMultiplicationEntry
  split_ifs <;> rfl

theorem jet_solves_iff (p : Dec K) (hp : p.Solves) (v : V48 → K) :
    (jet p v).Solves ↔ v ∈ LinearMap.ker (differential p) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext e
    rcases e with ⟨a,b,c⟩
    rw [← jet_snd_entry,h a b c,target_snd]
    rfl
  · intro h a b c
    apply TrivSqZeroExt.ext
    · rw [jet_fst_entry,target_fst,hp a b c]
    · rw [jet_snd_entry,target_snd,h]
      rfl

private def jetMat (A B : Mat K) : Mat (DualNumber K) :=
  fun i j => ⟨A i j,B i j⟩

private theorem jetMat_mul (A B C D : Mat K) :
    jetMat A B * jetMat C D = jetMat (A*C) (A*D+B*C) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · simp [Matrix.mul_apply,jetMat,fst_sum,fst_mul]
  · simp [Matrix.mul_apply,jetMat,snd_sum,DualNumber.snd_mul,
      Finset.sum_add_distrib]

private theorem jetMat_smul (a : K) (A B : Mat K) :
    (Jets.constant K a) • jetMat A B = jetMat (a • A) (a • B) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;>
    simp [Matrix.smul_apply,smul_eq_mul,jetMat,Jets.constant,
      DualNumber.snd_mul,fst_mul]

private theorem cyc_jet (p : Dec K) (v : V48 → K) (s : Term48) (m : Fin 3) :
    cyc (jet p v) s m = jetMat (cyc p s m) (cyc (ofCoords v) s m) := by
  ext i j
  fin_cases m <;> rfl

def liftG (G : Fin 3 → (Mat K)ˣ) : Fin 3 → (Mat (DualNumber K))ˣ :=
  fun m => Units.map (Jets.constant K).mapMatrix.toMonoidHom (G m)

def liftL (l : Term48 → Fin 3 → Kˣ) : Term48 → Fin 3 → (DualNumber K)ˣ :=
  fun s m => Units.map (Jets.constant K).toMonoidHom (l s m)

theorem liftL_prod (l : Term48 → Fin 3 → Kˣ)
    (hl : ∀ s, ∏ m, l s m = 1) :
    ∀ s, ∏ m, liftL l s m = 1 := by
  intro s
  unfold liftL
  rw [← map_prod,hl,map_one]

private theorem liftG_val (G : Fin 3 → (Mat K)ˣ) (m : Fin 3) :
    (↑(liftG G m) : Mat (DualNumber K)) = jetMat (G m : Mat K) 0 := by
  ext i j
  rfl

private theorem liftG_inv (G : Fin 3 → (Mat K)ˣ) (m : Fin 3) :
    (↑((liftG G m)⁻¹) : Mat (DualNumber K)) =
      jetMat (↑((G m)⁻¹) : Mat K) 0 := by
  ext i j
  rfl

private theorem liftL_val (l : Term48 → Fin 3 → Kˣ) (s : Term48) (m : Fin 3) :
    (↑(liftL l s m) : DualNumber K) = Jets.constant K (l s m : K) := rfl

/-- The linear ambient map is exactly the first jet of the same gauge
that acts on the original ordered Brent scheme. -/
theorem lifted_move_jet (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3) (p : Dec K) (v : V48 → K) :
    move (liftG G) (liftL l) σ r (jet p v) =
      jet (move G l σ r p) (moveLinear G l σ r v) := by
  apply cyc_injective
  funext s m
  simp only [move_cyc,cyc_jet,moveLinear_cyc,liftG_val,liftG_inv,liftL_val,
    jetMat_mul,jetMat_smul,zero_mul,mul_zero,add_zero,zero_add]

theorem tangent_mem_move (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (σ : Equiv.Perm Term48) (r : Fin 3)
    (p : Dec K) (hp : p.Solves) (v : V48 → K) :
    v ∈ LinearMap.ker (differential p) ↔
      moveLinear G l σ r v ∈ LinearMap.ker (differential (move G l σ r p)) := by
  have hq := (move_solves_iff G l hl σ r p).mpr hp
  rw [← jet_solves_iff p hp,← jet_solves_iff _ hq,← lifted_move_jet,
    move_solves_iff (liftG G) (liftL l) (liftL_prod l hl)]

noncomputable def tangentEquiv (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (σ : Equiv.Perm Term48) (r : Fin 3)
    (p : Dec K) (hp : p.Solves) :
    LinearMap.ker (differential p) ≃ₗ[K]
      LinearMap.ker (differential (move G l σ r p)) where
  toFun v := ⟨moveLinear G l σ r v,
    (tangent_mem_move G l hl σ r p hp v).mp v.property⟩
  invFun v := ⟨(moveLinear G l σ r).symm v,by
    apply (tangent_mem_move G l hl σ r p hp _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact v.property⟩
  left_inv v := by
    apply Subtype.ext
    exact (moveLinear G l σ r).symm_apply_apply v
  right_inv v := by
    apply Subtype.ext
    exact (moveLinear G l σ r).apply_symm_apply v
  map_add' v w := by
    apply Subtype.ext
    exact map_add (moveLinear G l σ r) (v : V48 → K) w
  map_smul' a v := by
    apply Subtype.ext
    exact map_smul (moveLinear G l σ r) a (v : V48 → K)

noncomputable def jacRank (p : Dec K) : Nat :=
  Module.finrank K (Submodule.span K (Set.range
    (fun x : V48 => fun e : E48 => p.jacobianColumn x e.1 e.2.1 e.2.2)))

theorem jacRank_add_nullity (p : Dec K) :
    jacRank p + Module.finrank K (LinearMap.ker (differential p)) = 2304 := by
  have h := (differential p).finrank_range_add_finrank_ker
  unfold differential at h
  rw [Matrix.range_mulVecLin,Module.finrank_pi,variable_count_48] at h
  exact h

/-- Exact Jacobian rank is invariant under the actual gauge over any field,
not just on smooth points, and without computing another Jacobian. -/
theorem jacRank_move (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (σ : Equiv.Perm Term48) (r : Fin 3)
    (p : Dec K) (hp : p.Solves) :
    jacRank (move G l σ r p) = jacRank p := by
  have h := (tangentEquiv G l hl σ r p hp).finrank_eq
  have h₁ := jacRank_add_nullity p
  have h₂ := jacRank_add_nullity (move G l σ r p)
  omega

end Brent.Paper2.SymmetryClassification.FieldAction
