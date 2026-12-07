import Brent.Paper2.SymmetryClassification.Rank.JetTransport
import Brent.Paper2.SymmetryClassification.Rank.Orbit
import Brent.Paper2.SymmetryClassification.CatalogueTransport
import Brent.Paper2.Geometry.ActualJacobianRank
import Brent.Paper2.Early.Catalogue18.PackedTable
import Brent.Paper2.Rank.CheckBlocks

/-! Transport exact rank through a genuine gauge, in characteristic
zero or three. A separate finite-field certificate establishes the
ternary gauge, so no nonexistent ring map Q -> F3 is used. -/
namespace Brent.Paper2.SymmetryClassification.FieldAction
open scoped BigOperators
variable {K : Type*} [Field K]

def GaugeEquivalent (p q : Dec K) : Prop :=
  ∃ (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3),
    (∀ s, ∏ m, l s m = 1) ∧ move G l σ r p = q

private theorem scale_ne (l : Term48 → Fin 3 → K)
    (h : ∀ s, l s 0 * l s 1 * l s 2 = 1) (s : Term48) (m : Fin 3) :
    l s m ≠ 0 := by
  have hs := h s
  fin_cases m <;> intro hz <;> simp_all

def scaleUnits (l : Term48 → Fin 3 → K)
    (h : ∀ s, l s 0 * l s 1 * l s 2 = 1) : Term48 → Fin 3 → Kˣ :=
  fun s m => Units.mk0 (l s m) (scale_ne l h s m)

theorem scaleUnits_prod (l : Term48 → Fin 3 → K)
    (h : ∀ s, l s 0 * l s 1 * l s 2 = 1) :
    ∀ s, ∏ m, scaleUnits l h s m = 1 := by
  intro s
  apply Units.ext
  rw [Fin.prod_univ_three]
  exact h s

/-- The matrix product identities and all coordinate equalities prove
actual gauge equivalence; an orbit fingerprint cannot substitute. -/
theorem equivalent_of_entries (p q : Dec K) (r : Fin 3)
    (G Gi : Fin 3 → Mat K) (hr : ∀ m, G m * Gi m = 1)
    (hl : ∀ m, Gi m * G m = 1)
    (l : Term48 → Fin 3 → K) (perm : Term48 → Term48)
    (hp : Function.Injective perm) (hs : ∀ s, l s 0 * l s 1 * l s 2 = 1)
    (he : ∀ s m, l s m • (G m * cyc p s (m+r)) =
      cyc q (perm s) m * G (m+1)) :
    GaugeEquivalent p q := by
  let GU : Fin 3 → (Mat K)ˣ := fun m => ⟨G m,Gi m,hr m,hl m⟩
  let LU := scaleUnits l hs
  let σ := Equiv.ofBijective perm ⟨hp,Finite.injective_iff_surjective.mp hp⟩
  refine ⟨GU,LU,σ,r,scaleUnits_prod l hs,?_⟩
  apply cyc_injective
  funext t m
  obtain ⟨s,rfl⟩ := σ.surjective t
  rw [move_cyc,Equiv.symm_apply_apply]
  change l s m • (G m * cyc p s (m+r) * Gi (m+1)) =
    cyc q (perm s) m
  rw [← Matrix.smul_mul,he,Matrix.mul_assoc,hr,Matrix.mul_one]

theorem equivalent_solves (p q : Dec K) (hp : p.Solves)
    (h : GaugeEquivalent p q) : q.Solves := by
  obtain ⟨G,l,σ,r,hl,rfl⟩ := h
  exact (move_solves_iff G l hl σ r p).mpr hp

theorem equivalent_rank (p q : Dec K) (hp : p.Solves)
    (h : GaugeEquivalent p q) : jacRank q = jacRank p := by
  obtain ⟨G,l,σ,r,hl,rfl⟩ := h
  exact jacRank_move G l hl σ r p hp

end Brent.Paper2.SymmetryClassification.FieldAction

namespace Brent.Paper2.SymmetryClassification.Rank
open Brent.Paper2.Early.Catalogue18 Brent.Paper2.Orbit Brent.Paper2.BinaryScheme
open scoped BigOperators

theorem normalPoint_eq_normalized (table : Array Int) (c : Rat) :
    normalPoint Rat (ofTable table) c = normalized table c := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals
    rcases a with ⟨i,j⟩
    simp [normalPoint,normalized,fromCyc,ratCyc,cycRaw,ofTable,factorIndex,
      entryIndex,div_eq_mul_inv,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem rational_gauge (p q : D) (r : Fin 3)
    (h : RawEquivalent (cyc p) (cyc q) r 1) :
    FieldAction.GaugeEquivalent p q := by
  obtain ⟨G,l,σ,hl,hf⟩ := h
  have hs (s : Term48) : l s 0 * l s 1 * l s 2 = 1 := by
    simpa only [Fin.prod_univ_three] using hl s
  let LU := FieldAction.scaleUnits l hs
  refine ⟨G,LU,σ,r,FieldAction.scaleUnits_prod l hs,?_⟩
  apply FieldAction.cyc_injective
  funext t m
  obtain ⟨s,rfl⟩ := σ.surjective t
  rw [FieldAction.move_cyc,Equiv.symm_apply_apply]
  exact (hf s m).symm

theorem rational_catalogue_rank (table : Array Int) (c : Rat) (r : Fin 3)
    (h : RawEquivalent (ratCyc (cycRaw dps48Table) 16)
      (ratCyc (cycRaw table) c) r 1) :
    FieldAction.jacRank (normalPoint Rat (ofTable table) c) = 2153 := by
  have h' : RawEquivalent (cyc (normalized dps48Table 16))
      (cyc (normalized table c)) r 1 := by
    simpa only [normalized,cyc_fromCyc] using h
  rw [normalized_dps48,← normalPoint_eq_normalized table c] at h'
  have he := FieldAction.equivalent_rank (dps48 Rat) _ dps48_rat_solves
    (rational_gauge _ _ r h')
  rw [he]
  exact dps48_jacobian_rank_rat

theorem dps48_rank_mod3 :
    FieldAction.jacRank (dps48 (ZMod 3)) = 2153 := by
  change FieldAction.jacRank (normalPoint (ZMod 3) dps48Int 16) = 2153
  unfold FieldAction.jacRank
  rw [normalized_jacobian_rank dps48Int (16 : ZMod 3) (by decide),
    Matrix.rank_eq_finrank_span_cols]
  have he : ((integralJac dps48Int).map (Int.castRingHom (ZMod 3))).col =
      (fun x : V48 => fun e : E48 =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by
    funext x e
    exact (jacobianColumn_cast dps48Int x e).symm
  rw [he]
  exact dps48_scaled_jacobian_rank_mod3

/-- Use the existing eight-bit packed catalogue tables, retaining the
authoritative table equality at the proof boundary. -/
def packedPoint8 (rows : Array Nat) : PInt where
  u s a := packedEntry rows (factorIndex s.val .u a)
  v s a := packedEntry rows (factorIndex s.val .v a)
  w s a := packedEntry rows (factorIndex s.val .w a)

theorem packedPoint8_binding (rows : Array Nat) :
    packedPoint8 rows = ofTable (unpackTable rows) := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals
    rcases a with ⟨i,j⟩
    simp only [packedPoint8,ofTable]
    rw [unpackTable_getD]
    unfold factorIndex entryIndex
    omega

def dps8 : PInt := packedPoint8 dps48PackedRows

theorem dps8_binding : dps8 = dps48Int := by
  rw [dps8,packedPoint8_binding,← dps48Table_eq_unpackTable]
  rfl

theorem ternary_catalogue_rank (p : PInt) (c : ZMod 3)
    (h : FieldAction.GaugeEquivalent
      (normalPoint (ZMod 3) dps8 16) (normalPoint (ZMod 3) p c)) :
    FieldAction.jacRank (normalPoint (ZMod 3) p c) = 2153 := by
  rw [dps8_binding] at h
  change FieldAction.GaugeEquivalent (dps48 (ZMod 3)) _ at h
  rw [FieldAction.equivalent_rank _ _ dps48_mod3_solves h]
  exact dps48_rank_mod3

def orbitRows (p : PInt) (dir : Fin 141 → Generator 48) :
    Matrix (Fin 141) V48 Int := fun i x => coefficient p (dir i) x

def orbitOriginal (p : PInt) (dir : Fin 141 → Generator 48)
    (i : Fin 141) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,orbitRows p dir i ((variableNumber 48).symm j))

theorem orbitOriginal_entry (p : PInt) (dir : Fin 141 → Generator 48)
    (i : Fin 141) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (orbitOriginal p dir i) =
      orbitRows p dir i x := by
  rw [orbitOriginal,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

theorem orbit_mod3_of_trace (p : PInt) (dir : Fin 141 → Generator 48)
    (t : Brent.PackedRank.Trace 141 2304 141)
    (hstep : ∀ i, Brent.PackedRank.checkStep 3 (orbitOriginal p dir) t i = true)
    (hpiv : ∀ i, Brent.PackedRank.checkPivot 3 t i = true)
    (hcover : ∀ i, Brent.PackedRank.checkCover t i = true)
    (horder : ∀ i, Brent.PackedRank.checkOrder t i = true) :
    ((orbitRows p dir).map (Int.castRingHom (ZMod 3))).rank = 141 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h := Brent.PackedRank.rank_of_checks (p:=3) (by decide) (variableNumber 48)
    (orbitOriginal p dir) t hstep hpiv hcover
    (Brent.PackedRank.order_of_checks _ horder)
  have he : (fun i : Fin 141 => SparseRow.decode (K:=ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (orbitOriginal p dir i)) =
      fun i x => (orbitRows p dir i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,orbitOriginal_entry]
  rw [he] at h
  exact h

theorem orbit_rows_rat (p : PInt) (dir : Fin 141 → Generator 48)
    (h : ((orbitRows p dir).map (Int.castRingHom (ZMod 3))).rank = 141) :
    ((orbitRows p dir).map (Int.castRingHom Rat)).rank = 141 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height ((orbitRows p dir).map (Int.castRingHom Rat))
  · rw [← h]
    exact rank_rat_ge_mod3 _

theorem orbitRank_of_rows {K : Type*} [Field K] (p : PInt) (c : K) (hc : c ≠ 0)
    (dir : Fin 141 → Generator 48)
    (h : ((orbitRows p dir).map (Int.castRingHom K)).rank = 141) :
    Module.finrank K (LinearMap.range (orbitDifferential (normalPoint K p c))) = 141 := by
  apply le_antisymm (orbit_rank_le_141 _)
  let A := (orbitRows p dir).map (Int.castRingHom K)
  have hli : LinearIndependent K A.row := by
    apply linearIndependent_of_finrank_span_eq_card
    rw [← Matrix.rank_eq_finrank_span_row]
    simpa [A] using h
  have he : A.row = orbitScaleLinear c ∘ (coefficient (normalPoint K p c) ∘ dir) := by
    funext i x
    exact normal_coefficient_binding p c hc (dir i) x
  rw [he] at hli
  have hi := hli.of_comp (orbitScaleLinear c)
  rw [orbitDifferential_range]
  have hle : Submodule.span K (Set.range (coefficient (normalPoint K p c) ∘ dir)) ≤
      Submodule.span K (Set.range (coefficient (normalPoint K p c))) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨dir i,rfl⟩
  have hz := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hi,Fintype.card_fin] at hz

end Brent.Paper2.SymmetryClassification.Rank
