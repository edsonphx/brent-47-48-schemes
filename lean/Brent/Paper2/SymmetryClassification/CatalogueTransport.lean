import Brent.Paper2.SymmetryClassification.SchemeTransport
import Brent.Paper2.Early.Catalogue18.All
import Brent.Paper2.TensorSlices.DPS48Tensor
import Brent.Paper2.DPS48Coordinates
import Brent.Paper2.RationalUpper

/-! Bind the explicit cyclic certificate to the actual ordered Brent
coordinates. The third cyclic factor is the transpose of the direct output.
The certificate has destination term sigma(s), so the pullback uses sigma^-1.
No equality of orbit fingerprints is used. -/
namespace Brent.Paper2.SymmetryClassification
open Brent.BinaryScheme Brent.Paper2.Early.Catalogue18
open scoped BigOperators

abbrev D := Decomposition Rat Vertex Term48

def cyc (d : D) (s : Term48) (m : Fin 3) : M :=
  fun i j => if m = 0 then d.u s (i,j)
    else if m = 1 then d.v s (i,j) else d.w s (j,i)

def fromCyc (X : Term48 → Fin 3 → M) : D :=
  ⟨fun s a => X s 0 a.1 a.2,
   fun s a => X s 1 a.1 a.2,
   fun s a => X s 2 a.2 a.1⟩

theorem cyc_fromCyc (X : Term48 → Fin 3 → M) : cyc (fromCyc X) = X := by
  funext s m i j
  fin_cases m <;> rfl

theorem fromCyc_cyc (d : D) : fromCyc (cyc d) = d := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals rcases a with ⟨i,j⟩; rfl

theorem cyc_injective : Function.Injective cyc :=
  Function.LeftInverse.injective fromCyc_cyc

/-- Transposition reverses the order of the two inverse identities. -/
def transposeUnit (P : Mˣ) : Mˣ :=
  ⟨P.val.transpose, P.inv.transpose,
    by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩

private theorem scalar_nonzero (l : Term48 → Fin 3 → Rat)
    (hl : ∀ s, ∏ m, l s m = 1) (s : Term48) (m : Fin 3) :
    l s m ≠ 0 := by
  have h := hl s
  rw [Fin.prod_univ_three] at h
  fin_cases m <;> intro hz <;> simp_all

def connected (G : Fin 3 → Mˣ) (l : Term48 → Fin 3 → Rat)
    (hl : ∀ s, ∏ m, l s m = 1) : ConnectedAction Rat Vertex Term48 where
  P := transposeUnit (G 0)
  Q := transposeUnit (G 1)
  T := transposeUnit (G 2)
  l := fun s => Units.mk0 (l s 0) (scalar_nonzero l hl s 0)
  m := fun s => Units.mk0 (l s 1) (scalar_nonzero l hl s 1)

private theorem third_scale (l : Term48 → Fin 3 → Rat)
    (hl : ∀ s, ∏ m, l s m = 1) (s : Term48) :
    (l s 0)⁻¹ * (l s 1)⁻¹ = l s 2 := by
  have h := hl s
  rw [Fin.prod_univ_three] at h
  have h0 := scalar_nonzero l hl s 0
  have h1 := scalar_nonzero l hl s 1
  field_simp [h0,h1] <;> nlinarith [h]

private theorem id_matrix_unit (P : Mˣ) :
    Units.map (RingHom.id Rat).mapMatrix.toMonoidHom P = P := by
  apply Units.ext
  ext i j
  rfl

private theorem id_scalar_unit (a : Ratˣ) :
    Units.map (RingHom.id Rat).toMonoidHom a = a := by
  apply Units.ext
  rfl

/-- Direct-output changeBasis convention equals the cyclic gauge action. -/
theorem connected_cyc (G : Fin 3 → Mˣ) (l : Term48 → Fin 3 → Rat)
    (hl : ∀ s, ∏ m, l s m = 1) (d : D) (s : Term48) (m : Fin 3) :
    cyc ((connected G l hl).act (RingHom.id Rat) d) s m =
      l s m • ((G m : M) * cyc d s m * ↑(G (m+1))⁻¹) := by
  simp only [ConnectedAction.act, id_matrix_unit, id_scalar_unit]
  fin_cases m
  · ext i j
    change l s 0 * (((G 0 : M).transpose).transpose *
      (fun i j => d.u s (i,j)) * ((↑(G 1)⁻¹ : M).transpose).transpose) i j = _
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose] <;> rfl
  · ext i j
    change l s 1 * (((G 1 : M).transpose).transpose *
      (fun i j => d.v s (i,j)) * ((↑(G 2)⁻¹ : M).transpose).transpose) i j = _
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose] <;> rfl
  · have hthird := third_scale l hl s
    have hmat :
        ((G 2 : M) * cyc d s 2 * ↑(G 0)⁻¹) =
          ((↑(G 0)⁻¹ : M).transpose *
            (fun i j => d.w s (i,j)) * (G 2 : M).transpose).transpose := by
      simp [cyc, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat]
    ext i j
    change (l s 0)⁻¹ * (l s 1)⁻¹ *
      (((↑(G 0)⁻¹ : M).transpose *
        (fun i j => d.w s (i,j)) * (G 2 : M).transpose) j i) =
      l s 2 * (((↑(G 0)⁻¹ : M).transpose *
        (fun i j => d.w s (i,j)) * (G 2 : M).transpose) j i)
    rw [hthird]

noncomputable def rotate (r : Fin 3) (d : D) : D :=
  if r = 0 then d else if r = 1 then
    (Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint d
  else
    (Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint
      ((Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint d)

theorem rotate_cyc (r : Fin 3) (d : D) (s : Term48) (m : Fin 3) :
    cyc (rotate r d) s m = cyc d s (m+r) := by
  fin_cases r <;> fin_cases m <;> ext i j <;> rfl

theorem rotate_solves (r : Fin 3) (d : D) (hd : d.Solves) :
    (rotate r d).Solves := by
  fin_cases r
  · exact hd
  · exact (Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint_solves d hd
  · exact (Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint_solves _
      ((Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pullPoint_solves d hd)

noncomputable def rotateLocalEquiv (r : Fin 3) (d : D) (hd : d.Solves) :
    PointLocalRing (rotate r d) (rotate_solves r d hd) ≃+* PointLocalRing d hd := by
  fin_cases r
  · exact RingEquiv.refl _
  · exact (Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)).pointLocalEquiv d hd
  · let g := Brent.BinaryScheme.rotation (R:=Rat) (α:=Vertex) (ι:=Term48)
    exact (g.pointLocalEquiv (g.pullPoint d) (g.pullPoint_solves d hd)).trans
      (g.pointLocalEquiv d hd)

noncomputable def permute (σ : Equiv.Perm Term48) (d : D) : D :=
  (Brent.BinaryScheme.termPermutation (R:=Rat) (α:=Vertex) σ.symm).pullPoint d

theorem permute_cyc (σ : Equiv.Perm Term48) (d : D) (s : Term48) (m : Fin 3) :
    cyc (permute σ d) (σ s) m = cyc d s m := by
  fin_cases m <;> ext i j <;>
    simp [permute, cyc, EquationSymmetry.pullPoint, Brent.BinaryScheme.termPermutation,
      Brent.BinaryScheme.termVars, Decomposition.coordinates]

theorem permute_solves (σ : Equiv.Perm Term48) (d : D) (hd : d.Solves) :
    (permute σ d).Solves :=
  (Brent.BinaryScheme.termPermutation (R:=Rat) (α:=Vertex) σ.symm).pullPoint_solves d hd

noncomputable def permuteLocalEquiv (σ : Equiv.Perm Term48) (d : D) (hd : d.Solves) :
    PointLocalRing (permute σ d) (permute_solves σ d hd) ≃+* PointLocalRing d hd :=
  (Brent.BinaryScheme.termPermutation (R:=Rat) (α:=Vertex) σ.symm).pointLocalEquiv d hd

/-- The witnesses in RawEquivalent give an actual local-ring isomorphism
and certify the destination tensor identity, not just orbit membership. -/
theorem rawEquivalent_marked (d e : D) (r : Fin 3) (hd : d.Solves)
    (h : RawEquivalent (cyc d) (cyc e) r 1) :
    ∃ he : e.Solves, Nonempty (PointLocalRing e he ≃+* PointLocalRing d hd) := by
  obtain ⟨G,l,σ,hl,hf⟩ := h
  let a := rotate r d
  have ha := rotate_solves r d hd
  let g := connected G l hl
  let b := g.act (RingHom.id Rat) a
  have hb := g.act_solves (RingHom.id Rat) ha
  have heq : permute σ b = e := by
    apply cyc_injective
    funext t m
    obtain ⟨s,rfl⟩ := σ.surjective t
    rw [permute_cyc]
    change cyc (g.act (RingHom.id Rat) (rotate r d)) s m = _
    rw [connected_cyc, rotate_cyc]
    exact (hf s m).symm
  have hc := permute_solves σ b hb
  have he : e.Solves := heq ▸ hc
  refine ⟨he, ⟨?_⟩⟩
  cases heq
  exact (permuteLocalEquiv σ b hb).trans
    ((g.pointLocalEquiv a ha).trans (rotateLocalEquiv r d hd))

/-- Interpret a stored integral table by dividing its direct output by the
stored product scale, exactly as in Paper2.Data.dps48. -/
def normalized (table : Array Int) (scale : Rat) : D :=
  fromCyc (ratCyc (cycRaw table) scale)

theorem normalized_dps48 : normalized dps48Table 16 = dps48 Rat := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals
    rcases a with ⟨i,j⟩
    simp [normalized, fromCyc, ratCyc, cycRaw, dps48, dps48Int,
      ofTable, factorIndex, entryIndex, div_eq_mul_inv, Matrix.smul_apply,
      smul_eq_mul, mul_comm]

/-- Uniform transport for every one of the 18 catalogue certificates. -/
theorem catalogue_marked (table : Array Int) (scale : Rat) (r : Fin 3)
    (h : RawEquivalent (ratCyc (cycRaw dps48Table) 16)
      (ratCyc (cycRaw table) scale) r 1) :
    ∃ hs : (normalized table scale).Solves,
      Nonempty (PointLocalRing (normalized table scale) hs ≃+*
        PointLocalRing (dps48 Rat) dps48_rat_solves) := by
  have hcyc : RawEquivalent (cyc (normalized dps48Table 16))
      (cyc (normalized table scale)) r 1 := by
    simpa only [normalized, cyc_fromCyc] using h
  rw [normalized_dps48] at hcyc
  exact rawEquivalent_marked (dps48 Rat) _ r dps48_rat_solves hcyc

theorem accurate_marked :
    ∃ hs : (normalized accurate.table 16).Solves,
      Nonempty (PointLocalRing (normalized accurate.table 16) hs ≃+*
        PointLocalRing (dps48 Rat) dps48_rat_solves) :=
  catalogue_marked accurate.table 16 1 equivalent_accurate

end Brent.Paper2.SymmetryClassification
