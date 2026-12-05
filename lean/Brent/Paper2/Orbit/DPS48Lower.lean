import Brent.Paper2.Orbit.InverseCertificates.DPS48
import Brent.Paper2.Orbit.Families
import Brent.Paper2.RationalUpper
import Brent.Paper2.Residual.ModularMinor

/-! The original rational DPS48 point has an exact algebraic family
of 141 independent orbit directions, not merely 141 tangent vectors. -/
namespace Brent.Paper2.Orbit.DPS48

private theorem rank_mod3_inverse :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3)))) = 141 := by
  have h := Brent.PackedRank.RightInverse.rank_lower (p := 3) (by decide)
    (variableNumber 48) original InverseCertificates.DPS48.witness
    InverseCertificates.DPS48.checked
  have he : (fun i : Fin 141 => SparseRow.decode (K := ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (original i)) =
      fun i x => (rowInt i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,original_entry]
  rw [he] at h
  let N : Matrix (Fin 141) V48 (ZMod 3) := fun i x => (rowInt i x : ZMod 3)
  have hu : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3)))) ≤ 141 := by
    have hu := Matrix.rank_le_card_height N
    rw [Matrix.rank_eq_finrank_span_row,Fintype.card_fin] at hu
    exact hu
  exact le_antisymm hu h

def M : Matrix (Fin 141) V48 Int := rowInt

theorem rank_int_to_rat : (M.map (Int.castRingHom Rat)).rank=141 := by
  let N := M.map (Int.castRingHom (ZMod 3))
  have hN : N.rank=141 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact rank_mod3_inverse
  obtain ⟨f,g,hdet⟩ := Census.Minors.exists_minor_ne_zero N
    (n:=141) (by rw [hN])
  have hz : ((M.submatrix f g).map (Int.castRingHom (ZMod 3))).det≠0 := hdet
  have hrat := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hz)
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (M.map (Int.castRingHom Rat))
  · by_contra hn
    exact hrat (Census.Minors.det_submatrix_eq_zero _ f g (by omega))

theorem independent_scaled : LinearIndependent Rat
    (fun i : Fin 141 => fun x : V48 => (rowInt i x : Rat)) := by
  have h := rank_int_to_rat
  rw [Matrix.rank_eq_finrank_span_row] at h
  apply linearIndependent_of_finrank_span_eq_card
  simpa [M,Matrix.row] using h

def multiplier (x : V48) : Rat := match x.2.1 with
  | .u => 1
  | .v => 1
  | .w => 16

theorem multiplier_nonzero (x : V48) : multiplier x≠0 := by
  rcases x with ⟨s,m,a⟩
  cases m <;> norm_num [multiplier]

theorem row_binding (i : Fin 141) (x : V48) :
    (rowInt i x : Rat)=multiplier x*coefficient (dps48 Rat) (directions i) x := by
  obtain ⟨s,m,a,b⟩ := x
  cases m <;>
    simp [rowInt,multiplier,coefficient,dps48,Decomposition.vertexUnitCoefficient,
      scalarDirection,apply_ite] <;> split_ifs <;> push_cast <;> ring

noncomputable def rescaleLinear : (V48 → Rat) →ₗ[Rat] V48 → Rat where
  toFun v x := multiplier x*v x
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [mul_left_comm]

theorem independent : LinearIndependent Rat
    (coefficient (dps48 Rat) ∘ directions) := by
  have h : rescaleLinear ∘ (coefficient (dps48 Rat) ∘ directions) =
      fun i : Fin 141 => fun x : V48 => (rowInt i x : Rat) := by
    funext i x
    exact (row_binding i x).symm
  have hi : LinearIndependent Rat (rescaleLinear ∘ (coefficient (dps48 Rat) ∘ directions)) :=
    h.symm ▸ independent_scaled
  exact hi.of_comp rescaleLinear

theorem lower : 141 ≤ ringKrullDim DPS48LocalRing :=
  Orbit.lower_of_directions (dps48 Rat) directions dps48_rat_solves independent

end Brent.Paper2.Orbit.DPS48
