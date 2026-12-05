import Brent.Paper2.BinaryScheme.OrbitTangent
import Brent.Paper2.Orbit.DPS48Lower

/-! The three scalar gauge vectors are actual elements of the kernel of
the numbered 144-column differential, for every 48-term decomposition.
The rank lower bound uses the existing 141 independent DPS48 directions. -/
namespace Brent.Paper2.SymmetryClassification
open Brent.Paper2.Orbit Brent.Paper2.BinaryScheme
open scoped BigOperators

variable {K : Type*} [Field K]

def diagonalIndex (h : Fin 3) (i : Vertex) : Generator 48 :=
  ⟨16*h.val + 5*i.val, by omega⟩

def termIndex (s : Term48) (m : Fin 2) : Generator 48 :=
  ⟨48 + 2*s.val + m.val, by omega⟩

private theorem diag_lt (h : Fin 3) (i : Vertex) :
    (diagonalIndex h i).val < 48 := by
  change 16*h.val + 5*i.val < 48
  omega

private theorem term_ge (s : Term48) (m : Fin 2) :
    48 ≤ (termIndex s m).val := by
  change 48 ≤ 48 + 2*s.val + m.val
  omega

theorem coefficient_diagonal (p : Decomposition K Vertex Term48)
    (h : Fin 3) (i : Vertex) (s : Term48) (m : Mode) (a b : Vertex) :
    coefficient p (diagonalIndex h i) (s,m,(a,b)) =
      p.vertexUnitCoefficient h i i s m a b := by
  have h0 : Fin.ofNat 3 ((diagonalIndex h i).val/16) = h := by
    fin_cases h <;> fin_cases i <;> decide
  have h1 : Fin.ofNat 4 ((diagonalIndex h i).val/4) = i := by
    fin_cases h <;> fin_cases i <;> decide
  have h2 : Fin.ofNat 4 (diagonalIndex h i).val = i := by
    fin_cases h <;> fin_cases i <;> decide
  simp only [coefficient, if_pos (diag_lt h i), h0, h1, h2]

private theorem scalarDirection_term (s t : Term48) (m n : Fin 2) :
    scalarDirection (R:=K) (termIndex s m) t n =
      if s = t ∧ m = n then 1 else 0 := by
  have h0 : ((termIndex s m).val-48)/2 = s.val := by
    change (48+2*s.val+m.val-48)/2 = s.val
    omega
  have h1 : ((termIndex s m).val-48)%2 = m.val := by
    change (48+2*s.val+m.val-48)%2 = m.val
    omega
  simp only [scalarDirection, term_ge s m, true_and, h0, h1, Fin.val_inj]

/-- Sum of the four diagonal matrix-unit directions at a vertex. -/
def diagVec (h : Fin 3) : Generator 48 → K :=
  ∑ i : Vertex, Pi.single (diagonalIndex h i) 1

/-- Simultaneous scalar direction on every term. -/
def termVec (m : Fin 2) : Generator 48 → K :=
  ∑ s : Term48, Pi.single (termIndex s m) 1

def gaugeVec (h : Fin 3) : Generator 48 → K :=
  if h = 0 then diagVec 0 - termVec 0
  else if h = 1 then diagVec 1 + termVec 0 - termVec 1
  else diagVec 2 + termVec 1

private theorem orbit_single (p : Decomposition K Vertex Term48)
    (g : Generator 48) :
    orbitDifferential p (Pi.single g 1) = coefficient p g := by
  funext x
  simp [orbitDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, Finset.sum_ite_eq',
    Finset.sum_ite_eq, eq_comm]

private theorem orbit_diag (p : Decomposition K Vertex Term48) (h : Fin 3)
    (s : Term48) (m : Mode) (a b : Vertex) :
    orbitDifferential p (diagVec h) (s,m,(a,b)) =
      ∑ i : Vertex, p.vertexUnitCoefficient h i i s m a b := by
  simp only [diagVec, map_sum, Finset.sum_apply, orbit_single, coefficient_diagonal]

private theorem orbit_term (p : Decomposition K Vertex Term48) (n : Fin 2)
    (s : Term48) (m : Mode) (a b : Vertex) :
    orbitDifferential p (termVec n) (s,m,(a,b)) =
      match m with
      | .u => if n = 0 then p.u s (a,b) else 0
      | .v => if n = 1 then p.v s (a,b) else 0
      | .w => -p.w s (a,b) := by
  have hge (t : Term48) : ¬ (termIndex t n).val < 48 := by
    have := term_ge t n
    omega
  simp only [termVec, map_sum, Finset.sum_apply, orbit_single]
  fin_cases n <;> cases m <;>
    simp [coefficient, hge, scalarDirection_term, Finset.sum_ite_eq',
      Finset.sum_ite_eq, ite_mul, Finset.sum_neg_distrib, eq_comm]

/-- No numerical certificate is needed for these universal kernel vectors. -/
theorem gaugeVec_mem_ker (p : Decomposition K Vertex Term48) (h : Fin 3) :
    gaugeVec h ∈ LinearMap.ker (orbitDifferential p) := by
  apply LinearMap.mem_ker.mpr
  funext x
  rcases x with ⟨s,m,a,b⟩
  fin_cases h <;> cases m <;>
    simp [gaugeVec, map_add, map_sub, orbit_diag, orbit_term,
      Decomposition.vertexUnitCoefficient, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.sum_neg_distrib, eq_comm]

private theorem termVec_diag (m : Fin 2) (h : Fin 3) :
    termVec (K:=K) m (diagonalIndex h 0) = 0 := by
  have hn (s : Term48) : termIndex s m ≠ diagonalIndex h 0 := by
    intro he
    have a := term_ge s m
    have b := diag_lt h 0
    rw [he] at a
    omega
  simp [termVec, Finset.sum_apply, Pi.single_apply, hn, eq_comm]

private theorem diagVec_diag (h k : Fin 3) :
    diagVec (K:=K) h (diagonalIndex k 0) = if h=k then 1 else 0 := by
  fin_cases h <;> fin_cases k <;>
    simp [diagVec, Finset.sum_apply, Pi.single_apply, Fin.sum_univ_succ,
      diagonalIndex]

theorem gaugeVec_diag (h k : Fin 3) :
    gaugeVec (K:=K) h (diagonalIndex k 0) = if h=k then 1 else 0 := by
  fin_cases h <;> simp [gaugeVec, diagVec_diag, termVec_diag]

def evalDiagonal : (Generator 48 → K) →ₗ[K] Fin 3 → K where
  toFun v h := v (diagonalIndex h 0)
  map_add' x y := rfl
  map_smul' c x := rfl

theorem gaugeVec_independent : LinearIndependent K (gaugeVec (K:=K)) := by
  have he : evalDiagonal (K:=K) ∘ gaugeVec =
      fun h => Pi.basisFun K (Fin 3) h := by
    funext h k
    simp [evalDiagonal, gaugeVec_diag, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hi : LinearIndependent K (evalDiagonal (K:=K) ∘ gaugeVec) := by
    rw [he]
    exact (Pi.basisFun K (Fin 3)).linearIndependent
  exact hi.of_comp evalDiagonal

theorem orbit_kernel_ge_three (p : Decomposition K Vertex Term48) :
    3 ≤ Module.finrank K (LinearMap.ker (orbitDifferential p)) := by
  have hle : Submodule.span K (Set.range (gaugeVec (K:=K))) ≤
      LinearMap.ker (orbitDifferential p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact gaugeVec_mem_ker p h
  have h := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card gaugeVec_independent, Fintype.card_fin] at h

theorem orbit_rank_le_141 (p : Decomposition K Vertex Term48) :
    Module.finrank K (LinearMap.range (orbitDifferential p)) ≤ 141 := by
  have h := (orbitDifferential p).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  change _ + _ = 144 at h
  have hk := orbit_kernel_ge_three p
  omega

theorem dps48_orbit_rank :
    Module.finrank Rat (LinearMap.range (orbitDifferential (dps48 Rat))) = 141 := by
  apply le_antisymm (orbit_rank_le_141 _)
  rw [orbitDifferential_range]
  have hle : Submodule.span Rat
      (Set.range (coefficient (dps48 Rat) ∘ DPS48.directions)) ≤
      Submodule.span Rat (Set.range (coefficient (dps48 Rat))) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨DPS48.directions i,rfl⟩
  have h := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card DPS48.independent, Fintype.card_fin] at h

theorem dps48_orbit_kernel_dimension :
    Module.finrank Rat (LinearMap.ker (orbitDifferential (dps48 Rat))) = 3 := by
  have h := (orbitDifferential (dps48 Rat)).finrank_range_add_finrank_ker
  rw [dps48_orbit_rank, Module.finrank_fintype_fun_eq_card] at h
  change 141 + _ = 144 at h
  omega

end Brent.Paper2.SymmetryClassification
