import Brent.Paper2.Archive.Ambient.NormalDerivative
import Brent.Paper2.Archive.Transport.Certified
import Brent.Paper2.Archive.Transport.SourceReader

/-! Publication bindings for Appendix F, audit items 31, 33, 34.
Reuse the existing exact arithmetic certificates. The new numerical
checks concern only small index sets, not the large tensor/rank data.
This module neither assumes the modular rank is the rational rank
nor replaces the rational differential equation by a marked sample. -/

noncomputable section

namespace Brent.Paper2.Archive.AmbientChart.Publication
open SparseRat TransportCheck Differential
open scoped AmbientChart BigOperators

section Incidence

/-- At a vertex, the outgoing column and incoming covector belonging
to the same exterior term are read from the actual outer-product
constructor. The last mode is transposed in that constructor. -/
def exteriorPair (m : Fin 3) (q : Fin 32) : Fin 8 × Fin 8 :=
  if m = 0 then (lineIds q 0,lineIds q 5)
  else if m = 1 then (lineIds q 2,lineIds q 1)
  else (lineIds q 4,lineIds q 3)

/-- All 32 pairs per vertex are distinct. They are exactly the
complement of the 32 ordered exterior pairs at that vertex.
This is an index comparison against the stored incidence graph,
not authentication of an independently supplied archive. -/
theorem incidence_pairs_injective : ∀ m : Fin 3, Function.Injective (pairs m) := by
  decide +kernel

theorem exterior_pairs_injective : ∀ m : Fin 3, Function.Injective (exteriorPair m) := by
  decide +kernel

theorem incidence_partition : ∀ m : Fin 3, ∀ a b : Fin 8,
    (∃ i : Fin 32, pairs m i = (a,b)) ↔
      ¬ ∃ q : Fin 32, exteriorPair m q = (a,b) := by
  decide +kernel

theorem incidence_count : Fintype.card (Fin 3 × Fin 32) = 96 := by decide

/-- The scalar product of the actual line numerators, interpreted
in the full six-variable polynomial ring. -/
theorem incidence_dot (m : Fin 3) (i : Fin 32) :
    (∑ j : Fin 4, denote (line0 m (pairs m i).1 j) *
      denote (line1 m (pairs m i).2 j)) = 0 := by
  simpa only [pairing,denote_sumFin,denote_mulP] using incidence_identity m i

def xIndex (m : Fin 3) : Fin 6 := ⟨2*m.val,by have := m.isLt; omega⟩
def yIndex (m : Fin 3) : Fin 6 := ⟨2*m.val+1,by have := m.isLt; omega⟩

variable {K : Type*} [Field K]
variable (E : P 6 →+* K)

/-- Actual vector and covector, with the two denominators specified
by the recovered rational line formulas. -/
def lineVector (m : Fin 3) (a : Fin 8) (j : Fin 4) : K :=
  E (denote (line0 m a j)) / E (denote (t (yIndex m)))

def lineCovector (m : Fin 3) (b : Fin 8) (j : Fin 4) : K :=
  E (denote (line1 m b j)) / E (denote (t (xIndex m)))

/-- The 96 equations hold as rational identities, not merely as
checks of their marked values. The denominators specify their domain. -/
theorem incidence_rational (m : Fin 3) (i : Fin 32) :
    (∑ j : Fin 4, lineVector E m (pairs m i).1 j *
      lineCovector E m (pairs m i).2 j) = 0 := by
  have h := congrArg E (incidence_dot m i)
  simp only [map_sum,map_mul,map_zero] at h
  simp only [lineVector,lineCovector,div_mul_div_comm]
  rw [← Finset.sum_div,h,zero_div]

theorem incidence_nonexterior (m : Fin 3) (a b : Fin 8)
    (h : ¬ ∃ q : Fin 32, exteriorPair m q = (a,b)) :
    (∑ j : Fin 4, lineVector E m a j * lineCovector E m b j) = 0 := by
  obtain ⟨i,hi⟩ := (incidence_partition m a b).mpr h
  simpa only [hi] using incidence_rational E m i

end Incidence

section NormalRank

/-- The manuscript's full tensor projection: J minus
(E0 L0 ⊗ E1 L1 ⊗ E2 L2) J. Rows index ambient coordinate
directions, as in the transpose convention of the stored witness. -/
def paperProjected : Matrix (Fin 2304) (Fin 4096) Rat :=
  fun j k =>
    let i : Large := (tensorIndex k 0,tensorIndex k 1,tensorIndex k 2)
    factorVariation j 0 i.1 * factorVariation j 1 i.2.1 *
      factorVariation j 2 i.2.2 -
    ∑ e : Equation, embedTensor vMark i e *
      (factorVariation j 0 (pivots 0 e.1) *
       factorVariation j 1 (pivots 1 e.2.1) *
       factorVariation j 2 (pivots 2 e.2.2))

/-- Identify the full tensor-space subtraction with the efficient
rank-one three-mode contraction already used by the checker. -/
theorem paperProjected_eq : paperProjected = normalQ := by
  ext j k
  unfold paperProjected
  rw [FormalSource.project_rank_one vMark (factorVariation j)]
  rfl

theorem source_rank_499 : sourceQ.rank = 499 := source_rank

theorem projected_normal_rank_1805 : paperProjected.rank = 1805 := by
  rw [paperProjected_eq]
  exact projected_rank

/-- This is the exact characteristic-zero upper bound certificate. -/
theorem source_projected_annihilation : sourceQ * paperProjected = 0 := by
  rw [paperProjected_eq]
  exact rational_annihilation

/-- The nonsingular minor is the differential of the selected actual
normal equations, not a certificate for an unrelated matrix. -/
theorem actual_normal_minor :
    (Matrix.of fun (l j : FormalSource.Normal) =>
      SeriesJets.first (Sum.inr l : FormalSource.Params)
        (FormalSource.projection j)).det ≠ 0 := by
  have he : (Matrix.of fun (l j : FormalSource.Normal) =>
      SeriesJets.first (Sum.inr l : FormalSource.Params)
        (FormalSource.projection j)) = normalQ.submatrix normalRows normalCols := by
    ext l j
    exact FormalSource.first_projection j l
  rw [he]
  exact normal_minor

end NormalRank

end Brent.Paper2.Archive.AmbientChart.Publication

namespace Brent.Paper2.Archive.ActualTransport.Publication
open SparseRat TransportCheck
open scoped BigOperators

theorem equation_count : Fintype.card Equation = 512 := by decide

theorem encode_decode (n : Fin 512) : encode (decode n) = n := by
  apply Fin.ext
  have hn := n.isLt
  change 64*(n.val/64%8)+8*(n.val/8%8)+n.val%8=n.val
  omega

def equationIndex : Equation ≃ Fin 512 where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

/-- Every stored tensor and transport polynomial is read from the
same certified text; this binds the coefficients to the source reader. -/
theorem original_data_binding :
    actual = SourceReader.fromReader (fun i => TransportLineData.lineList.getD i []) :=
  SourceReader.actual_eq_reader

theorem marked_common_denominator : mark actual.commonDen = -8 := commonDen_mark

theorem marked_denominators :
    (∀ e : Equation, mark (actual.tensorDen e) ≠ 0) ∧
      (∀ i : Idx, mark (actual.coefficientDen i) ≠ 0) :=
  ⟨tensor_den_mark,coefficient_den_mark⟩

section Field
variable {K : Type*} [Field K] (E : P 6 →+* K)

def T (e : Equation) : K :=
  E (denote (actual.tensorNum e)) / E (denote (actual.tensorDen e))

def scaledT (e : Equation) : K := E (denote (actual.scaled e))

def coeffAt (i : Idx) : K :=
  E (denote (actual.coefficientNum i)) / E (denote (actual.coefficientDen i))

def derivativeAt (i : Fin 6) (e : Equation) : K :=
  E (MvPolynomial.pderiv i (denote (actual.scaled e)))

theorem scaledT_eq (e : Equation) (h : E (denote (actual.tensorDen e)) ≠ 0) :
    scaledT E e = E (denote actual.scale) * T E e := by
  have he := congrArg E (tensorBinding e)
  simp only [map_mul] at he
  unfold scaledT T
  rw [mul_div_assoc]
  apply (eq_div_iff h).mpr
  simpa only [mul_comm (E (denote (actual.scaled e)))] using he.symm

theorem cleared_eq (i : Idx) (h : E (denote (actual.coefficientDen i)) ≠ 0) :
    E (denote (actual.cleared i)) = E (denote actual.commonDen) * coeffAt E i := by
  have he := congrArg E (coefficientBinding i)
  simp only [map_mul] at he
  unfold coeffAt
  rw [mul_div_assoc]
  apply (eq_div_iff h).mpr
  simpa only [mul_comm (E (denote (actual.cleared i)))] using he.symm

/-- The T in the transport certificate is the pivot subtensor of the
actual ambient residual, with its original exterior denominator. -/
theorem target_is_pivot_subtensor (e : Equation)
    (hd : E (denote AmbientChart.denominator) ≠ 0)
    (ht : E (denote (actual.tensorDen e)) ≠ 0) :
    T E e = E (denote (AmbientChart.residual
      (AmbientChart.pivots 0 e.1) (AmbientChart.pivots 1 e.2.1)
      (AmbientChart.pivots 2 e.2.2))) / E (denote AmbientChart.denominator) := by
  have h := congrArg E (AmbientChart.residual_projected e.1 e.2.1 e.2.2)
  simp only [map_mul] at h
  unfold T
  apply (div_eq_div_iff ht hd).mpr
  simpa only [mul_comm] using h.symm

/-- F4 without clearing denominators, at every point of its domain.
Equivalently this can be interpreted in the rational function field.
The derivative is of the scaled polynomial, just as in the manuscript. -/
theorem F4 (e : Equation)
    (hD : E (denote actual.commonDen) ≠ 0)
    (hC : ∀ i : Idx, E (denote (actual.coefficientDen i)) ≠ 0) :
    derivativeAt E 2 e =
      (∑ m : Fin 3, ∑ j : Fin 8,
        coeffAt E (modeIdx e m j) * scaledT E (replaceMode e m j)) +
      ∑ i : Fin 6, if i = 2 then 0 else
        coeffAt E (baseIdx i) * derivativeAt E i e := by
  let d := E (denote actual.commonDen)
  have hmode :
      (∑ m : Fin 3, ∑ j : Fin 8,
        E (denote (actual.cleared (modeIdx e m j))) * scaledT E (replaceMode e m j)) =
      d * (∑ m : Fin 3, ∑ j : Fin 8,
        coeffAt E (modeIdx e m j) * scaledT E (replaceMode e m j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cleared_eq E _ (hC _),mul_assoc]
  have hbase :
      (∑ i : Fin 6, if i = 2 then 0 else
        E (denote (actual.cleared (baseIdx i))) * derivativeAt E i e) =
      d * (∑ i : Fin 6, if i = 2 then 0 else
        coeffAt E (baseIdx i) * derivativeAt E i e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=2
    · simp [hi]
    · simp only [if_neg hi]
      rw [cleared_eq E _ (hC _),mul_assoc]
  have h := congrArg E (allTransport e)
  simp only [map_mul,map_add,map_sum,apply_ite,map_zero] at h
  change d * derivativeAt E 2 e =
      (∑ m : Fin 3, ∑ j : Fin 8,
        E (denote (actual.cleared (modeIdx e m j))) * scaledT E (replaceMode e m j)) +
      ∑ i : Fin 6, if i=2 then 0 else
        E (denote (actual.cleared (baseIdx i))) * derivativeAt E i e at h
  rw [hmode,hbase,← mul_add] at h
  exact mul_left_cancel₀ hD h

theorem F4_all_512
    (hD : E (denote actual.commonDen) ≠ 0)
    (hC : ∀ i : Idx, E (denote (actual.coefficientDen i)) ≠ 0)
    (n : Fin 512) :
    derivativeAt E 2 (equationIndex.symm n) =
      (∑ m : Fin 3, ∑ j : Fin 8,
        coeffAt E (modeIdx (equationIndex.symm n) m j) *
          scaledT E (replaceMode (equationIndex.symm n) m j)) +
      ∑ i : Fin 6, if i = 2 then 0 else
        coeffAt E (baseIdx i) * derivativeAt E i (equationIndex.symm n) :=
  F4 E _ hD hC

end Field
end Brent.Paper2.Archive.ActualTransport.Publication

end
