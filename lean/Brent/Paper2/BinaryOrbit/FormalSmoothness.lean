import Brent.Paper2.BinaryOrbit.SquareZeroCorrection
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! The actual localized Brent scheme is formally smooth at every binary
representative after arbitrary field extension. This applies the selected
equation comparison and proves the square-zero algebra-hom lifting property,
including the localization denominators and arbitrary coefficient rings.
It does not merely identify a formal power-series model. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme MvPolynomial
open scoped BigOperators
noncomputable section

section Evaluation
variable {R S : Type} [CommRing R] [CommRing S]

def genericFactors (R : Type) [CommRing R] :
    Decomposition (MvPolynomial (Variable Vertex Term47) R) Vertex Term47 :=
  correctionOf X

theorem map_correctionOf (h : R →+* S) (v : Variable Vertex Term47 → R) :
    (correctionOf v).map h = correctionOf (fun x => h (v x)) := by
  rfl

theorem correctionOf_self (d : Decomposition R Vertex Term47) :
    correctionOf d.coordinates = d := by
  cases d
  rfl

theorem selectedResidual_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term47) (eqn : Fin n → Eq47) (i : Fin n) :
    selectedResidual (d.map h) eqn i = h (selectedResidual d eqn i) := by
  simp [selectedResidual,Decomposition.entry,Decomposition.map,
    matrixMultiplicationEntry,apply_ite h,map_sum,map_mul]

theorem selectedMinor_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term47) (eqn : Fin n → Eq47)
    (col : Fin n → Variable Vertex Term47) :
    selectedMinor (d.map h) eqn col = (selectedMinor d eqn col).map h := by
  ext i j
  exact Decomposition.jacobianColumn_map h d (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2

theorem selectedMinor_det_map {n : Nat} (h : R →+* S)
    (d : Decomposition R Vertex Term47) (eqn : Fin n → Eq47)
    (col : Fin n → Variable Vertex Term47) :
    (selectedMinor (d.map h) eqn col).det = h (selectedMinor d eqn col).det := by
  rw [selectedMinor_map,← h.map_det]

theorem genericResidual {n : Nat} (eqn : Fin n → Eq47) (i : Fin n) :
    selectedResidual (genericFactors R) eqn i =
      equation R Vertex Term47 (eqn i).1 (eqn i).2.1 (eqn i).2.2 := by
  simp [genericFactors,correctionOf,selectedResidual,Decomposition.entry,equation,
    matrixMultiplicationEntry,apply_ite (C : R →+* MvPolynomial _ R)]

end Evaluation

section LocalLifting
variable {K : Type} [Field K]
variable (q : Decomposition K Vertex Term47) (hq : q.Solves)
variable {n : Nat} (eqn : Fin n → Eq47)
variable (col : Fin n → Variable Vertex Term47)

private def selectedDetPolynomial : Poly47 (K:=K) :=
  (selectedMinor (genericFactors K) eqn col).det

private theorem eval_selectedDet :
    eval q.coordinates (selectedDetPolynomial eqn col) = (selectedMinor q eqn col).det := by
  have h : (genericFactors K).map (eval q.coordinates) = q := by
    rw [genericFactors,map_correctionOf]
    simp only [eval_X]
    exact correctionOf_self q
  rw [selectedDetPolynomial,← selectedMinor_det_map,h]

private theorem selectedDet_unit (hdet : (selectedMinor q eqn col).det ≠ 0) :
    IsUnit (toSelected q hq eqn (selectedDetPolynomial eqn col)) := by
  have hs : selectedDetPolynomial eqn col ∈ (ambientMark q).primeCompl := by
    intro hm
    change eval q.coordinates (selectedDetPolynomial eqn col) = 0 at hm
    rw [eval_selectedDet] at hm
    exact hdet hm
  exact (IsLocalization.map_units (AmbientLocal q)
    (⟨selectedDetPolynomial eqn col,hs⟩ : (ambientMark q).primeCompl)).map
      (Ideal.Quotient.mk (selectedIdeal q hq eqn))

private theorem selected_denominator_unit (s : (ambientMark q).primeCompl) :
    IsUnit (toSelected q hq eqn (s : Poly47 (K:=K))) :=
  (IsLocalization.map_units (AmbientLocal q) s).map
    (Ideal.Quotient.mk (selectedIdeal q hq eqn))

/-- The full infinitesimal lifting property of the selected local quotient.
A lift of the polynomial coordinates is corrected in the square-zero ideal;
the corrected values preserve every denominator inverted at the mark. -/
theorem selected_formallySmooth
    (hdet : (selectedMinor q eqn col).det ≠ 0) :
    Algebra.FormallySmooth K (SelectedLocal q hq eqn) := by
  classical
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI F
  let Q := Ideal.Quotient.mkₐ K I
  let Fpoly := F.comp (toSelected q hq eqn)
  obtain ⟨G,hG⟩ := Algebra.FormallySmooth.comp_surjective K
    (Poly47 (K:=K)) I hI Fpoly
  have hG' (a : Poly47 (K:=K)) : Q (G a) = Fpoly a :=
    AlgHom.congr_fun hG a
  let d := (genericFactors K).map G.toRingHom
  have hnil : IsNilpotent I := ⟨2,by simpa using hI⟩
  have hres (i : Fin n) : selectedResidual d eqn i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q (selectedResidual d eqn i) = 0
    rw [show selectedResidual d eqn i = G (selectedResidual (genericFactors K) eqn i)
      from selectedResidual_map G.toRingHom _ _ _,
      hG',genericResidual]
    change F (toSelected q hq eqn (selectedEquation (K:=K) (eqn i))) = 0
    rw [toSelected_equation_zero,map_zero]
  have hdetG : IsUnit (selectedMinor d eqn col).det := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Q (selectedMinor d eqn col).det)
    rw [show (selectedMinor d eqn col).det = G (selectedDetPolynomial eqn col)
      from selectedMinor_det_map G.toRingHom _ _ _,hG']
    exact (selectedDet_unit q hq eqn col hdet).map F
  obtain ⟨e,he,hsol⟩ := square_zero_correct_selected d eqn col I hI hres hdetG
  let E : Poly47 (K:=K) →ₐ[K] B := aeval e.coordinates
  have hE : Q.comp E = Fpoly := by
    apply MvPolynomial.algHom_ext
    intro x
    change Q (E (X x)) = Fpoly (X x)
    rw [show E (X x) = e.coordinates x from aeval_X _ _,← hG']
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hd : d.coordinates x = G (X x) := by
      rcases x with ⟨s,m,a⟩
      cases m <;> rfl
    rw [← hd]
    exact he x
  have hE' (a : Poly47 (K:=K)) : Q (E a) = Fpoly a :=
    AlgHom.congr_fun hE a
  have hEs (s : (ambientMark q).primeCompl) : IsUnit (E s) := by
    apply hnil.isUnit_quotient_mk_iff.mp
    change IsUnit (Q (E s))
    rw [hE']
    exact (selected_denominator_unit q hq eqn s).map F
  let Eloc : AmbientLocal q →+* B :=
    IsLocalization.lift (M := (ambientMark q).primeCompl)
      (g := E.toRingHom) hEs
  have hEloc (a : Poly47 (K:=K)) :
      Eloc (algebraMap _ (AmbientLocal q) a) = E a :=
    IsLocalization.lift_eq hEs a
  let ElocA : AmbientLocal q →ₐ[K] B :=
    { Eloc with commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply K (Poly47 (K:=K)) (AmbientLocal q),
          hEloc, E.commutes] }
  have hker : selectedIdeal q hq eqn ≤ RingHom.ker Eloc := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Eloc (algebraMap _ (AmbientLocal q) (selectedEquation (K:=K) (eqn i))) = 0
    rw [hEloc]
    have htable : (genericFactors K).map E.toRingHom = e := by
      rw [genericFactors,map_correctionOf]
      change correctionOf (fun x => E (X x)) = e
      simp only [show ∀ x, E (X x) = e.coordinates x from fun x => aeval_X _ _]
      exact correctionOf_self e
    have hh := selectedResidual_map E.toRingHom (genericFactors K) eqn i
    rw [htable,genericResidual,hsol i] at hh
    exact hh.symm
  let L : SelectedLocal q hq eqn →ₐ[K] B :=
    Ideal.Quotient.liftₐ _ ElocA (fun a ha => hker ha)
  refine ⟨L,?_⟩
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Q (Eloc a) = F (Ideal.Quotient.mk _ a)
  have hloc : Q.toRingHom.comp Eloc =
      F.toRingHom.comp (Ideal.Quotient.mk (selectedIdeal q hq eqn)) := by
    apply IsLocalization.ringHom_ext (ambientMark q).primeCompl
    apply RingHom.ext
    intro b
    change Q (Eloc (algebraMap _ (AmbientLocal q) b)) =
      F (Ideal.Quotient.mk _ (algebraMap _ (AmbientLocal q) b))
    rw [hEloc,hE']
    rfl
  exact RingHom.congr_fun hloc a

/-- The canonical quotient comparison is an algebra map, not just an
abstract ring isomorphism. -/
def selectedToPointAlg : SelectedLocal q hq eqn →ₐ[K] PointLocalRing q hq :=
  { selectedToPoint q hq eqn with
    commutes' := fun c => by
      change ambientToPoint q hq (algebraMap K (AmbientLocal q) c) =
        algebraMap K (PointLocalRing q hq) c
      rw [IsScalarTower.algebraMap_apply K (Poly47 (K:=K)) (AmbientLocal q),
        ambientToPoint_algebraMap,(toPointLocalRing q hq).commutes] }

theorem selectedToPointAlg_apply (a : SelectedLocal q hq eqn) :
    selectedToPointAlg q hq eqn a = selectedToPoint q hq eqn a := rfl

end LocalLifting

/-- Smoothness at the actual marked prime in every characteristic-two
extension. Includes the algebraic closure without any extra rank replay. -/
theorem binaryOver_formallySmooth {K : Type} [Field K]
    (f : ZMod 2 →+* K) (p : BinaryPoint) :
    Algebra.FormallySmooth K (PointLocalRing (binaryOver f p) (binaryOver_solves f p)) := by
  obtain ⟨eqn,col,hdet,hbij⟩ := binary_selected_local_equations f p
  letI := selected_formallySmooth (binaryOver f p) (binaryOver_solves f p) eqn col hdet
  exact Algebra.FormallySmooth.of_equiv
    (AlgEquiv.ofBijective
      (selectedToPointAlg (binaryOver f p) (binaryOver_solves f p) eqn) hbij)

theorem binaryOver_smoothAt {K : Type} [Field K]
    (f : ZMod 2 →+* K) (p : BinaryPoint) :
    Algebra.IsSmoothAt K (pointIdeal (binaryOver f p) (binaryOver_solves f p)) :=
  binaryOver_formallySmooth f p

theorem binaryOver_regular_smooth_dimension {K : Type} [Field K]
    (f : ZMod 2 →+* K) (p : BinaryPoint) :
    IsRegularLocalRing (BinaryLocalOver f p) ∧
    Algebra.IsSmoothAt K (pointIdeal (binaryOver f p) (binaryOver_solves f p)) ∧
    ringKrullDim (BinaryLocalOver f p) = 139 :=
  ⟨binaryOver_regular f p,binaryOver_smoothAt f p,binaryOver_dimension f p⟩

end
end Brent.Paper2.BinaryOrbit
