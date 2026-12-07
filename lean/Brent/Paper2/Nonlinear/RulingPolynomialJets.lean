import Brent.Paper2.Nonlinear.ActualOddJetTransport

/-! Multiplicative root-coordinate jet evaluation and its application to
the actual pole-cleared quadratic numerator. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingPolynomialJets
open ActualOddJetTransport ActualOddRulingDegree PhysicalSource
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def jetHom (x v : K) : Polynomial K →+* DualNumber K where
  toFun P := polyJet P x v
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [polyJet]
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [polyJet]
  map_add' P Q := polyJet_add P Q x v
  map_mul' P Q := polyJet_mul P Q x v

theorem matrixJet_map (P : PM (K:=K)) (x v : K) :
    matrixJet P x v = P.map (jetHom x v) := by
  ext i j
  exact matrixJet_entry P x v i j

theorem matrixJet_mul (P Q : PM (K:=K)) (x v : K) :
    matrixJet (P*Q) x v=matrixJet P x v*matrixJet Q x v := by
  simp only [matrixJet_map,Matrix.map_mul]

theorem matrixJet_add (P Q : PM (K:=K)) (x v : K) :
    matrixJet (P+Q) x v=matrixJet P x v+matrixJet Q x v := by
  simp only [matrixJet_map,Matrix.map_add]

theorem matrixJet_sub (P Q : PM (K:=K)) (x v : K) :
    matrixJet (P-Q) x v=matrixJet P x v-matrixJet Q x v := by
  simp only [matrixJet_map,Matrix.map_sub]

theorem matrixJet_smul (a : Polynomial K) (P : PM (K:=K)) (x v : K) :
    matrixJet (a • P) x v=polyJet a x v • matrixJet P x v := by
  ext i j
  simp only [matrixJet_entry,Matrix.smul_apply,smul_eq_mul,polyJet_mul]

theorem jetHom_C (a x v : K) :
    jetHom x v (Polynomial.C a) = (⟨a,0⟩ : DualNumber K) := by
  change polyJet (Polynomial.C a) x v = _
  apply TrivSqZeroExt.ext <;> simp [polyJet]

theorem jetHom_X (x v : K) :
    jetHom x v Polynomial.X = (⟨x,v⟩ : DualNumber K) := by
  change polyJet Polynomial.X x v = _
  apply TrivSqZeroExt.ext <;> simp [polyJet]

/-- The constant coefficient embedding into dual numbers, obtained
by restricting the jet homomorphism to constant polynomials. -/
def constHom : K →+* DualNumber K :=
  (jetHom (0 : K) 0).comp Polynomial.C

theorem jetHom_eval₂ (P : Polynomial K) (x v : K) :
    jetHom x v P = P.eval₂ constHom (⟨x,v⟩ : DualNumber K) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Polynomial.eval₂_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
      jetHom_C,jetHom_X,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_pow,Polynomial.eval₂_X]
    change _ = jetHom (0 : K) 0 (Polynomial.C a) * _
    rw [jetHom_C]

theorem matrixJet_const (A : M8 (K:=K)) (x v : K) :
    matrixJet (A.map Polynomial.C) x v =
      FirstJetPath.dj A 0 := by
  ext i j
  rw [matrixJet_entry]
  change polyJet (Polynomial.C (A i j)) x v = _
  apply TrivSqZeroExt.ext <;> simp [polyJet,FirstJetPath.dj]

/-- Exact expansion of the actual quadratic numerator in dual
numbers. No boundary vanishing or physical jet premise is used. -/
theorem k2_jet_expansion (b : GraphBase K) (p x v : K) :
    let F := fun h : Fin 2 => matrixJet (fPoly b p h) x v
    let Z := FirstJetPath.dj (padj (PhysicalReference.weightedZ b)) 0
    let G := matrixJet (padjPoly (lPoly b*rPoly b)) x v
    let H := fun h : Fin 2 => matrixJet (gsPoly b h) x v
    matrixJet (k2Poly b p) x v =
      F 0*G*F 1-F 1*G*F 0+
        polyJet (ePoly b p) x v •
          (F 0*Z*H 1+H 0*Z*F 1-F 1*Z*H 0-H 1*Z*F 0) := by
  simp only [k2Poly,matrixJet_add,matrixJet_sub,matrixJet_mul,
    matrixJet_smul,matrixJet_const]

theorem k2_jet_value (b : GraphBase K) (p x v : K) (i j : Fin 8) :
    (matrixJet (k2Poly b p) x v i j).fst=K2 b p x i j := by
  rw [matrixJet_entry]
  change (k2Poly b p i j).eval x = _
  exact congrFun (congrFun (eval_k2Poly b p x) i) j

end
end Brent.Paper2.Nonlinear.Receiving.RulingPolynomialJets
