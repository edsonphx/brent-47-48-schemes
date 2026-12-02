import Brent.Paper2.Nonlinear.Agent30OddRankBoundary

/-! The final coefficient theorem expressed in the three natural
physical equation classes. The finite-boundary hypothesis is an
identity in the genuine quadratic algebra, not at chosen roots.
Constant infinity and ruling rows are ordinary coefficient equations. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankElimination
open scoped BigOperators
open Agent30OddRankSource Agent30OddRankPolynomial
open Agent30OddRankActual Agent30OddRankBoundary
open Receiving
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev Bivariate := MvPolynomial (Fin 2) K

def boundaryRow (i : Fin 64) (j : Fin 448) : Polynomial K :=
  OddJetCoefficient.evalRow Polynomial.X
    (Polynomial.C physical.d0+Polynomial.C physical.d1*Polynomial.X) i j false

def boundaryNumerator (v : Fin 448 → K) (i : Fin 64) : Polynomial K :=
  ∑ j : Fin 448,Polynomial.C (v j)*boundaryRow i j

def toBivariate : Polynomial K →+* Bivariate :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

theorem toBivariate_quad :
    toBivariate genericQuadratic=(MvPolynomial.X 0)^2+
      MvPolynomial.C physical.bs*MvPolynomial.X 0+MvPolynomial.C physical.bt := by
  simp [toBivariate,genericQuadratic,BoundaryQuadraticRankTransfer.quad,physical]

theorem toBivariate_row (i : Fin 64) (j : Fin 448) :
    toBivariate (boundaryRow i j)=
      OddJetCoefficient.evalRow (MvPolynomial.X 0)
        (MvPolynomial.C physical.d0+MvPolynomial.C physical.d1*MvPolynomial.X 0) i j false := by
  rw [boundaryRow,OddJetCoefficient.map_evalRow]
  simp [toBivariate]

theorem boundary_row_binding (i : Fin 296) (j : Fin 448)
    (h₀ : 104≤i.val) (h₁ : i.val<168) :
    polyRow physical i j=toBivariate (boundaryRow (Fin.ofNat 64 (i.val-104)) j) := by
  rw [toBivariate_row]
  have hn : ¬i.val<104 := by omega
  simp [polyRow,row,hn,h₁,Data.map]

theorem boundary_equation_binding (i : Fin 296)
    (h₀ : 104≤i.val) (h₁ : i.val<168) :
    polyEquation physical i=toBivariate genericQuadratic := by
  rw [toBivariate_quad]
  have hn : ¬i.val<104 := by omega
  simp [polyEquation,equation,hn,h₁,Data.map]

theorem boundary_numerator_binding (v : Fin 448 → K) (i : Fin 296)
    (h₀ : 104≤i.val) (h₁ : i.val<168) :
    toBivariate (boundaryNumerator v (Fin.ofNat 64 (i.val-104)))=
      ∑ j : Fin 448,v j • polyRow physical i j := by
  rw [boundaryNumerator,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,← boundary_row_binding i j h₀ h₁,MvPolynomial.smul_eq_C_mul]
  congr 1
  simp [toBivariate]

theorem boundary_divisibility (v : Fin 448 → K) (i : Fin 296)
    (h₀ : 104≤i.val) (h₁ : i.val<168)
    (h : AdjoinRoot.mk genericQuadratic
      (boundaryNumerator v (Fin.ofNat 64 (i.val-104)))=0) :
    polyEquation physical i∣∑ j : Fin 448,v j • polyRow physical i j := by
  obtain ⟨p,hp⟩ := (generic_zero_iff _).mp h
  rw [boundary_equation_binding i h₀ h₁,← boundary_numerator_binding v i h₀ h₁,hp,map_mul]
  exact dvd_mul_right _ _

theorem row_constant {R : Type*} [CommRing R] (a : Data R)
    (c d x y : R) (i : Fin 296) (j : Fin 448) (hi : 168≤i.val) :
    row a c d i j=row a x y i j := by
  have h₀ : ¬i.val<104 := by omega
  have h₁ : ¬i.val<168 := by omega
  simp [row,h₀,h₁]

theorem constant_row_binding (i : Fin 296) (j : Fin 448) (hi : 168≤i.val) :
    polyRow physical i j=MvPolynomial.C (row physical 0 0 i j) := by
  rw [polyRow,row_map]
  exact row_constant _ _ _ _ _ i j hi

theorem constant_divisibility (v : Fin 448 → K) (i : Fin 296)
    (hi : 168≤i.val) (h : ∑ j : Fin 448,v j*row physical 0 0 i j=0) :
    polyEquation physical i∣∑ j : Fin 448,v j • polyRow physical i j := by
  have hz : (∑ j : Fin 448,v j • polyRow physical i j)=0 := by
    simp only [constant_row_binding _ _ hi,MvPolynomial.smul_eq_C_mul,← map_mul,← map_sum,h,map_zero]
  rw [hz]
  exact dvd_zero _

/-- The final 448-column coefficient kernel, with no residue-map,
reference-specialization or extension-ring premise. All three
remaining hypotheses are physical row identities. -/
theorem physical_kernel_of_rows (v : Fin 448 → K)
    (interior : ∀ i : Fin 296, i.val<104 →
      polyEquation physical i∣∑ j : Fin 448,v j • polyRow physical i j)
    (finiteBoundary : ∀ i : Fin 64,
      AdjoinRoot.mk genericQuadratic (boundaryNumerator v i)=0)
    (constantRows : ∀ i : Fin 296, 168≤i.val →
      ∑ j : Fin 448,v j*row physical 0 0 i j=0) : v=0 := by
  apply physical_kernel v
  intro i
  by_cases hi : i.val<104
  · exact interior i hi
  · by_cases hb : i.val<168
    · exact boundary_divisibility v i (by omega) hb (finiteBoundary _)
    · exact constant_divisibility v i (by omega) (constantRows i (by omega))

end
end Brent.Paper2.Nonlinear.Agent30OddRankElimination
