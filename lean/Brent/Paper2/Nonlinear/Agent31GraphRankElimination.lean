import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical
import Brent.Paper2.Nonlinear.Agent30OddRankBoundary

/-! Exact graph derivative elimination, with the finite boundary
handled in its quadratic algebra. The constant rows here include
the graph diagonal, not the generic second ruling constraint.
The unknowns are the actual jets constructed by Agents 26 and 28. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankElimination
open scoped BigOperators
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankBoundary (bs bt d0 d1)
open Agent31GraphRankOdd
open Agent31GraphRankOddOperator (Data polyRow polyEquation row equation)
open Agent31GraphRankPhysical
open MvPolynomial
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def boundaryQuadratic : Polynomial (L o) :=
  Polynomial.X^2+Polynomial.C (bs o)*Polynomial.X+Polynomial.C (bt o)

abbrev BoundaryAlgebra := AdjoinRoot (boundaryQuadratic o)
abbrev Bivariate := MvPolynomial (Fin 2) (L o)

theorem boundary_monic : (boundaryQuadratic o).Monic :=
  Agent30OddRankBoundary.quad_monic (bs o) (bt o)

theorem boundary_degree : (boundaryQuadratic o).natDegree=2 :=
  Agent30OddRankBoundary.quad_degree (bs o) (bt o)

def boundaryRow (i : Fin 64) (j : Fin 448) : Polynomial (L o) :=
  OddJetCoefficient.evalRow Polynomial.X
    (Polynomial.C (d0 o)+Polynomial.C (d1 o)*Polynomial.X) i j false

def boundaryNumerator (v : Fin 448 → L o) (i : Fin 64) : Polynomial (L o) :=
  ∑ j : Fin 448,Polynomial.C (v j)*boundaryRow o i j

def toBivariate : Polynomial (L o) →+* Bivariate o :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

theorem toBivariate_quad :
    toBivariate o (boundaryQuadratic o)=(MvPolynomial.X 0)^2+
      MvPolynomial.C (bs o)*MvPolynomial.X 0+MvPolynomial.C (bt o) := by
  simp [toBivariate,boundaryQuadratic]

theorem toBivariate_row (i : Fin 64) (j : Fin 448) :
    toBivariate o (boundaryRow o i j)=
      OddJetCoefficient.evalRow (MvPolynomial.X 0)
        (MvPolynomial.C (d0 o)+MvPolynomial.C (d1 o)*MvPolynomial.X 0)
        i j false := by
  rw [boundaryRow,OddJetCoefficient.map_evalRow]
  simp [toBivariate]

theorem boundary_row_binding (i : Fin 328) (j : Fin 448)
    (h0 : 104≤i.val) (h1 : i.val<168) :
    polyRow (graphOddData o) i j=
      toBivariate o (boundaryRow o (Fin.ofNat 64 (i.val-104)) j) := by
  rw [toBivariate_row]
  have hn : ¬i.val<104 := by omega
  simp [polyRow,row,hn,h1,Data.map,graphOddData,Agent30OddRankPolynomial.Data.map]

theorem boundary_equation_binding (i : Fin 328)
    (h0 : 104≤i.val) (h1 : i.val<168) :
    polyEquation (graphOddData o) i=toBivariate o (boundaryQuadratic o) := by
  rw [toBivariate_quad]
  have hn : ¬i.val<104 := by omega
  simp [polyEquation,equation,hn,h1,Data.map,graphOddData,Agent30OddRankPolynomial.Data.map]

theorem boundary_numerator_binding (v : Fin 448 → L o) (i : Fin 328)
    (h0 : 104≤i.val) (h1 : i.val<168) :
    toBivariate o (boundaryNumerator o v (Fin.ofNat 64 (i.val-104)))=
      ∑ j : Fin 448,v j • polyRow (graphOddData o) i j := by
  rw [boundaryNumerator,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,← boundary_row_binding o i j h0 h1,MvPolynomial.smul_eq_C_mul]
  congr 1
  simp [toBivariate]

theorem boundary_divisibility (v : Fin 448 → L o) (i : Fin 328)
    (h0 : 104≤i.val) (h1 : i.val<168)
    (h : AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o v (Fin.ofNat 64 (i.val-104)))=0) :
    polyEquation (graphOddData o) i∣
      ∑ j : Fin 448,v j • polyRow (graphOddData o) i j := by
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_eq_zero.mp h
  rw [boundary_equation_binding o i h0 h1,
    ← boundary_numerator_binding o v i h0 h1,hp,map_mul]
  exact dvd_mul_right _ _

theorem row_constant {R : Type*} [CommRing R] (a : Data R)
    (c d x y : R) (i : Fin 328) (j : Fin 448) (hi : 168≤i.val) :
    row a c d i j=row a x y i j := by
  have h0 : ¬i.val<104 := by omega
  have h1 : ¬i.val<168 := by omega
  simp [row,h0,h1]

theorem constant_row_binding (i : Fin 328) (j : Fin 448) (hi : 168≤i.val) :
    polyRow (graphOddData o) i j=
      MvPolynomial.C (row (graphOddData o) 0 0 i j) := by
  rw [polyRow,Agent31GraphRankOddOperator.row_map]
  exact row_constant _ _ _ _ _ i j hi

theorem constant_divisibility (v : Fin 448 → L o) (i : Fin 328)
    (hi : 168≤i.val) (h : ∑ j : Fin 448,v j*row (graphOddData o) 0 0 i j=0) :
    polyEquation (graphOddData o) i∣
      ∑ j : Fin 448,v j • polyRow (graphOddData o) i j := by
  have hz : (∑ j : Fin 448,v j • polyRow (graphOddData o) i j)=0 := by
    simp only [constant_row_binding o _ _ hi,MvPolynomial.smul_eq_C_mul,
      ← map_mul,← map_sum,h,map_zero]
  rw [hz]
  exact dvd_zero _

theorem odd_kernel_of_rows (v : Fin 448 → L o)
    (interior : ∀ i : Fin 328, i.val<104 →
      polyEquation (graphOddData o) i∣
        ∑ j : Fin 448,v j • polyRow (graphOddData o) i j)
    (finiteBoundary : ∀ i : Fin 64,
      AdjoinRoot.mk (boundaryQuadratic o) (boundaryNumerator o v i)=0)
    (constantRows : ∀ i : Fin 328,168≤i.val →
      ∑ j : Fin 448,v j*row (graphOddData o) 0 0 i j=0) : v=0 := by
  apply graph_odd_derivative_kernel o v
  intro i
  by_cases hi : i.val<104
  · exact interior i hi
  · by_cases hb : i.val<168
    · exact boundary_divisibility o v i (by omega) hb (finiteBoundary _)
    · exact constant_divisibility o v i (by omega) (constantRows i (by omega))

-- These are the original coefficient vectors, not independent symbols.
def crossDerivative (h g : Fin 2) : Fin 160 → L o :=
  Receiving.Agent26CrossBoundary.actualDerivativeVector
    (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) h g

def oddDerivative : Fin 448 → L o :=
  Receiving.Agent28OddJetCoefficients.derivativeVector
    (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o)

theorem actual_cross_derivative_zero (h g : Fin 2)
    (identities : ∀ i, CrossPolynomialOperator.polyCubic
      (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o))∣
      ∑ j : Fin 160,crossDerivative o h g j • CrossPolynomialOperator.polyRow
        (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o)) g i j) :
    crossDerivative o h g=0 := by
  apply Agent31GraphRankCross.graph_cross_kernel o g
  rw [Agent31GraphRankPhysical.actual_cross_data]
  exact identities

theorem actual_odd_derivative_zero
    (interior : ∀ i : Fin 328, i.val<104 →
      polyEquation (graphOddData o) i∣
        ∑ j : Fin 448,oddDerivative o j • polyRow (graphOddData o) i j)
    (finiteBoundary : ∀ i : Fin 64,
      AdjoinRoot.mk (boundaryQuadratic o) (boundaryNumerator o (oddDerivative o) i)=0)
    (constantRows : ∀ i : Fin 328,168≤i.val →
      ∑ j : Fin 448,oddDerivative o j*row (graphOddData o) 0 0 i j=0) :
    ∀ g ch k i j, (Receiving.Agent28OddJetCoefficients.coefficientEntry
      (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o)
      g ch k i j).snd=0 := by
  have hz := odd_kernel_of_rows o (oddDerivative o) interior finiteBoundary constantRows
  exact Receiving.Agent28OddJetCoefficients.derivative_entries_zero _ _ _ _ hz

end
end Brent.Paper2.Nonlinear.Agent31GraphRankElimination
