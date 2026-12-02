import Brent.Paper2.Nonlinear.Agent81DiagonalClosureEven
import Brent.Paper2.Residual.ActualFirstJet

/-! Fixed vertex-frame transport of the actual graph diagonal path.
Only the receiving matrices move; the vertex gauge is frozen with
the six source coordinates. The archive scale multiplies the
derivative, not the constant slice. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent81DiagonalClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary Agent36GraphClosure
open PhysicalReference (rulingRatio)
open FirstJetTrace (evenIndex evenReceivingDot evenTransformedDot scaledEvenDot)
open ActualNumerators (oddIndex)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def vertexEven (b : GraphBase K) (h : Fin 2) : Jet8 K :=
  let V := (gauge b).V*(gauge b).J
  constantJet (V h 0) • evenZero b+constantJet (V h 1) • evenOne b

def vertexOdd (b : GraphBase K) (h : Fin 2) : Jet8 K :=
  let V := (gauge b).Vo*(gauge b).J
  constantJet (V h 0) • physicalOddReceivingJet b 0+
    constantJet (V h 1) • physicalOddReceivingJet b 1

/-- The even pair is transported by the same fixed vertex matrix
as in the original physical graph shift. -/
theorem vertexEven_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h0 : p0 b≠0) (h : Fin 2) :
    vertexEven b h=
      dj (OriginalTotal.shiftFromPhysical b.physical (evenIndex h))
        (evenTransformedDot b (rulingRatio b) h) := by
  unfold vertexEven
  rw [evenZero_binding b u.physical.A h0,evenOne_binding]
  simp only [constantJet,dj_smul,dj_add,zero_smul,add_zero]
  have hb := ActualDonorCompatibility.vertex_binding b u (evenIndex h)
  fin_cases h <;>
    simp [evenIndex,ActualDonorCompatibility.Vpair,mix2,Fin.sum_univ_two,
      Fin.ofNat] at hb
  all_goals
    congr 1
    · exact hb
    · simp [evenTransformedDot,mix2,evenIndex,Fin.sum_univ_two,Fin.ofNat]

/-- The odd pair uses the odd vertex gauge, not the even gauge.
The factor q_o of the actual numerator has already been separated
in diagonal_odd_numerator_physical. -/
theorem vertexOdd_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h : Fin 2) :
    vertexOdd b h=
      dj (OriginalTotal.shiftFromPhysical b.physical (oddIndex h))
        (transformedDot b (rulingRatio b) h) := by
  unfold vertexOdd physicalOddReceivingJet
  simp only [constantJet,dj_smul,dj_add,zero_smul,add_zero]
  have hb := ActualDonorCompatibility.vertex_binding b u (oddIndex h)
  fin_cases h <;>
    simp [oddIndex,ActualDonorCompatibility.Vpair,mix2,Fin.sum_univ_two,
      Fin.ofNat] at hb
  all_goals
    congr 1
    · exact hb
    · simp [transformedDot,mix2,oddIndex,Fin.sum_univ_two,Fin.ofNat]

theorem vertexEven_archive (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h0 : p0 b≠0) (h : Fin 2) :
    vertexEven b h=
      dj (OriginalTotal.shiftFromPhysical b.physical (evenIndex h))
        ((EtaDivisionData.etaDen b.physical)⁻¹ •
          scaledEvenDot b (rulingRatio b) h) := by
  rw [vertexEven_binding b u h0 h,
    ← FirstJetTrace.even_transformed_binding b u hd hr hl hQ he,
    smul_smul,inv_mul_cancel₀ he,one_smul]

theorem vertexOdd_archive (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h : Fin 2) :
    vertexOdd b h=
      dj (OriginalTotal.shiftFromPhysical b.physical (oddIndex h))
        ((EtaDivisionData.etaDen b.physical)⁻¹ •
          FirstJetNormalizedDiagonal.oddDot b (rulingRatio b) h) := by
  rw [vertexOdd_binding b u h,
    ← transformed_binding b u hd hr hl hQ he,
    smul_smul,inv_mul_cancel₀ he,one_smul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent81DiagonalClosure
