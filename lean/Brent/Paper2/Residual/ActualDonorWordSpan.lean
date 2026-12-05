import Brent.Paper2.Nonlinear.DonorWordSpan
import Brent.Paper2.Residual.ActualTargetPencils

/-! Lift the donor polynomial cyclic basis and reference determinant
from the rational mark to both actual graph points. All the zero
word determinants come from DonorWordSpan, not from these tests. -/
namespace Brent.Paper2.Residual.ActualDonorWordSpan
open scoped BigOperators
open Nonlinear RegularAt
open PhysicalSource DonorPolynomial DonorWordSpan
open RelativeGraphSource (Marked referenceBase movingBase reference_marked moving_marked
  w_regular G_regular ne_of_regular)
open RelativeSourceSubstitution (K ctx)
open RelativeSpectralCoordinates (det_unit_of_regular)
noncomputable section

theorem unitOpen (b : Receiving.GraphBase K) (h : Marked b) :
    PhysicalSource.UnitOpen b.physical := by
  have hA := h.A
  have hT := h.T
  have hs := h.s
  have hr := h.r
  have hz := h.z
  have hw := w_regular b h
  exact ⟨ne_of_regular hA (by decide),ne_of_regular hT (by decide),
    ne_of_regular (RegularAt.add ctx hA (one ctx)) (by decide),
    ne_of_regular (RegularAt.add ctx hA (RegularAt.pow ctx hT 2)) (by decide),
    ne_of_regular (RegularAt.add ctx hs hr) (by decide),
    ne_of_regular (RegularAt.add ctx (RegularAt.mul ctx hs hr) (one ctx)) (by decide),
    ne_of_regular hz (by decide),
    ne_of_regular (RegularAt.add ctx hz (one ctx)) (by decide),
    ne_of_regular (RegularAt.add ctx hz (nat ctx 2)) (by decide),
    ne_of_regular hw (by decide),
    ne_of_regular (RegularAt.add ctx hw hz) (by decide),
    ne_of_regular (G_regular b h) (by decide)⟩

structure MarkedPhysical (b : Base K) (q : Base Rat) : Prop where
  A : At ctx b.A q.A
  T : At ctx b.T q.T
  s : At ctx b.s q.s
  r : At ctx b.r q.r
  z : At ctx b.z q.z
  w : At ctx b.w q.w

theorem markedPhysical (b : Receiving.GraphBase K) (h : Marked b) :
    MarkedPhysical b.physical Receiving.anchorBase.physical :=
  ⟨h.A,h.T,h.s,h.r,h.z,w_regular b h⟩

theorem flip_marked {b : Base K} {q : Base Rat} (h : MarkedPhysical b q) :
    MarkedPhysical (flip b) (flip q) :=
  ⟨h.A,h.T,RegularAt.neg ctx h.s,RegularAt.neg ctx h.r,h.z,h.w⟩

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.sum
    | decide))

theorem P_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (k : Fin 4) : MatAt ctx (DonorPolynomial.P b k) (DonorPolynomial.P q k) := by
  have hA := h.A
  have hT := h.T
  have hs := h.s
  have hr := h.r
  have hz := h.z
  have hw := h.w
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flipT,G,G0,PhysicalSource.k,f,W,L] <;> reg

theorem adj_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q) :
    MatAt ctx (Spectral.CanonicalTargets.adj4 (DonorPolynomial.P b 1))
      (Spectral.CanonicalTargets.adj4 (DonorPolynomial.P q 1)) := by
  intro i j
  have hp := P_regular h 1
  fin_cases i <;> fin_cases j <;>
    simp [Spectral.CanonicalTargets.adj4,SmallDet.det4,SmallDet.det3,
      Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;>
    repeat' first | apply hp | reg

theorem P8_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (k : Fin 4) : MatAt ctx (DonorAlgebra.P8 b k) (DonorAlgebra.P8 q k) := by
  intro i j
  unfold DonorAlgebra.P8 graded
  split
  · split
    · exact P_regular h k _ _
    · exact P_regular (flip_marked h) k _ _
  · exact RegularAt.zero ctx

theorem J8_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q) :
    MatAt ctx (DonorAlgebra.J8 b) (DonorAlgebra.J8 q) := by
  intro i j
  unfold DonorAlgebra.J8 graded
  split
  · split
    · exact adj_regular h _ _
    · exact adj_regular (flip_marked h) _ _
  · exact RegularAt.zero ctx

theorem N_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (k : Fin 4) : MatAt ctx (N b k) (N q k) :=
  matrix_mul ctx (P8_regular h k) (J8_regular h)

theorem v_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (i : Fin 8) : At ctx (v b i) (v q i) := by
  rw [reference_col,reference_col]
  exact P8_regular h 1 _ _

theorem vq_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (i : Fin 8) : At ctx (vq b i) (vq q i) := by
  rw [first_col,first_col]
  exact P8_regular h 0 _ _

theorem vx_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (i : Fin 8) : At ctx (vx b i) (vx q i) := by
  rw [← N_vq,← N_vq]
  unfold Matrix.mulVec dotProduct
  exact RegularAt.sum ctx _ _ _ (fun j _ =>
    RegularAt.mul ctx (N_regular h 0 i j) (vq_regular h j))

theorem vz_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q)
    (i : Fin 8) : At ctx (vz b i) (vz q i) := by
  unfold vz Matrix.mulVec dotProduct
  exact RegularAt.sum ctx _ _ _ (fun j _ =>
    RegularAt.mul ctx (N_regular h 0 i j) (vx_regular h j))

theorem cyclic4_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q) :
    MatAt ctx (cyclic4 b) (cyclic4 q) := by
  intro i j
  fin_cases j
  · exact v_regular h (Fin.castLE (by decide : 4≤8) i)
  · exact vq_regular h (Fin.castLE (by decide : 4≤8) i)
  · exact vx_regular h (Fin.castLE (by decide : 4≤8) i)
  · exact vz_regular h (Fin.castLE (by decide : 4≤8) i)

theorem cyclic8_regular {b : Base K} {q : Base Rat} (h : MarkedPhysical b q) :
    MatAt ctx (cyclic8 b) (cyclic8 q) := by
  have hv (j : Fin 4) (i : Fin 8) :
      At ctx (![v b,vq b,vx b,vz b] j i) (![v q,vq q,vx q,vz q] j i) := by
    fin_cases j
    · exact v_regular h i
    · exact vq_regular h i
    · exact vx_regular h i
    · exact vz_regular h i
  intro i j
  unfold cyclic8
  split
  · exact hv _ _
  · unfold Matrix.mulVec dotProduct
    exact RegularAt.sum ctx _ _ _ (fun k _ =>
      RegularAt.mul ctx (N_regular h 2 i k) (hv _ k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cyclic4_anchor : (cyclic4 Receiving.anchorBase.physical).det≠0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cyclic8_anchor : (cyclic8 Receiving.anchorBase.physical).det≠0 := by
  decide +kernel

theorem delta_nonzero (b : Receiving.GraphBase K) (h : Marked b) :
    DonorAlgebra.delta b.physical≠0 := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx (P_regular (markedPhysical b h) 1) _)).ne_zero
  decide +kernel

theorem cyclic4_unit (b : Receiving.GraphBase K) (h : Marked b) :
    IsUnit (cyclic4 b.physical) :=
  det_unit_of_regular ctx (cyclic4_regular (markedPhysical b h)) cyclic4_anchor

theorem cyclic8_unit (b : Receiving.GraphBase K) (h : Marked b) :
    IsUnit (cyclic8 b.physical) :=
  det_unit_of_regular ctx (cyclic8_regular (markedPhysical b h)) cyclic8_anchor

def donorNorm (b : Receiving.GraphBase K) (k : Fin 4) : Matrix (Fin 8) (Fin 8) K :=
  D b.physical k*Receiving.inv (D b.physical 1)

theorem donorNorm_commute (b : Receiving.GraphBase K) (h : Marked b) (i j : Fin 4) :
    Commute (donorNorm b i) (donorNorm b j) :=
  DonorAlgebra.physical_commutes b.physical (unitOpen b h) (delta_nonzero b h) i j

theorem donorNorm_one (b : Receiving.GraphBase K) (h : Marked b) :
    donorNorm b 1=1 :=
  DonorAlgebra.reference_right b.physical (unitOpen b h) (delta_nonzero b h)

theorem donorNorm_factor (b : Receiving.GraphBase K) (h : Marked b) (k : Fin 4) :
    donorNorm b k=(DonorAlgebra.delta b.physical)⁻¹ •
      (DonorAlgebra.leftGauge b.physical*N b.physical k*DonorAlgebra.leftInverse b.physical) := by
  let p := b.physical
  let u := unitOpen b h
  unfold donorNorm
  rw [DonorAlgebra.physical_factor p u k,DonorAlgebra.inverse_factor p u (delta_nonzero b h)]
  unfold DonorAlgebra.invP N
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    _ = DonorAlgebra.leftGauge p*(DonorAlgebra.P8 p k*
      (DonorAlgebra.rightGauge p*DonorAlgebra.rightInverse p)*DonorAlgebra.J8 p)*
      DonorAlgebra.leftInverse p := by noncomm_ring
    _ = _ := by rw [DonorAlgebra.right_right p u,mul_one]; noncomm_ring

/-- The exact normalized physical donor word lies in the span
of I,a,a². The proof uses the original common gauges and the
three cleared identities, so the coefficients vary with the
actual graph point. -/
theorem donor_word (b : Receiving.GraphBase K) (h : Marked b)
    (i j : Fin 4) (hi : 2≤i.val) (hj : 2≤j.val) :
    ∃ w : Fin 3 → K, donorNorm b i*donorNorm b j=
      w 0 • (1 : Matrix (Fin 8) (Fin 8) K)+w 1 • donorNorm b 0+
        w 2 • (donorNorm b 0*donorNorm b 0) := by
  let p := b.physical
  let u := unitOpen b h
  let d := DonorAlgebra.delta p
  let L := DonorAlgebra.leftGauge p
  let R := DonorAlgebra.leftInverse p
  have hLR : L*R=1 := DonorAlgebra.left_right p u
  have hRL : R*L=1 := DonorAlgebra.left_left p u
  obtain ⟨w,hw⟩ := odd_word_span p (delta_nonzero b h)
    (cyclic4_unit b h) (cyclic8_unit b h) i j hi hj
  refine ⟨![w 0*d⁻¹*d⁻¹,w 1*d⁻¹,w 2],?_⟩
  simp only [donorNorm_factor b h,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.head_fin_const,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  change d⁻¹*d⁻¹ • ((L*N p i*R)*(L*N p j*R))=_
  have hc (a b : Matrix (Fin 8) (Fin 8) K) :
      (L*a*R)*(L*b*R)=L*(a*b)*R := by
    calc
      _ = L*a*(R*L)*b*R := by noncomm_ring
      _ = _ := by rw [hRL,mul_one]; noncomm_ring
  rw [hc,hw,hc]
  simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,smul_add,hLR,mul_assoc,mul_comm,mul_left_comm]

end
end Brent.Paper2.Residual.ActualDonorWordSpan
