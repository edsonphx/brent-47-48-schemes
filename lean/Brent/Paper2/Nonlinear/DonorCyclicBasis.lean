import Brent.Paper2.Nonlinear.CyclicBasisTransport
import Brent.Paper2.Nonlinear.DonorWordSpan
import Brent.Paper2.Nonlinear.EvenBlockAlgebra

/-! The existing donor four-column matrix is the cyclic basis of the
original normalized physical donor, up to explicit nonzero scalings
and the original diagonal left gauge. No new anchor is introduced. -/
namespace Brent.Paper2.Nonlinear.DonorCyclicBasis

open PhysicalSource Receiving
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem lift4_top (v : Fin 4 → K) (i : Fin 4) :
    DonorWordSpan.lift4 v (Fin.castLE (by decide : 4≤8) i)=v i := by
  fin_cases i <;> rfl

theorem block_mulVec_lift4 (M : M8 (K:=K)) (v : Fin 4 → K) :
    (block M 0).mulVec v=
      fun i => (M.mulVec (DonorWordSpan.lift4 v))
        (Fin.castLE (by decide : 4≤8) i) := by
  funext i
  fin_cases i <;>
    simp [block,DonorWordSpan.lift4,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ,Fin.ofNat]

theorem reduced_cyclic_unit (b : Base K)
    (hC : IsUnit (DonorWordSpan.cyclic4 b)) (hd : DonorAlgebra.delta b≠0) :
    IsUnit (CyclicAlternatingForms.cyclic (block (DonorWordSpan.N b 0) 0)
      (DonorWordSpan.p b)) := by
  let Z := block (DonorWordSpan.N b 0) 0
  let C := DonorWordSpan.cyclic4 b
  have h0 : Z.mulVec (fun i => C i 0)=
      DonorAlgebra.delta b • (fun i => C i 1) := by
    change Z.mulVec (DonorWordSpan.p b)=DonorAlgebra.delta b • DonorWordSpan.q b
    dsimp only [Z]
    rw [block_mulVec_lift4]
    funext i
    have hi := congrFun (DonorWordSpan.N_v b)
      (Fin.castLE (by decide : 4≤8) i)
    simpa only [DonorWordSpan.v,DonorWordSpan.vq,Pi.smul_apply,lift4_top] using hi
  have h1 : Z.mulVec (fun i => C i 1)=(fun i => C i 2) := by
    change Z.mulVec (DonorWordSpan.q b)=DonorWordSpan.x b
    dsimp only [Z]
    rw [block_mulVec_lift4]
    funext i
    have hi := congrFun (DonorWordSpan.N_vq b)
      (Fin.castLE (by decide : 4≤8) i)
    simpa only [DonorWordSpan.vq,DonorWordSpan.vx,lift4_top] using hi
  have h2 : Z.mulVec (fun i => C i 2)=(fun i => C i 3) := by
    change Z.mulVec (DonorWordSpan.x b)=
      fun i => DonorWordSpan.vz b (Fin.castLE (by decide : 4≤8) i)
    dsimp only [Z]
    rw [block_mulVec_lift4]
    rfl
  exact CyclicAlternatingForms.cyclic_unit_chain Z C (DonorAlgebra.delta b)
    hC hd h0 h1 h2

def leftGauge4 (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (fun i => DonorAlgebra.leftWeight b
    (Fin.castLE (by decide : 4≤8) i))

theorem leftGauge4_unit (b : Base K) (u : UnitOpen b) : IsUnit (leftGauge4 b) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [leftGauge4,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr
    (fun i _ => DonorAlgebra.leftWeight_ne b u _)

theorem physical_left_action (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0) :
    block (X b) 0*leftGauge4 b.physical=
      leftGauge4 b.physical*
        ((DonorAlgebra.delta b.physical)⁻¹ • block (DonorWordSpan.N b.physical 0) 0) := by
  let p := b.physical
  have hfull : X b*DonorAlgebra.leftGauge p=
      DonorAlgebra.leftGauge p*
        ((DonorAlgebra.delta p)⁻¹ • DonorWordSpan.N p 0) := by
    rw [X,cache_eq,DonorAlgebra.physical_factor p u 0,
      DonorAlgebra.inverse_factor p u hd]
    unfold DonorAlgebra.invP DonorWordSpan.N
    calc
      _ = (DonorAlgebra.delta p)⁻¹ •
          (DonorAlgebra.leftGauge p*DonorAlgebra.P8 p 0*
            (DonorAlgebra.rightGauge p*DonorAlgebra.rightInverse p)*
            DonorAlgebra.J8 p*(DonorAlgebra.leftInverse p*DonorAlgebra.leftGauge p)) := by
        simp only [Matrix.mul_smul,Matrix.smul_mul]
        congr 1
        noncomm_ring
      _ = _ := by
        rw [DonorAlgebra.right_right p u,DonorAlgebra.left_left p u]
        simp only [mul_one,Matrix.mul_smul,mul_assoc]
  ext i j
  have hi := congrArg (fun M : M8 (K:=K) =>
    M (Fin.castLE (by decide : 4≤8) i) (Fin.castLE (by decide : 4≤8) j)) hfull
  fin_cases i <;> fin_cases j <;>
    simpa [block,leftGauge4,DonorAlgebra.leftGauge,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Fin.ofNat,p] using hi

def physicalSeed (b : Base K) : Fin 4 → K :=
  (leftGauge4 b).mulVec (DonorWordSpan.p b)

theorem physical_cyclic_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hC : IsUnit (DonorWordSpan.cyclic4 b.physical)) :
    IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) (physicalSeed b.physical)) := by
  exact CyclicAlternatingForms.cyclic_unit_transport (block (X b) 0)
    (leftGauge4 b.physical)
    ((DonorAlgebra.delta b.physical)⁻¹ • block (DonorWordSpan.N b.physical 0) 0)
    (DonorWordSpan.p b.physical) (leftGauge4_unit b.physical u)
    (CyclicAlternatingForms.cyclic_unit_smul _ _ _
      (reduced_cyclic_unit b.physical hC hd) (inv_ne_zero hd))
    (physical_left_action b u hd)

theorem physical_right_skew_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hC : IsUnit (DonorWordSpan.cyclic4 b.physical))
    (S : M4 (K:=K)) (hs : S.transpose= -S)
    (h : S*block (X b) 0=(block (X b) 0).transpose*S) : S=0 :=
  CyclicAlternatingForms.right_zero_of_cyclic _ S (physicalSeed b.physical)
    (physical_cyclic_unit b u hd hC) hs h

theorem physical_left_skew_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hC : IsUnit (DonorWordSpan.cyclic4 b.physical))
    (S : M4 (K:=K)) (hs : S.transpose= -S)
    (h : block (X b) 0*S=S*(block (X b) 0).transpose) : S=0 :=
  CyclicAlternatingForms.left_zero_of_cyclic _ S (physicalSeed b.physical)
    (physical_cyclic_unit b u hd hC) hs h


/-- The cyclic seed is an original column of the donor reference.
This form is natural under every field embedding. -/
def referenceSeed (b : Base K) : Fin 4 → K :=
  fun i => D b 1 (Fin.castLE (by decide : 4≤8) i) 2

def referenceCyclic (b : GraphBase K) : M4 (K:=K) :=
  CyclicAlternatingForms.cyclic (block (X b) 0) (referenceSeed b.physical)

theorem referenceSeed_factor (b : Base K) (u : UnitOpen b) :
    referenceSeed b=DonorAlgebra.rightWeight b 2 • physicalSeed b := by
  funext i
  have hi := congrArg (fun M : M8 (K:=K) =>
    M (Fin.castLE (by decide : 4≤8) i) 2) (DonorAlgebra.physical_factor b u 1)
  fin_cases i <;>
    simpa [referenceSeed,physicalSeed,leftGauge4,DonorWordSpan.p,
      DonorWordSpan.col2,DonorAlgebra.leftGauge,DonorAlgebra.rightGauge,
      DonorAlgebra.P8,graded,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Fin.ofNat,
      mul_assoc,mul_comm,mul_left_comm] using hi

theorem reference_cyclic_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hC : IsUnit (DonorWordSpan.cyclic4 b.physical)) :
    IsUnit (referenceCyclic b) := by
  rw [referenceCyclic,referenceSeed_factor b.physical u]
  exact CyclicAlternatingForms.cyclic_unit_seed_smul _ _ _
    (physical_cyclic_unit b u hd hC) (DonorAlgebra.rightWeight_ne b.physical u 2)

end Brent.Paper2.Nonlinear.DonorCyclicBasis
