import Brent.Paper2.Nonlinear.FinalBoundaryUnits
import Brent.Paper2.Nonlinear.ActualFiniteBoundaryClosure
import Brent.Paper2.Nonlinear.PhysicalParityTransport
import Brent.Paper2.Nonlinear.ActualOddRulingDegree

namespace Brent.Paper2.Nonlinear.Receiving.FinalOddRows

open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualCrossReduction ActualOddInfinity FiniteOddBoundary ActualFiniteBoundaryClosure
open DonorCompatibility (normD commute_inverse commute_L)
open PhysicalReference (refR refU refJ0 refJ1)
open FinalBoundaryTransfer FinalBoundaryUnits
open ModularRegularAt
open OddRuling (F)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

-- The available physical intertwiner is donor 2. The finite ratio
-- centralizes every donor, so donor 3 is not required here.
theorem finite_boundary_proportional
    (s : Source K) (v : Input K) (u : UnitOpen s.base.physical)
    (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (l m c d : K)
    (hd : (D s.base.physical 1).det≠0)
    (hq : 1+combined s l m c d 0=0)
    (J A : M8 (K:=K))
    (hJ : J.det≠0)
    (hN : (affine (oddAffine s v l m 1) c d).det≠0)
    (hEven : even (affine (oddAffine s v l m 0) c d*
      inv (affine (oddAffine s v l m 1) c d)))
    (hA : even A)
    (hY : (blockAt (normD s 2) 0 1).det≠0)
    (hcross : ∀ h : Fin 2, Commute A (affine (oddAffine s v l m h) c d*J))
    (hminor : ∀ g : Fin 2,
      (BoundaryCentralizerRank.minor (block (X s.base) g) (block A g)).det≠0) :
    ∃ k : K, affine (oddAffine s v l m 0) c d = k • affine (oddAffine s v l m 1) c d := by
  let N := fun h : Fin 2 => affine (oddAffine s v l m h) c d
  let B := N 0*inv (N 1)
  let T := leadingNorm s v l m c d
  have hbind (h : Fin 2) : N h=T h*D s.base.physical 1 :=
    finite_boundary_binding s v l m c d h hd hq
  have hu : (T 1).det≠0 := by
    have hn := hN
    change (N 1).det≠0 at hn
    rw [hbind 1,Matrix.det_mul] at hn
    exact fun hz => hn (by rw [hz,zero_mul])
  have hB : B=T 0*inv (T 1) := by
    unfold B
    rw [hbind 0,hbind 1,ratio_cancel _ _ _ hu hd]
  have hD (i : Fin 4) : Commute (normD s i) B := by
    rw [hB]
    exact (leadingNorm_commutes_donor s v u hδ hS l m c d 0 i).mul_right
      (commute_inverse _ _ hu
        (leadingNorm_commutes_donor s v u hδ hS l m c d 1 i))
  have hX : Commute (X s.base) B := by
    simpa only [normD,X,cache_eq] using hD 0
  have hAB : Commute A B  := ActualFiniteBoundaryClosure.cross_ratio A _ _ J hN hJ (hcross 0) (hcross 1)
  have hblock (g : Fin 2) : block B g=block B g 0 0 • (1 : M4 (K:=K)) := by
    apply BoundaryCentralizerRank.scalar_of_minor _ _ _ (hminor g)
    · show block (X s.base) g*block B g=block B g*block (X s.base) g
      rw [← block_mul _ _ (even_X s.base hd),← block_mul _ _ hEven,hX.eq]
    · show block A g*block B g=block B g*block A g
      rw [← block_mul _ _ hA,← block_mul _ _ hEven,hAB.eq]
  have hs := common_scalar B (normD s 2) hEven hY (hD 2).symm
    _ _ (hblock 0) (hblock 1)
  have hrel : N 0=block B 0 0 0 • N 1 := by
    have h := congrArg (fun M : M8 => M*N 1) hs
    change (N 0*inv (N 1))*N 1=(block B 0 0 0 • (1 : M8))*N 1 at h
    simpa only [mul_assoc,inv_left _ hN,mul_one,Matrix.smul_mul,one_mul] using h
  exact ⟨block B 0 0 0,hrel⟩


theorem actual_boundary_both {R : Type*} [CommRing R]
    (C : Context R K F) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m)
    (hD : DonorAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0)
    (hc : ∀ i : Fin 2, CommutatorIdentities.cross
      (refR b m+d • refU b m) (refJ0 b l+c • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) v l m i) c d)=0)
    (J' : M8 (K:=K)) :
    CommutatorIdentities.odd
      (affine (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
      (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d) J'=0 := by
  let s := EtaArchive.actualSource b
  let H := refR b m+d • refU b m
  let J := refJ0 b l+c • refJ1 b l
  let N := fun i : Fin 2 => affine (oddAffine s v l m i) c d
  have hd := donorRefUnit b o.graph.physical o.donor
  have hS := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  have hJ : J.det≠0 := actual_leftJ_unit C o h c d hl hz
  have hN : (N 1).det≠0 := actual_odd1_unit C o h hD c d hl hz
  have hH : even H := even_add (SourceAffineBinding.reference_even b m)
    (even_smul d (PhysicalParityTransport.refU_even b o.graph.physical m hd o.gramR))
  have hA : even (H*J) := even_mul hH
    (even_add (even_inv (SourceAffineBinding.reference_even b l) o.refL)
      (even_smul c (PhysicalParityTransport.refJ1_even b o.graph.physical l hd o.refL o.gramL)))
  have hcross (i : Fin 2) : Commute (H*J) (N i*J) := by
    change (H*J)*(N i*J)=(N i*J)*(H*J)
    have hi : H*J*N i=N i*J*H := sub_eq_zero.mp (hc i)
    simpa only [mul_assoc] using congrArg (fun A : M8 (K:=K) => A*J) hi
  have hm (g : Fin 2) :
      (BoundaryCentralizerRank.minor (block (X b) g) (block (H*J) g)).det≠0 := by
    rw [block_mul _ _ hH]
    simpa only [H,J,block_add,block_smul] using boundary_minors C o h c d hl hz g
  obtain ⟨k,hk⟩ := finite_boundary_proportional s v o.graph.physical o.donor hS
    l m c d hd hl J (H*J) hJ hN (PhysicalParityTransport.actual_ratio_even s v l m c d hd hS hN)
    hA o.intertwiner hcross hm
  change N 0*J'*N 1-N 1*J'*N 0=0
  rw [show N 0=k • N 1 from hk,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,sub_self]

-- Both homogeneous rows use the actual common donor normalization.
theorem actual_infinity_both {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let q := chartCoeff b l m
    let c := mixRight s l m 0
    let d := -mixLeft s l m 0
    top (CubicReduction.reduce
      (commCoeff (oddAffine s v l m 0) (inverseAffine b l false)
        (oddAffine s v l m 1) i j) q) c d=0 ∧
    top (CubicReduction.reduce
      (commCoeff (oddAffine s v l m 0) (inverseAffine b m true)
        (oddAffine s v l m 1) i j) q) c d=0 := by
  dsimp only
  let s := EtaArchive.actualSource b
  let q := chartCoeff b l m
  let c := mixRight s l m 0
  let d := -mixLeft s l m 0
  have hq := infinity_direction s l m
  obtain ⟨h0,h1,h2⟩ := cubic_coeffs o
  have hC := cubic_infinity_direction q (mixLeft s l m 0) (mixRight s l m 0) h0 h1 h2
  have hd := donorRefUnit b o.graph.physical o.donor
  have hS := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  exact ⟨reduced_infinity s v o.graph.physical o.donor hS l m c d l false
    hd hc o.r o.refL o.gramL o.Qunit o.shiftL hq q hC i j,
    reduced_infinity s v o.graph.physical o.donor hS l m c d m true
    hd hc o.r o.refR o.gramR o.Qunit o.shiftR hq q hC i j⟩

end Brent.Paper2.Nonlinear.Receiving.FinalOddRows
