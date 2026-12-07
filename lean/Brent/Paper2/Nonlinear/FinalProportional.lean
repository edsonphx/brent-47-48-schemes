import Brent.Paper2.Nonlinear.FinalBoundary

/-! Finite-boundary proportionality in the physical source. A single
left-reference centralizer calculation supplies odd cancellation in
both root charts, without a second centralizer rank certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving.FinalProportional
open PhysicalSource CubicBalance ActualNumerators ActualOddInfinity
open ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1)
open DonorCompatibility (normD commute_inverse)
open ActualFiniteBoundaryClosure (ratio_cancel common_scalar leadingNorm_commutes_donor)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem proportional {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (c d : K)
    (hq : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hJ : (refJ0 b l+c • refJ1 b l).det≠0)
    (hN : (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d).det≠0)
    (hY : (blockAt (normD (EtaArchive.actualSource b) 3) 0 1).det≠0)
    (hcross : ∀ h : Fin 2, CommutatorIdentities.cross
      (refR b m+d • refU b m) (refJ0 b l+c • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) v l m h) c d)=0)
    (hminor : ∀ g : Fin 2,
      (BoundaryCentralizerRank.minor (block (X b) g)
        (block ((refR b m+d • refU b m)*(refJ0 b l+c • refJ1 b l)) g)).det≠0) :
    ∃ a : K, affine (oddAffine (EtaArchive.actualSource b) v l m 0) c d=
      a • affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d := by
  let s := EtaArchive.actualSource b
  let N := fun h : Fin 2 => affine (oddAffine s v l m h) c d
  let J := refJ0 b l+c • refJ1 b l
  let A := (refR b m+d • refU b m)*J
  let B := N 0*inv (N 1)
  let T := leadingNorm s v l m c d
  have hd := donorRefUnit b o.graph.physical o.donor
  have hS := S_factor s v l m o.sum o.prod
  have hSu := S_unit s v l m hS o.shiftL o.shiftR
  have hbind (h : Fin 2) : N h=T h*D b.physical 1 :=
    FiniteOddBoundary.finite_boundary_binding s v l m c d h hd hq
  have hu : (T 1).det≠0 := by
    have hn : (N 1).det≠0 := hN
    rw [hbind 1,Matrix.det_mul] at hn
    exact fun hz => hn (by rw [hz,zero_mul])
  have hB : B=T 0*inv (T 1) := by
    unfold B
    rw [hbind 0,hbind 1,ratio_cancel _ _ _ hu hd]
  have hD (i : Fin 4) : Commute (normD s i) B := by
    rw [hB]
    exact (leadingNorm_commutes_donor s v o.graph.physical o.donor hSu l m c d 0 i).mul_right
      (commute_inverse _ _ hu
        (leadingNorm_commutes_donor s v o.graph.physical o.donor hSu l m c d 1 i))
  have hX : Commute (X b) B := by
    simpa only [normD,X,cache_eq,s] using hD 0
  have hEven : even B := PhysicalParityTransport.actual_ratio_even s v l m c d hd hSu hN
  have hA : even A := by
    simpa only [A,J,affine_even_right,affine_inv_left] using
      PhysicalParityTransport.actual_reference_even b o.graph.physical l m c d hd o.refL o.gramL o.gramR
  have hcomm (h : Fin 2) : Commute A (N h*J) := by
    have ht := CommutatorIdentities.cross_normalized (refR b m+d • refU b m) J (N h)
    have hz : CommutatorIdentities.cross (refR b m+d • refU b m) J (N h)=0 := hcross h
    rw [hz,zero_mul] at ht
    show A*(N h*J)=(N h*J)*A
    exact sub_eq_zero.mp ht.symm
  have hAB : Commute A B :=
    ActualFiniteBoundaryClosure.cross_ratio A _ _ J hN hJ (hcomm 0) (hcomm 1)
  have hblock (g : Fin 2) : block B g=block B g 0 0 • (1 : M4 (K:=K)) := by
    apply BoundaryCentralizerRank.scalar_of_minor _ _ _ (hminor g)
    · show block (X b) g*block B g=block B g*block (X b) g
      rw [← block_mul _ _ (even_X b hd),← block_mul _ _ hEven,hX.eq]
    · show block A g*block B g=block B g*block A g
      rw [← block_mul _ _ hA,← block_mul _ _ hEven,hAB.eq]
  have hs := common_scalar B (normD s 3) hEven hY (hD 3).symm
    _ _ (hblock 0) (hblock 1)
  refine ⟨block B 0 0 0,?_⟩
  have h := congrArg (fun M : M8 => M*N 1) hs
  change (N 0*inv (N 1))*N 1=(block B 0 0 0 • (1 : M8))*N 1 at h
  simpa only [mul_assoc,inv_left _ hN,mul_one,Matrix.smul_mul,one_mul] using h

theorem odd_of_proportional (N M : M8 (K:=K))
    (h : ∃ a : K, N=a • M) (J : M8 (K:=K)) :
    CommutatorIdentities.odd N M J=0 := by
  obtain ⟨a,ha⟩ := h
  rw [ha]
  unfold CommutatorIdentities.odd
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,sub_self]

/-- Both odd remainder evaluations vanish at the finite boundary.
Only the left normalized product enters the selected rank-15 minors. -/
theorem boundary_both {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (c d : K)
    (hq : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hJ : (refJ0 b l+c • refJ1 b l).det≠0)
    (hN : (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d).det≠0)
    (hY : (blockAt (normD (EtaArchive.actualSource b) 3) 0 1).det≠0)
    (hcross : ∀ h : Fin 2, CommutatorIdentities.cross
      (refR b m+d • refU b m) (refJ0 b l+c • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) v l m h) c d)=0)
    (hminor : ∀ g : Fin 2,
      (BoundaryCentralizerRank.minor (block (X b) g)
        (block ((refR b m+d • refU b m)*(refJ0 b l+c • refJ1 b l)) g)).det≠0) :
    ∀ J : M8 (K:=K), CommutatorIdentities.odd
      (affine (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
      (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d) J=0 := by
  have hp := proportional o c d hq hJ hN hY hcross hminor
  intro J
  exact odd_of_proportional _ _ hp J

end Brent.Paper2.Nonlinear.Receiving.FinalProportional
