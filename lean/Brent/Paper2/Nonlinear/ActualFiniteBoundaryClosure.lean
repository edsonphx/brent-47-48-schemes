import Brent.Paper2.Nonlinear.BoundaryCentralizerRank
import Brent.Paper2.Nonlinear.FiniteOddBoundary

/-! Exact finite-boundary descent of the two odd numerators.
The source ratio centralizes X and the odd donor intertwiner, and
cross compatibility centralizes the normalized even reference.
The four rank-15 minors have a separate specialized witness.
The generic finite-algebra specialization and its units remain
explicit hypotheses until the actual quadratic lift is constructed. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualFiniteBoundaryClosure
open PhysicalSource CubicBalance ActualNumerators ActualOddInfinity
open FiniteOddBoundary
open DonorCompatibility (normD commute_inverse commute_L)
open PhysicalReference (refR refU refJ0 refJ1)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem reconstruct_X (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hr : (R b.physical 1).det≠0)
    (ho : (Om b.physical).det≠0) :
    X b=(Om b.physical*R b.physical 0*inv (R b.physical 1)*
      inv (Om b.physical)).transpose := by
  have h := NormalizedPairing.all_normalized b.physical u
    (inv (D b.physical 1)) (inv (R b.physical 1)) (inv (Om b.physical))
    (inv_right _ hd) (inv_right _ hr) (inv_left _ ho) 0
  -- X is cached, so the normalized pairing must be rewritten by
  -- the proved cache identity, not by definitional equality.
  have hX : X b=D b.physical 0*inv (D b.physical 1) := by
    rw [X,cache_eq]
  rw [← hX] at h
  have h' : Om b.physical*R b.physical 0*inv (R b.physical 1)*
      inv (Om b.physical)=(X b).transpose := by
    calc
      _ = Om b.physical*(R b.physical 0*inv (R b.physical 1))*
          inv (Om b.physical) := by noncomm_ring
      _ = _ := by
        rw [h]
        calc
          _ = (Om b.physical*inv (Om b.physical))*(X b).transpose*
              (Om b.physical*inv (Om b.physical)) := by noncomm_ring
          _ = _ := by rw [inv_right _ ho,one_mul,mul_one]
  rw [h',Matrix.transpose_transpose]

/-- Common right denominators do not change the ratio of two
numerators. This is valid at the scalar-denominator zero. -/
theorem ratio_cancel (a b d : M8 (K:=K))
    (hb : b.det≠0) (hd : d.det≠0) :
    (a*d)*inv (b*d)=a*inv b := by
  have hi : inv (b*d)=inv d*inv b := by
    apply inv_of_right
    calc
      _ = b*(d*inv d)*inv b := by noncomm_ring
      _ = _ := by rw [inv_right _ hd,mul_one,inv_right _ hb]
  rw [hi]
  calc
    _ = a*(d*inv d)*inv b := by noncomm_ring
    _ = _ := by rw [inv_right _ hd,mul_one]

theorem leadingNorm_commutes_donor (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (l m c d : K) (h : Fin 2) (i : Fin 4) :
    Commute (normD s i) (leadingNorm s v l m c d h) := by
  have hx : normD s 0=X s.base := by simp [normD,X,cache_eq]
  have hD (j k : Fin 4) : Commute (normD s j) (normD s k) :=
    DonorAlgebra.physical_commutes s.base.physical u hδ j k
  have hL : Commute (normD s i) (L s v) := by
    apply commute_L s v _ hS
    rw [← hx]
    exact hD i 0
  exact hL.mul_right (commute_mix s _ h _ (hD i 2) (hD i 3))

theorem cross_ratio (a n o j : M8 (K:=K))
    (ho : o.det≠0) (hj : j.det≠0)
    (hn : Commute a (n*j)) (hc : Commute a (o*j)) :
    Commute a (n*inv o) := by
  have hu : (o*j).det≠0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero ho hj
  rw [← ratio_cancel n o j ho hj]
  exact hn.mul_right (commute_inverse _ _ hu hc)

/-- The two scalar block centralizers coincide by the actual odd
donor intertwiner. Only its upper off-diagonal block needs to be
invertible; no diagonalization or choice of eigenvectors is used. -/
theorem common_scalar (B Y : M8 (K:=K))
    (he : even B) (hY : (blockAt Y 0 1).det≠0)
    (hBY : Commute B Y) (a d : K)
    (h0 : block B 0=a • (1 : M4 (K:=K)))
    (h1 : block B 1=d • (1 : M4 (K:=K))) :
    B=a • (1 : M8 (K:=K)) := by
  have h := congrArg (fun M : M8 => blockAt M 0 1) hBY.eq
  rw [blockAt_mul,blockAt_mul,off_zero B he 0 1 (by decide),
    zero_mul,mul_zero,add_zero,zero_add] at h
  change block B 0*blockAt Y 0 1=blockAt Y 0 1*block B 1 at h
  rw [h0,h1,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one] at h
  have ht := congrArg (fun M : M4 => M*inv (blockAt Y 0 1)) h
  simp only [Matrix.smul_mul,inv_right _ hY] at ht
  have hs : a=d := by
    simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using
      congrFun (congrFun ht 0) 0
  have h1' : block B 1=a • (1 : M4 (K:=K)) := by rw [h1,hs]
  ext i j
  have he' := he i j
  have hh0 := congrFun (congrFun h0 (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have hh1 := congrFun (congrFun h1' (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  fin_cases i <;> fin_cases j <;>
    norm_num [block,Matrix.smul_apply,Matrix.one_apply,Fin.ofNat] at he' hh0 hh1 ⊢ <;>
    first | exact hh0 | exact hh1 | exact he'

/-- Source-level finite boundary theorem. The rank hypotheses are
precisely the two selected 15-square minors of the common
centralizer, not assumptions about the desired odd commutator. -/
theorem finite_boundary_odd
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
    (hY : (blockAt (normD s 3) 0 1).det≠0)
    (hcross : ∀ h : Fin 2, Commute A (affine (oddAffine s v l m h) c d*J))
    (hminor : ∀ g : Fin 2,
      (BoundaryCentralizerRank.minor (block (X s.base) g) (block A g)).det≠0) :
    CommutatorIdentities.odd (affine (oddAffine s v l m 0) c d)
      (affine (oddAffine s v l m 1) c d) J=0 := by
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
  have hAB : Commute A B := cross_ratio A _ _ J hN hJ (hcross 0) (hcross 1)
  have hblock (g : Fin 2) : block B g=block B g 0 0 • (1 : M4 (K:=K)) := by
    apply BoundaryCentralizerRank.scalar_of_minor _ _ _ (hminor g)
    · show block (X s.base) g*block B g=block B g*block (X s.base) g
      rw [← block_mul _ _ (even_X s.base hd),← block_mul _ _ hEven,hX.eq]
    · show block A g*block B g=block B g*block A g
      rw [← block_mul _ _ hA,← block_mul _ _ hEven,hAB.eq]
  have hs := common_scalar B (normD s 3) hEven hY (hD 3).symm
    _ _ (hblock 0) (hblock 1)
  have hrel : N 0=block B 0 0 0 • N 1 := by
    have h := congrArg (fun M : M8 => M*N 1) hs
    change (N 0*inv (N 1))*N 1=(block B 0 0 0 • (1 : M8))*N 1 at h
    simpa only [mul_assoc,inv_left _ hN,mul_one,Matrix.smul_mul,one_mul] using h
  change N 0*J*N 1-N 1*J*N 0=0
  simp only [hrel,Matrix.smul_mul,Matrix.mul_smul,sub_self]

end Brent.Paper2.Nonlinear.Receiving.ActualFiniteBoundaryClosure
