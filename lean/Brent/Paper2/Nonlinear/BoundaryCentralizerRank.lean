import Brent.Paper2.Nonlinear.CrossProjectorBinding
import Brent.Paper2.Nonlinear.RankSpecialization

/-! C195-H finite donor boundary. The common centralizer is tested
on the complement to scalar matrices given by Z_00 = 0.
The witness uses the original rational source and both finite boundary
points, rather than an asserted rank receipt. -/
namespace Brent.Paper2.Nonlinear.BoundaryCentralizerRank
open scoped BigOperators
open CrossProjectorBinding (vec vec_injective)
open CrossPolynomialOperator (kron)
abbrev M (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R
variable {R S : Type*} [CommRing R] [CommRing S]

def commOp (x : M R 4) : M R 16 :=
  kron x 1-kron 1 x.transpose

def operator (x a : M R 4) : Matrix (Fin 32) (Fin 16) R :=
  fun i j => if i.val<16 then commOp x (Fin.ofNat 16 i.val) j
    else commOp a (Fin.ofNat 16 i.val) j

def selected : Fin 15 → Fin 32 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,16,17,18]

def minor (x a : M R 4) : M R 15 :=
  (operator x a).submatrix selected Fin.succ

theorem commOp_action (x z : M R 4) :
    (commOp x).mulVec (vec z)=vec (x*z-z*x) := by
  have h : (commOp x).mulVec (vec z)=
      (kron x 1).mulVec (vec z)-(kron 1 x.transpose).mulVec (vec z) := by
    funext i
    simp [commOp,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]
  rw [h,CrossProjectorBinding.left_action,CrossProjectorBinding.right_action,
    CrossProjectorBinding.vec_sub]

theorem operator_annihilates (x a z : M R 4)
    (hx : Commute x z) (ha : Commute a z) :
    (operator x a).mulVec (vec z)=0 := by
  have h₁ : (commOp x).mulVec (vec z)=0 := by
    rw [commOp_action,hx.eq,sub_self,CrossProjectorBinding.vec_zero]
  have h₂ : (commOp a).mulVec (vec z)=0 := by
    rw [commOp_action,ha.eq,sub_self,CrossProjectorBinding.vec_zero]
  funext i
  by_cases hi : i.val<16
  · simpa [operator,Matrix.mulVec,dotProduct,hi] using
      congrFun h₁ (Fin.ofNat 16 i.val)
  · simpa [operator,Matrix.mulVec,dotProduct,hi] using
      congrFun h₂ (Fin.ofNat 16 i.val)

theorem minor_map (f : R →+* S) (x a : M R 4) :
    (minor x a).map f=minor (x.map f) (a.map f) := by
  ext i j
  simp [minor,operator,commOp,kron,Matrix.map_apply,Matrix.submatrix_apply,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.one_apply,apply_ite]

/-- All centralizing matrices are scalar once the selected minor is
a unit. Deleting the (0,0) coordinate is justified by subtracting
the scalar matrix z_00 I, not by removing an arbitrary variable. -/
theorem scalar_of_minor {K : Type*} [Field K] (x a z : M K 4)
    (hm : (minor x a).det≠0)
    (hx : Commute x z) (ha : Commute a z) :
    z=z 0 0 • (1 : M K 4) := by
  let w := z-z 0 0 • (1 : M K 4)
  have hw0 : w 0 0=0 := by simp [w,Matrix.sub_apply,Matrix.smul_apply]
  have hcomm (b : M K 4) (h : Commute b z) : Commute b w := by
    apply h.sub_right
    show b*(z 0 0 • (1 : M K 4))=(z 0 0 • (1 : M K 4))*b
    simp [Matrix.mul_smul,Matrix.smul_mul]
  have hv := operator_annihilates x a w (hcomm x hx) (hcomm a ha)
  let v : Fin 15 → K := fun j => vec w j.succ
  have hz : (minor x a).mulVec v=0 := by
    funext i
    have hi := congrFun hv (selected i)
    change (∑ j : Fin 16, operator x a (selected i) j*vec w j)=0 at hi
    rw [Fin.sum_univ_succ] at hi
    have h0 : vec w 0=0 := hw0
    rw [h0,mul_zero,zero_add] at hi
    exact hi
  have hv0 := Closure.mulVec_zero_of_unit_det (minor x a)
    (isUnit_iff_ne_zero.mpr hm) v hz
  have hflat : vec w=0 := by
    funext i
    refine Fin.cases ?_ (fun j => congrFun hv0 j) i
    exact hw0
  have hw : w=0 := vec_injective (by simpa using hflat)
  exact sub_eq_zero.mp hw

section Witness
open OddRuling (F)
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

/-- X is reconstructed by the alternating pairing, using the same
archived R and Omega as the final odd operator. -/
def donorX : M F 8 :=
  OddRuling.cache ((OddRuling.Om*OddRuling.R 0*
    OddRuling.inv (OddRuling.R 1)*OddRuling.inv OddRuling.Om).transpose)

def boundaryA (t : Fin 2) : M F 8 :=
  let (c,d) := OddRuling.boundaryPoints t
  let l := OddRuling.leftRef
  let m := OddRuling.rightRef
  OddRuling.cache ((m.r+d • m.u)*(l.j0+c • l.j1))

def witnessX (g : Fin 2) : M F 4 := OddRuling.block donorX g.val
def witnessA (t g : Fin 2) : M F 4 := OddRuling.block (boundaryA t) g.val

def witnessMinor (t g : Fin 2) : M F 15 :=
  OddRuling.cache (minor (witnessX g) (witnessA t g))
def witnessInverse (t g : Fin 2) : M F 15 :=
  OddRuling.inv (witnessMinor t g)

theorem cache_eq {n : Nat} (a : M F n) : OddRuling.cache a=a := by
  ext i j
  simp [OddRuling.cache,Array.getD]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The verifier checks the complete inverse, not only a number
reported by modular Gaussian elimination. Both points and both
blocks are included. -/
theorem witness_inverse_entries : ∀ t g : Fin 2, ∀ i j : Fin 15,
    (witnessInverse t g*witnessMinor t g) i j=(1 : M F 15) i j := by decide +kernel

theorem witness_nonzero (t g : Fin 2) :
    (minor (witnessX g) (witnessA t g)).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (witness_inverse_entries t g))
  rw [Matrix.det_mul,Matrix.det_one,witnessMinor,cache_eq] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

/-- Exact characteristic-zero specialization at one boundary point.
The finite-algebra lift must still be constructed; the modular
witness cannot be used as a generic vanishing test. -/
theorem scalar_of_specialization {K : Type*} [Field K]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (x a : M R 4) (t g : Fin 2)
    (hx : x.map s=witnessX g) (ha : a.map s=witnessA t g)
    (z : M K 4) (hc : Commute (x.map j) z) (hd : Commute (a.map j) z) :
    z=z 0 0 • (1 : M K 4) := by
  apply scalar_of_minor _ _ z _ hc hd
  have hmod : ((minor x a).map s).det≠0 := by
    rw [minor_map,hx,ha]
    exact witness_nonzero t g
  intro hz
  have hbase : (minor x a).det=0 := by
    apply hj
    rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,minor_map]
    exact hz
  apply hmod
  rw [← RingHom.map_det,RingHom.mapMatrix_apply,hbase,map_zero]

end Witness
end Brent.Paper2.Nonlinear.BoundaryCentralizerRank
