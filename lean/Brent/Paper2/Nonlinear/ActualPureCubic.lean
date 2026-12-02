import Brent.Paper2.Nonlinear.CubicHomogeneousPolarization
import Brent.Paper2.Nonlinear.CubicRootExchange
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! Pure cubic cancellation using the common mixed Pfaffian of
the physical Gram pencil. In contrast to generic determinant
balance, this uses the first polarized coefficient of that common
Pfaffian, including the two transpose-related receiver terms. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualPureCubic
open PhysicalSource CubicBalance ActualCubic CubicHomogeneousPolarization
open SourceAlternating SourceAffineBinding ActualAffineInverse
open PhysicalReference (refR refU weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- A division-free extraction of the cubic homogeneous coefficient.
The evaluations are an identity of polynomials, not a sample-based
claim about vanishing of an unknown polynomial. -/
theorem homogeneous_extract (A B : M4 (K:=K)) :
    12*homogeneous A B=
      (A+2 • B).det-(A+(-2 : K) • B).det-
      2*((A+B).det-(A+(-1 : K) • B).det) := by
  have h (t : K) := det_expand A B (0 : M4 (K:=K)) t 0
  simp only [zero_smul,add_zero,SmallDet.det4_eq] at h
  have hdet (t : K) : (t • B).det=t^4*B.det := by
    simp [Matrix.det_smul]
  have he (t : K) :
      (A+t • B).det=A.det+
        (coeff A B 0).c*t+(coeff A B 0).cc*t^2+
        homogeneous A B*t^3+t^4*B.det := by
    rw [h t,hdet]
    simp [CubicReduction.eval,homogeneous] <;> ring
  rw [show A+B=A+(1 : K) • B by simp,he 2,he (-2),he 1,he (-1)]
  ring

theorem homogeneous_left_mul (L A B : M4 (K:=K)) :
    homogeneous (L*A) (L*B)=L.det*homogeneous A B := by
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  rw [homogeneous_extract]
  simp only [← Matrix.mul_smul,← Matrix.mul_add,Matrix.det_mul]
  rw [show (12 : K)*(L.det*homogeneous A B)=
      L.det*(12*homogeneous A B) by ring,homogeneous_extract]
  ring

/-- For skew Z the linear-in-A coefficient of det(Z+tA) depends
only on the alternating part of A. This is the Pfaffian
polarization identity with the factor two already accounted for. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem homogeneous_skew (A Z : M4 (K:=K))
    (hz : Z.transpose= -Z) :
    homogeneous A Z=pf Z*mixed (A-A.transpose) Z := by
  rw [skew_of_transpose Z hz]
  simp [homogeneous,coeff,rowDet,pf,entries,mixed,SkewProduct.pf,
    SkewProduct.skew,SmallDet.det4,SmallDet.det3,Matrix.sub_apply,
    Matrix.transpose_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem homogeneous_neg (A B : M4 (K:=K)) :
    homogeneous A (-B)= -homogeneous A B := by
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  rw [homogeneous_extract,mul_neg,homogeneous_extract]
  simp only [smul_neg,neg_smul,neg_neg,one_smul,sub_eq_add_neg]
  ring

theorem mixed_sub_left (A B Z : M4 (K:=K)) :
    mixed (A-B) Z=mixed A Z-mixed B Z := by
  simp [mixed,Matrix.sub_apply] <;> ring

theorem mixed_scale_left (t : K) (A Z : M4 (K:=K)) :
    mixed (t • A) Z=t*mixed A Z := by
  simp [mixed,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- The derivative of the Gram matrix is the sum of the receiver
cross term and its negative transpose, since Omega is alternating. -/
theorem gram_difference (b : GraphBase K) (x : K) :
    Gfull b (x+1)-Gfull b (x-1)=
      (2 : K) • (Lfull b x*R b.physical 1-
        (Lfull b x*R b.physical 1).transpose) := by
  have hp : refR b (x+1)=refR b x+R b.physical 1 := by
    simp only [refR,cache_eq,add_smul,one_smul]
    abel
  have hm : refR b (x-1)=refR b x-R b.physical 1 := by
    simp only [refR,cache_eq,sub_smul,one_smul]
    abel
  unfold Gfull Lfull
  rw [hp,hm]
  simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_transpose,PhysicalReference.omega_skew,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    two_smul]
  noncomm_ring

/-- The mixed Pfaffian is common at every x. Taking its exact
central difference gives the common skew part of L_x R_1. -/
theorem mixed_receiver_cross (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) :
    let W := Lfull b x*R b.physical 1
    mixed (block W 0-(block W 0).transpose) (block (weightedZ b) 0)=
      mixed (block W 1-(block W 1).transpose) (block (weightedZ b) 1) := by
  dsimp only
  have h₁ := mixed_common b u hd hc hr (x+1)
  have h₂ := mixed_common b u hd hc hr (x-1)
  have hg (g : Fin 2) :=
    congrArg (fun M : M8 (K:=K) => block M g) (gram_difference b x)
  simp only [block_sub,block_smul,block_transpose] at hg
  have he (g : Fin 2) :=
    congrArg (fun M : M4 (K:=K) => mixed M (block (weightedZ b) g)) (hg g)
  simp only [mixed_sub_left,mixed_scale_left] at he
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  linear_combination h₁-h₂-(he 0)+(he 1)

theorem gram_balanced (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    balanced (Gfull b x) := by
  have h (g : Fin 2) : (block (Gfull b x) g).det=
      pf (block (Gfull b x) g)*pf (block (Gfull b x) g) := by
    let M := block (Gfull b x) g
    have hs : M.transpose= -M := by
      dsimp [M]
      rw [← block_transpose,G_skew]
      rfl
    change M.det=pf M*pf M
    rw [← SmallDet.det4_eq]
    have e := SkewProduct.pfaffian_square (entries M)
    rwa [← skew_of_transpose M hs] at e
  unfold balanced
  rw [h 0,h 1,pfG_common b u x]

theorem reference_balanced (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    balanced (refR b x) := by
  simpa only [refR,cache_eq,one_smul] using
    balanced_receiver_pencil b.physical u 1 x

theorem L_balanced (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hR : (refR b x).det≠0) : balanced (Lfull b x) := by
  have h := gram_balanced b u x
  change (block (Lfull b x*refR b x) 0).det=
    (block (Lfull b x*refR b x) 1).det at h
  rw [block_mul _ _ (L_even b x),block_mul _ _ (L_even b x),
    Matrix.det_mul,Matrix.det_mul] at h
  have hb := reference_balanced b u x
  unfold balanced at hb
  rw [hb] at h
  have hi := congrArg Matrix.det (block_right_inv (refR b x)
    (reference_even b x) hR 1)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  have hn : (block (refR b x) 1).det≠0 := by
    intro hz
    rw [hz,zero_mul] at hi
    exact zero_ne_one hi
  exact mul_right_cancel₀ hn h

/-- The physical reference direction has equal block determinants
on the Gram unit open, without an intertwiner, a second root, or a
unit assumption on the donor resolvent. The Gram unit itself implies
the reference unit by multiplicativity of the determinant. -/
theorem reference_direction_balanced (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) (hL : (Lfull b x).det≠0) :
    balanced (refU b x) := by
  have hR : (refR b x).det≠0 := by
    intro hz
    apply hL
    rw [Lfull,Matrix.det_mul,Matrix.det_transpose,hz,zero_mul]
  have hZdet (g : Fin 2) :
      (block (weightedZ b) g).det=
        pf (block (weightedZ b) g)*pf (block (weightedZ b) g) := by
    let M := block (weightedZ b) g
    change M.det=pf M*pf M
    rw [← SmallDet.det4_eq]
    have e := SkewProduct.pfaffian_square (entries M)
    rwa [← skew_of_transpose M (Z_block_skew b u hd hc hr g)] at e
  have hZ : balanced (weightedZ b) := by
    unfold balanced
    rw [hZdet 0,hZdet 1,pfZ_common b u hd hc hr]
  rw [← PhysicalReference.reference_pairing b x hL] at hZ
  unfold balanced at hZ
  rw [block_mul _ _ (L_even b x),block_mul _ _ (L_even b x),
    Matrix.det_mul,Matrix.det_mul] at hZ
  have hb := L_balanced b u x hR
  unfold balanced at hb
  rw [hb] at hZ
  have hi := congrArg Matrix.det (block_right_inv (Lfull b x)
    (L_even b x) hL 1)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  have hn : (block (Lfull b x) 1).det≠0 := by
    intro hz
    rw [hz,zero_mul] at hi
    exact zero_ne_one hi
  exact mul_left_cancel₀ hn hZ

/-- The actual pure polarization vanishes across the two parity
blocks. The only field assumptions are the physical open units
already used to construct the reference inverse. -/
theorem pure_polarization (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    homogeneous (block (R b.physical 1) 0) (block (refU b x) 0)=
      homogeneous (block (R b.physical 1) 1) (block (refU b x) 1) := by
  let L := Lfull b x
  let W := L*R b.physical 1
  let Z := weightedZ b
  have hU (g : Fin 2) : block L g*block (refU b x) g=block Z g := by
    have h := congrArg (fun M : M8 (K:=K) => block M g)
      (PhysicalReference.reference_pairing b x hL)
    change block (L*refU b x) g=block Z g at h
    rwa [block_mul _ _ (L_even b x)] at h
  have hW (g : Fin 2) : block L g*block (R b.physical 1) g=block W g :=
    (block_mul _ _ (L_even b x) g).symm
  have hpol (g : Fin 2) :
      (block L g).det*homogeneous (block (R b.physical 1) g) (block (refU b x) g)=
        pf (block Z g)*mixed (block W g-(block W g).transpose) (block Z g) := by
    rw [← homogeneous_left_mul,hW,hU,homogeneous_skew _ _
      (Z_block_skew b u hd hc hr g)]
  have h0 := hpol 0
  have h1 := hpol 1
  have hb : (block L 0).det=(block L 1).det := L_balanced b u x hR
  rw [hb,pfZ_common b u hd hc hr,mixed_receiver_cross b u hd hc hr x] at h0
  have hi := congrArg Matrix.det (block_right_inv L (L_even b x) hL 1)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  apply mul_left_cancel₀ (show (block L 1).det≠0 by
    intro hz
    rw [hz,zero_mul] at hi
    exact zero_ne_one hi)
  exact h0.trans h1.symm

theorem actual_pure_cubic (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (l m : K)
    (hlR : (refR b l).det≠0) (hlL : (Lfull b l).det≠0)
    (hmR : (refR b m).det≠0) (hmL : (Lfull b m).det≠0) :
    (chartCoeff b l m).ccc=0 ∧ (chartCoeff b l m).ddd=0 := by
  have hleft := actual_top b l m 1 0
  have hright := actual_top b l m 0 1
  simp only [ActualOddInfinity.top,one_pow,zero_pow (by decide : 3≠0),
    zero_pow (by decide : 2≠0),mul_one,mul_zero,zero_mul,add_zero,zero_add,
    one_smul,zero_smul,CubicRootExchange.block_neg,add_zero,zero_add] at hleft hright
  rw [homogeneous_neg,homogeneous_neg,
    pure_polarization b u hd hc hr l hlR hlL,sub_self,mul_zero] at hleft
  rw [pure_polarization b u hd hc hr m hmR hmL,sub_self,mul_zero] at hright
  exact ⟨hleft,hright⟩

end Brent.Paper2.Nonlinear.Receiving.ActualPureCubic
