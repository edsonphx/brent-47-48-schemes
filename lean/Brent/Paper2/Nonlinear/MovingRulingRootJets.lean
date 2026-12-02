import Brent.Paper2.Nonlinear.ActualOddJetTransport

/-! Explicit first-order roots of the normalized moving ruling quadratic. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingRulingRootJets
open PhysicalSource ActualDonorCancellation FirstJetPath
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def velocity (p l m : K) : K := -rulingD p l/(l-m)

def root (p l m : K) : DualNumber K := ⟨l,velocity p l m⟩

theorem velocity_mul (p l m : K) (h : l≠m) :
    (l-m)*velocity p l m= -rulingD p l := by
  unfold velocity
  field_simp [sub_ne_zero.mpr h]

theorem velocity_sum (p l m : K) (h : l≠m) :
    velocity p l m+velocity p m l= -p := by
  have h1 := velocity_mul p l m h
  have h2 := velocity_mul p m l h.symm
  unfold rulingD at h1 h2
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination h1-h2

theorem velocity_product (p l m : K) (h : l≠m) :
    l*velocity p m l+m*velocity p l m=1 := by
  have h1 := velocity_mul p l m h
  have h2 := velocity_mul p m l h.symm
  unfold rulingD at h1 h2
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination m*h1-l*h2

theorem moving_sum (b : GraphBase K) (p l m : K)
    (h : l≠m) (hs : l+m= -cg b.physical) :
    root p l m+root p m l=⟨-cg b.physical,-p⟩ := by
  apply TrivSqZeroExt.ext
  · exact hs
  · exact velocity_sum p l m h

theorem moving_product (b : GraphBase K) (p l m : K)
    (h : l≠m) (hp : l*m= -b.A) :
    root p l m*root p m l=⟨-b.A,1⟩ := by
  apply TrivSqZeroExt.ext
  · exact hp
  · simpa [root,DualNumber.snd_mul,smul_eq_mul,mul_comm,add_comm] using
      velocity_product p l m h

theorem moving_mobius (b : GraphBase K) (p l m : K)
    (h : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    (1+(⟨p,0⟩ : DualNumber K)*root p l m)*root p m l=
      -(root p l m+⟨cg b.physical+b.A*p,0⟩) := by
  have h1 := moving_sum b p l m h hs
  have h2 := moving_product b p l m h hp
  calc
    _ = root p m l+(⟨p,0⟩ : DualNumber K)*(root p l m*root p m l) := by ring
    _ = _ := by
      rw [h2]
      apply TrivSqZeroExt.ext
      · simp [root,TrivSqZeroExt.fst_mul]
        linear_combination hs
      · simp [root,DualNumber.snd_mul,smul_eq_mul]
        linear_combination velocity_sum p l m h

theorem velocity_nonzero (b : GraphBase K) (p l m : K)
    (h : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hn : p*cg b.physical+b.A*p^2-1≠0) :
    velocity p l m≠0 := by
  have hm : rulingD p l*m=rulingN b p l := by
    unfold rulingD rulingN
    linear_combination hs+p*hp
  exact div_ne_zero (neg_ne_zero.mpr (rulingD_ne b p l m hm hn))
    (sub_ne_zero.mpr h)

/-- Bind the normalized root pair to the physical first-order input
whose u-coordinate is eps/p0. -/
theorem physical_root_pair (b : GraphBase K) (l m : K)
    (h : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (h0 : p0 b≠0) :
    let p := PhysicalReference.rulingRatio b
    root p l m+root p m l=
      (⟨-cg b.physical,0⟩ : DualNumber K)-epsU b*⟨p1 b,0⟩ ∧
    root p l m*root p m l=epsU b*⟨p0 b,0⟩-⟨b.A,0⟩ := by
  dsimp only
  rw [moving_sum b _ l m h hs,moving_product b _ l m h hp]
  constructor <;> apply TrivSqZeroExt.ext <;>
    simp [epsU,p0,p1,PhysicalReference.rulingRatio,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul,div_eq_mul_inv,mul_comm,h0]

end
end Brent.Paper2.Nonlinear.Receiving.MovingRulingRootJets
