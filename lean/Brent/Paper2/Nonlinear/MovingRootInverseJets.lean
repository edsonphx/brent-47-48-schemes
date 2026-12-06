import Brent.Paper2.Nonlinear.MovingPfaffianAdjugate

/-! The actual ruling denominator and root difference in the
dual-number chart. No field structure on dual numbers is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingRootInverseJets
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualOddJetTransport FirstJetPath RulingPolynomialJets
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def reciprocal (a da : K) : DualNumber K := ⟨a⁻¹,-da*a⁻¹*a⁻¹⟩

theorem reciprocal_right (a da : K) (ha : a≠0) :
    (⟨a,da⟩ : DualNumber K)*reciprocal a da=1 := by
  apply TrivSqZeroExt.ext
  · simp [reciprocal,TrivSqZeroExt.fst_mul,ha]
  · simp [reciprocal,DualNumber.snd_mul,smul_eq_mul]
    field_simp [ha] <;> ring

theorem reciprocal_left (a da : K) (ha : a≠0) :
    reciprocal a da*(⟨a,da⟩ : DualNumber K)=1 := by
  rw [mul_comm,reciprocal_right a da ha]

theorem moving_difference (p l m : K) :
    MovingRulingRootJets.root p m l-MovingRulingRootJets.root p l m=
      (⟨m-l,MovingRulingRootJets.velocity p m l-MovingRulingRootJets.velocity p l m⟩ :
        DualNumber K) := by
  rfl

theorem moving_difference_unit (p l m : K) (hne : l≠m) :
    (MovingRulingRootJets.root p m l-MovingRulingRootJets.root p l m)*
      reciprocal (m-l) (MovingRulingRootJets.velocity p m l-MovingRulingRootJets.velocity p l m)=1 := by
  rw [moving_difference]
  exact reciprocal_right _ _ (sub_ne_zero.mpr hne.symm)

/-- The clearing factor is exactly the moving denominator times
the moving root difference, including its nilpotent coefficient. -/
theorem moving_e (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    polyJet (ePoly b p) l (MovingRulingRootJets.velocity p l m)=
      (1+(⟨p,0⟩ : DualNumber K)*MovingRulingRootJets.root p l m)*
        (MovingRulingRootJets.root p m l-MovingRulingRootJets.root p l m) := by
  have hm := MovingRulingRootJets.moving_mobius b p l m hne hs hp
  change jetHom l (MovingRulingRootJets.velocity p l m) (ePoly b p)=_
  rw [ePoly,map_sub,map_neg,map_add,jetHom_X,jetHom_C,map_mul,
    map_add,map_one,map_mul,jetHom_C,jetHom_X]
  change -(MovingRulingRootJets.root p l m+⟨cg b.physical+b.A*p,0⟩)-
    MovingRulingRootJets.root p l m*(1+⟨p,0⟩*MovingRulingRootJets.root p l m)=_
  rw [← hm]
  ring

/-- Explicit inverse of the moving reference matrix, using only
the inverse of its constant term in the original field. -/
def inverseJet (A B : M8 (K:=K)) :
    Matrix (Fin 8) (Fin 8) (DualNumber K) :=
  dj (inv A) (-(inv A*B*inv A))

theorem inverseJet_right (A B : M8 (K:=K)) (hA : A.det≠0) :
    dj A B*inverseJet A B=dj 1 0 := by
  rw [inverseJet,dj_mul,inv_right _ hA,Matrix.mul_neg]
  rw [← mul_assoc A (inv A*B) (inv A),← mul_assoc A (inv A) B,
    inv_right _ hA,one_mul,neg_add_cancel]

theorem reference_inverse_jet (b : GraphBase K) (p l m : K)
    (hR : (PhysicalReference.refR b l).det≠0) :
    matrixJet (rPoly b) l (MovingRulingRootJets.velocity p l m)*
      inverseJet (PhysicalReference.refR b l)
        (MovingRulingRootJets.velocity p l m • R b.physical 1)=dj 1 0 := by
  rw [MovingPfaffianAdjugate.r_jet]
  exact inverseJet_right _ _ hR

end
end Brent.Paper2.Nonlinear.Receiving.MovingRootInverseJets
