import Brent.Paper2.Nonlinear.Agent99ArchiveAxisDonor

/-! Eliminate the actual moving donor multiplier using the two physical
shift factors. Only inverses of regular constant matrices are used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
open PhysicalSource ActualDonorCancellation ActualDonorDivision ActualNumerators
open Agent26CrossBoundary FirstJetPath
open Agent60CrossRulingJet (constantHom)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem constant_matrix (A : M8 (K:=K)) :
    A.map constantHom=dj A 0 := by
  ext i j
  rfl

theorem shift_jet (b : GraphBase K) (p l m : K) :
    donorShift constantHom b (rootJet p l m)=
      dj (shift (X b) l) (rootDot p l m • (1 : M8 (K:=K))) := by
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [donorShift,constantHom,constantJet,rootJet,dj,shift,
      Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul,Matrix.one_apply]

/-- The moving shifted donor matrices multiply to the precise epsS
of FirstJetPath, including its linear term I-pX. -/
theorem moving_shift_factor (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    donorShift constantHom b (rootJet p l m)*
      donorShift constantHom b (rootJet p m l)=epsS b p := by
  let J : Jet8 K := (X b).map constantHom
  let L := rootJet p l m
  let M := rootJet p m l
  change (J+L • 1)*(J+M • 1)=_
  calc
    _ = J*J+(L+M) • J+(L*M) • (1 : Jet8 K) := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
        Matrix.mul_smul,one_mul,mul_one,smul_smul,add_smul]
      abel
    _ = epsS b p := by
      dsimp only [J,L,M]
      rw [rootJet_sum p (cg b.physical) l m hne hs,
        rootJet_prod p b.A l m hne hp,constant_matrix]
      have hI : (1 : Jet8 K)=dj (1 : M8 (K:=K)) 0 := by
        ext i j
        simp [dj,Matrix.one_apply]
      rw [hI,dj_mul,dj_smul,dj_smul,dj_add,dj_add]
      simp only [mul_zero,zero_mul,add_zero,zero_add,smul_zero,epsS,dir]
      congr 1
      · simp only [Q,cache_eq,neg_smul]
        abel
      · simp only [one_smul,neg_smul]
        abel

/-- The inverse multiplier is also a left solution. The only inverse
appearing here is the original fixed Q inverse, justified by hQ. -/
theorem moving_multiplier_left (b : GraphBase K) (p : K)
    (hQ : (Q b).det≠0) : epsL b p*epsS b p=dj (Q b) 0 := by
  have hc : Commute (dir b p) (Q b) := by
    change (1-p • X b)*Q b=Q b*(1-p • X b)
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,one_mul,mul_one,Q_X_commute b]
  have he : inv (Q b)*dir b p*Q b=dir b p := by
    rw [mul_assoc,hc.eq,← mul_assoc,inv_left _ hQ,one_mul]
  rw [epsL,epsS,dj_mul,one_mul,Matrix.neg_mul,he,add_neg_cancel]

def shiftInverse (b : GraphBase K) (p l m : K) : Jet8 K :=
  Worker17.inverseJet (shift (X b) l)
    (rootDot p l m • (1 : M8 (K:=K)))

theorem moving_shift_inverse (b : GraphBase K) (p l m : K)
    (hl : (shift (X b) l).det≠0) :
    donorShift constantHom b (rootJet p l m)*shiftInverse b p l m=1 := by
  rw [shift_jet,shiftInverse,Worker17.inverseJet_right _ _ hl]
  ext i j
  simp [dj,Matrix.one_apply]

/-- Exact cancellation of the companion shift in the moving odd slot.
No inversion in the dual-number ring, nor division by an infinitesimal. -/
theorem moving_multiplier_companion (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hQ : (Q b).det≠0) (hl : (shift (X b) l).det≠0) :
    epsL b p*donorShift constantHom b (rootJet p m l)=
      dj (Q b) 0*shiftInverse b p l m := by
  let L := donorShift constantHom b (rootJet p l m)
  let M := donorShift constantHom b (rootJet p m l)
  let Li := shiftInverse b p l m
  have hi : L*Li=1 := moving_shift_inverse b p l m hl
  have hm : M*L=epsS b p :=
    moving_shift_factor b p m l hne.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp)
  change epsL b p*M=dj (Q b) 0*Li
  calc
    _ = (epsL b p*M)*(L*Li) := by rw [hi,mul_one]
    _ = (epsL b p*(M*L))*Li := by noncomm_ring
    _ = _ := by rw [hm,moving_multiplier_left b p hQ]

/-- Dual version of ActualDonorCancellation.left_cancellation, with
the scalar receiving slot still included and the separation cleared.
It is precisely the odd coefficient consumed by movingRaw. -/
theorem moving_slot_cancellation (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (hQ : (Q b).det≠0)
    (hl : (shift (X b) l).det≠0) (h : Fin 2) :
    (rootJet p m l-rootJet p l m) •
      oddSlotJet b p (mixLeftJet b p l m) h =
      mixNum constantHom b (rootJet p m l) 0 •
        dj (R b.physical (oddIndex h)) 0+
      (dj (Q b) 0*shiftInverse b p l m)*
        donorQuotient constantHom b (rootJet p m l) h := by
  rw [moving_slot_separated b u hd href hr he p l m hne h,
    ← mul_assoc (epsL b p),
    moving_multiplier_companion b p l m hne hs hp hQ hl]

end
end Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
