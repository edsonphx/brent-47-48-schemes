import Brent.Paper2.Nonlinear.OddJetClearing

/-! First-order donor cancellation on the physical moving-root chart.
The source multiplier is differentiated before eliminating the donor
denominator. No coefficient vanishing or rank hypothesis is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddJetDonor
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualOddJetTransport FirstJetPath
open OddJetClearing
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def shiftJet (b : GraphBase K) (x dx : K) : JM :=
  dj (shift (X b) x) (dx • (1 : M8))

theorem shiftJet_product (b : GraphBase K) (p l m : K)
    (hne : l ≠ m) (hs : l+m = -cg b.physical) (hp : l*m = -b.A) :
    shiftJet b l (MovingRulingRootJets.velocity p l m) *
      shiftJet b m (MovingRulingRootJets.velocity p m l) = epsS b p := by
  have h0 : shift (X b) l * shift (X b) m = Q b := by
    rw [shift_product,hs,hp,Q,cache_eq]
    simp only [neg_smul,sub_eq_add_neg]
  have h1 :
      shift (X b) l * (MovingRulingRootJets.velocity p m l • (1 : M8)) +
      (MovingRulingRootJets.velocity p l m • (1 : M8)) * shift (X b) m =
        dir b p := by
    calc
      _ = (MovingRulingRootJets.velocity p l m + MovingRulingRootJets.velocity p m l) • X b +
          (l*MovingRulingRootJets.velocity p m l+m*MovingRulingRootJets.velocity p l m) • (1 : M8) := by
        simp only [shift,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
          Matrix.one_mul,smul_add,smul_smul,add_smul]
        module
      _ = _ := by
        rw [MovingRulingRootJets.velocity_sum p l m hne,MovingRulingRootJets.velocity_product p l m hne,
          one_smul,neg_smul,dir]
        abel
  rw [shiftJet,shiftJet,dj_mul,h0,h1,epsS]

theorem shiftJet_commutes_multiplier (b : GraphBase K) (p x dx : K)
    (hQ : (Q b).det ≠ 0) :
    shiftJet b x dx * epsL b p = epsL b p * shiftJet b x dx := by
  have hXQ : Commute (X b) (Q b) := (Q_X_commute b).symm
  have hi : Commute (X b) (inv (Q b)) :=
    DonorCompatibility.commute_inverse _ _ hQ hXQ
  have hd : Commute (X b) (dir b p) := by
    show X b * dir b p = dir b p * X b
    simp only [dir,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  have h := (hi.mul_right hd).eq
  have hh : shift (X b) x * (-(inv (Q b)*dir b p)) =
      (-(inv (Q b)*dir b p))*shift (X b) x := by
    simp only [shift,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,
      Matrix.neg_mul,h]
  simp only [shiftJet,epsL,dj_mul,Matrix.mul_one,Matrix.one_mul,hh]
  rw [add_comm]

theorem row_shiftJet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (x dx : K) :
    Ljet b x dx = dj (Lrow b 1) 0 * shiftJet b x dx := by
  have h0 : Lrow b 1 * shift (X b) x = ActualAffineInverse.Lfull b x := by
    rw [ActualDonorCancellation.Lfull_affine,Lrow_X b u.physical hd]
    simp [shift,Matrix.mul_add,Matrix.mul_smul]
  rw [Ljet,MovingPfaffianAdjugate.l_jet,shiftJet,dj_mul,h0,zero_mul,add_zero,
    Matrix.mul_smul,Matrix.mul_one]

/-- Exact physical cancellation, with both root velocities and the
derivative of S inverse present. -/
theorem weighted_multiplier (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l ≠ m)
    (hs : l+m = -cg b.physical) (hp : l*m = -b.A)
    (hd : (D b.physical 1).det ≠ 0) (hQ : (Q b).det ≠ 0) :
    Ljet b l (MovingRulingRootJets.velocity p l m) * epsL b p *
      shiftJet b m (MovingRulingRootJets.velocity p m l) =
        dj (Lrow b 1) 0 * dj (Q b) 0 := by
  rw [row_shiftJet b u hd, mul_assoc (dj (Lrow b 1) 0)]
  calc
    _ = dj (Lrow b 1) 0 *
        ((shiftJet b l (MovingRulingRootJets.velocity p l m) *
          shiftJet b m (MovingRulingRootJets.velocity p m l)) * epsL b p) := by
      rw [mul_assoc (dj (Lrow b 1) 0),
        mul_assoc (shiftJet b l (MovingRulingRootJets.velocity p l m)),
        ← shiftJet_commutes_multiplier b p m (MovingRulingRootJets.velocity p m l) hQ,
        ← mul_assoc (shiftJet b l (MovingRulingRootJets.velocity p l m))]
    _ = _ := by rw [shiftJet_product b p l m hne hs hp,L_binding b p hQ]

def Vjet (b : GraphBase K) (x dx : K) (h : Fin 2) : JM :=
  dj (V b x h) (dx • E b h)

def donorJet (b : GraphBase K) (x dx : K) (h : Fin 2) : JM :=
  dj (x • Ba b h-Bc b h+qscalar b x • E b h)
    (dx • Ba b h+((2*x+cg b.physical)*dx) • E b h)

/-- The original donor numerator and its quotient agree to first
order, including the derivative of qscalar at a graph root. -/
theorem donor_factor_jet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0)
    (href : (Lrow b 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (x dx : K) (h : Fin 2) :
    shiftJet b x dx * Vjet b x dx h = donorJet b x dx h := by
  have h1 : shift (X b) x * (dx • E b h) +
      (dx • (1 : M8)) * V b x h =
        dx • Ba b h+((2*x+cg b.physical)*dx) • E b h := by
    simp only [shift,V,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,
      Matrix.one_mul,smul_add,smul_sub,smul_smul]
    module
  rw [shiftJet,Vjet,donorJet,dj_mul,donor_factor b u hd href hr he,h1]

theorem weighted_donorJet (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p l m : K) (hne : l ≠ m)
    (hs : l+m = -cg b.physical) (hp : l*m = -b.A)
    (hd : (D b.physical 1).det ≠ 0) (hQ : (Q b).det ≠ 0)
    (href : (Lrow b 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) (h : Fin 2) :
    Ljet b l (MovingRulingRootJets.velocity p l m) * epsL b p *
      donorJet b m (MovingRulingRootJets.velocity p m l) h =
        dj (Lrow b 1) 0 * dj (Q b) 0 *
          Vjet b m (MovingRulingRootJets.velocity p m l) h := by
  rw [← donor_factor_jet b u hd href hr he,
    ← mul_assoc,weighted_multiplier b u p l m hne hs hp hd hQ]

end
end Brent.Paper2.Nonlinear.Receiving.OddJetDonor
