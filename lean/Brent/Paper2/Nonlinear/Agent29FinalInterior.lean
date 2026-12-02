import Brent.Paper2.Nonlinear.ActualCrossQuotient
import Brent.Paper2.Nonlinear.Agent29FinalOddRows

/-! Interior odd rows without a unit hypothesis on the normalized
even product. The original cross numerator (rather than only its
normalized bracket) permits direct cancellation-free root swap.
This works in the cubic coordinate ring and at all finite points. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent29FinalInterior
open CommutatorIdentities

section Ring
variable {S : Type*} [Ring S]

theorem swap_without_unit (H Jl Jm N M q : S)
    (hq : ∀ Z : S, Commute q Z)
    (hH : H*Jm=q)
    (hN : cross H Jl N=0) (hM : cross H Jl M=0) :
    q*odd N M Jl=(H*Jl)*odd N M Jm := by
  have hn : H*Jl*N=N*Jl*H := sub_eq_zero.mp hN
  have hm : H*Jl*M=M*Jl*H := sub_eq_zero.mp hM
  have step (B C : S) (hb : H*Jl*B=B*Jl*H) :
      (H*Jl)*(B*Jm*C)=q*(B*Jl*C) := by
    calc
      _ = (H*Jl*B)*Jm*C := by noncomm_ring
      _ = (B*Jl)*(H*Jm)*C := by rw [hb]; noncomm_ring
      _ = q*(B*Jl*C) := by rw [hH,← (hq (B*Jl)).eq]; noncomm_ring
  unfold odd
  rw [mul_sub,mul_sub,step N M hn,step M N hm]

theorem normalized_cross (H J N : S) (h : cross H J N=0) :
    Commute (H*J) (N*J) := by
  have h' := cross_normalized H J N
  rw [h,zero_mul] at h'
  exact sub_eq_zero.mp h'.symm

theorem normalized_odd_centralizes (H J N M : S)
    (hN : cross H J N=0) (hM : cross H J M=0) :
    Commute (H*J) (odd N M J*J) := by
  rw [odd_normalized]
  exact commutes_bracket _ _ _ (normalized_cross _ _ _ hN)
    (normalized_cross _ _ _ hM)

end Ring

section Matrix
variable {A : Type*} [CommRing A]
abbrev Mat8 (A : Type*) := Matrix (Fin 8) (Fin 8) A

theorem scalar_commutes (q : A) (Z : Mat8 A) :
    Commute (q • (1 : Mat8 A)) Z := by
  show (q • (1 : Mat8 A))*Z=Z*(q • (1 : Mat8 A))
  rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

/-- The trace is in the exact order of the archived row:
trace((J*A^i)*E), not trace(A^i*E). -/
theorem odd_trace (H J N M : Mat8 A) (hN : cross H J N=0) (i : Nat) :
    Matrix.trace ((J*(H*J)^i)*odd N M J)=0 := by
  rw [Matrix.trace_mul_comm]
  have ht := trace_row (H*J) (N*J) (M*J) (normalized_cross H J N hN) i
  rw [← odd_normalized] at ht
  calc
    _ = Matrix.trace (odd N M J*J*(H*J)^i) := by rw [mul_assoc]
    _ = Matrix.trace ((H*J)^i*(odd N M J*J)) := Matrix.trace_mul_comm _ _
    _ = 0 := ht

/-- All unflattened interior rows in both ordered charts. There
is no division by the affine scalar or by either normalized product. -/
theorem interior (Hl Hm Jl Jm N M : Mat8 A) (qm : A)
    (hm : Hm*Jm=qm • (1 : Mat8 A))
    (hlN : cross Hm Jl N=0) (hlM : cross Hm Jl M=0)
    (hrN : cross Hl Jm N=0) (hrM : cross Hl Jm M=0) :
    qm • odd N M Jl=(Hm*Jl)*odd N M Jm ∧
    Commute (Hm*Jl) (odd N M Jl*Jl) ∧
    Commute (Hl*Jm) (odd N M Jm*Jm) ∧
    (∀ i : Nat, Matrix.trace ((Jl*(Hm*Jl)^i)*odd N M Jl)=0) ∧
    (∀ i : Nat, Matrix.trace ((Jm*(Hl*Jm)^i)*odd N M Jm)=0) := by
  refine ⟨?_,normalized_odd_centralizes _ _ _ _ hlN hlM,
    normalized_odd_centralizes _ _ _ _ hrN hrM,?_,?_⟩
  · have h := swap_without_unit Hm Jl Jm N M (qm • (1 : Mat8 A))
      (scalar_commutes qm) hm hlN hlM
    simpa only [Matrix.smul_mul,one_mul] using h
  · intro i
    exact odd_trace Hm Jl N M hlN i
  · intro i
    exact odd_trace Hl Jm N M hrN i

end Matrix

section Physical
open PhysicalSource ActualNumerators ActualCrossReduction ActualCrossQuotient
open PhysicalReference (refR refU refS refB refJ0 refJ1)
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

/-- Actual physical interior identities in any commutative target
ring. The two cross equalities remain explicit until the cross
coefficient theorem is integrated; no rank or unit is assumed for
the affine reference products in the target ring. -/
theorem physical_interior (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (c d : A)
    (hl : ∀ h : Fin 2, cross
      (liftAffine f (evenAffine b m true) c d)
      (liftAffine f (inverseAffine b l false) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d)=0)
    (hr : ∀ h : Fin 2, cross
      (liftAffine f (evenAffine b l false) c d)
      (liftAffine f (inverseAffine b m true) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m h) c d)=0) :
    let Hl := liftAffine f (evenAffine b l false) c d
    let Hm := liftAffine f (evenAffine b m true) c d
    let Jl := liftAffine f (inverseAffine b l false) c d
    let Jm := liftAffine f (inverseAffine b m true) c d
    let N := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d
    let M := liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d
    let qm := AffineReferenceInverse.q (f (refS b m)) (f (refB b m)) d
    qm • odd N M Jl=(Hm*Jl)*odd N M Jm ∧
    Commute (Hm*Jl) (odd N M Jl*Jl) ∧
    Commute (Hl*Jm) (odd N M Jm*Jm) ∧
    (∀ i : Nat, Matrix.trace ((Jl*(Hm*Jl)^i)*odd N M Jl)=0) ∧
    (∀ i : Nat, Matrix.trace ((Jm*(Hl*Jm)^i)*odd N M Jm)=0) := by
  dsimp only
  apply interior _ _ _ _ _ _ _ _ (hl 0) (hl 1) (hr 0) (hr 1)
  have hu := reference_lift f b o.graph.physical m d
    (CubicBalance.donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refR o.gramR
  simpa [liftAffine,evenAffine,inverseAffine,Matrix.map_zero] using hu.1

end Physical
end Brent.Paper2.Nonlinear.Receiving.Agent29FinalInterior
