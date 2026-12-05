import Brent.Paper2.Nonlinear.MovingRootInverseJets
import Brent.Paper2.Nonlinear.OddJetCoefficient

/-! Entrywise derivative of the actual pole-cleared K2 numerator.
The Gram adjugate and clearing factor both move. The formula does
not assert that the physical diagonal path kills every coefficient. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingQuadraticNumeratorDerivative
open PhysicalSource ActualOddRulingDegree ActualOddJetTransport
open FirstJetPath RulingPolynomialJets
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def tripleDot (A B C a b c : M8 (K:=K)) : M8 (K:=K) :=
  A*B*c+(A*b+a*B)*C

theorem dj_triple (A B C a b c : M8 (K:=K)) :
    dj A a*dj B b*dj C c=dj (A*B*C) (tripleDot A B C a b c) := by
  rw [dj_mul,dj_mul,tripleDot]

theorem dj_sub (A B C D : M8 (K:=K)) :
    dj A B-dj C D=dj (A-C) (B-D) := by
  ext i j
  rfl

def gramDot (b : GraphBase K) (x : K) : M8 (K:=K) :=
  padj (ActualAffineInverse.Lfull b x*R b.physical 1+
    ActualDonorDivision.Lrow b 1*PhysicalReference.refR b x)

def k2Dot (b : GraphBase K) (p x : K) : M8 (K:=K) :=
  let F := ActualDonorCancellation.rulingF b p x
  let f := AffineRulingJets.slope b p
  let G := padj (ActualAffineInverse.Lfull b x*PhysicalReference.refR b x)
  let g := gramDot b x
  let Z := padj (PhysicalReference.weightedZ b)
  let H := Gslice b x
  let h := fun k : Fin 2 => ActualDonorDivision.Lrow b 1*
    R b.physical (ActualNumerators.oddIndex k)
  tripleDot (F 0) G (F 1) (f 0) g (f 1)-
    tripleDot (F 1) G (F 0) (f 1) g (f 0)+
    e b p x •
      (tripleDot (F 0) Z (H 1) (f 0) 0 (h 1)+
       tripleDot (H 0) Z (F 1) (h 0) 0 (f 1)-
       tripleDot (F 1) Z (H 0) (f 1) 0 (h 0)-
       tripleDot (H 1) Z (F 0) (h 1) 0 (f 0))+
    (-2-2*p*x) •
      (F 0*Z*H 1+H 0*Z*F 1-F 1*Z*H 0-H 1*Z*F 0)

/-- All terms of the derivative are expressed in the original
physical matrices, including the derivative of the scalar e. -/
theorem k2_jet_explicit (b : GraphBase K) (p x : K) :
    matrixJet (k2Poly b p) x 1=dj (K2 b p x) (k2Dot b p x) := by
  rw [k2_jet_expansion]
  dsimp only
  simp only [AffineRulingJets.rulingF_jet,MovingPfaffianAdjugate.gram_adjugate_jet,
    MovingPfaffianAdjugate.gs_jet,AffineRulingJets.ePoly_jet,one_smul,one_mul,
    dj_triple,dj_add,dj_sub,dj_smul]
  unfold K2 k2Dot gramDot
  rw [ActualAffineInverse.Gfull]
  congr 1 <;> module

theorem k2_derivative_explicit (b : GraphBase K) (p x : K)
    (i j : Fin 8) :
    (k2Poly b p i j).derivative.eval x=k2Dot b p x i j := by
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) (DualNumber K) =>
    (M i j).snd) (k2_jet_explicit b p x)
  simpa [matrixJet,dj] using h

/-- At either simple graph root, the moving-root derivative is
the explicit physical derivative times the actual root velocity. -/
theorem moving_k2_entry (b : GraphBase K) (p l m : K) (i j : Fin 8) :
    (matrixJet (k2Poly b p) l (MovingRulingRootJets.velocity p l m) i j).snd=
      MovingRulingRootJets.velocity p l m*k2Dot b p l i j := by
  rw [matrixJet_entry]
  simp [polyJet,k2_derivative_explicit]

theorem moving_k2_zero_iff (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hn : p*cg b.physical+b.A*p^2-1≠0) :
    matrixJet (k2Poly b p) l (MovingRulingRootJets.velocity p l m)=0 ↔
      K2 b p l=0 ∧ k2Dot b p l=0 := by
  have hv := MovingRulingRootJets.velocity_nonzero b p l m hne hs hp hn
  constructor
  · intro h
    constructor
    · ext i j
      have he := congrArg (fun M : Matrix (Fin 8) (Fin 8) (DualNumber K) =>
        (M i j).fst) h
      simpa [k2_jet_value] using he
    · ext i j
      have he := congrArg (fun M : Matrix (Fin 8) (Fin 8) (DualNumber K) =>
        (M i j).snd) h
      rw [moving_k2_entry] at he
      exact (mul_eq_zero.mp (show MovingRulingRootJets.velocity p l m*k2Dot b p l i j=0 by
        simpa using he)).resolve_left hv
  · rintro ⟨h0,h1⟩
    ext i j
    apply TrivSqZeroExt.ext
    · rw [k2_jet_value,h0]
      rfl
    · rw [moving_k2_entry,h1,Matrix.zero_apply,mul_zero]
      rfl

end
end Brent.Paper2.Nonlinear.Receiving.MovingQuadraticNumeratorDerivative
