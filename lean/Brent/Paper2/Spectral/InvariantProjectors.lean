import Brent.Paper2.Spectral.MarkedJointOperators
import Brent.Paper2.Spectral.JointGraphCoordinates

/-! Invariance is closed under the polynomial projector operations.
The construction uses the actual marked graph and is independent
of any choice of basis in its joint eigenspaces. -/
namespace Brent.Paper2.Spectral.InvariantProjectors
open GraphTransport JointProjectors
open scoped BigOperators

section Ring
variable {A : Type*} [Ring A]

theorem invariant_one (t : A) : invariant (1 : B (A:=A)) t := by
  rw [← block_one]
  simp [invariant,top,bottom,block]

theorem invariant_add (P Q : B (A:=A)) (t : A)
    (hp : invariant P t) (hq : invariant Q t) :
    invariant (P+Q) t := by
  change bottom P t=t*top P t at hp
  change bottom Q t=t*top Q t at hq
  unfold invariant bottom top at *
  simp only [Matrix.add_apply,add_mul,mul_add]
  calc
    _ = (P 1 0+P 1 1*t)+(Q 1 0+Q 1 1*t) := by abel
    _ = _ := by rw [hp,hq]; noncomm_ring

theorem invariant_neg (P : B (A:=A)) (t : A)
    (hp : invariant P t) : invariant (-P) t := by
  unfold invariant bottom top at *
  simp only [Matrix.neg_apply,neg_mul,mul_neg,← neg_add]
  rw [hp]

theorem invariant_sub (P Q : B (A:=A)) (t : A)
    (hp : invariant P t) (hq : invariant Q t) :
    invariant (P-Q) t := by
  rw [sub_eq_add_neg]
  exact invariant_add P (-Q) t hp (invariant_neg Q t hq)

theorem invariant_mul (P Q : B (A:=A)) (t : A)
    (hp : invariant P t) (hq : invariant Q t) :
    invariant (P*Q) t := by
  have hq' := (inv_iff_col Q t).mp hq
  have hp' := (inv_iff_col P t).mp hp
  have hh : (P*Q)*col t=col t*diag (top P t*top Q t) (top P t*top Q t) := by
    rw [mul_assoc,hq',← mul_assoc,hp',mul_assoc]
    simp [diag,block_mul]
  rw [frame_col,col_diag] at hh
  have ht := congrArg (fun m : B (A:=A) => m 0 0) hh
  have hb := congrArg (fun m : B (A:=A) => m 1 0) hh
  simp [block] at ht hb
  change bottom (P*Q) t=t*top (P*Q) t
  rw [ht]
  exact hb

theorem invariant_scalar (a t : A) (h : Commute a t) :
    invariant (diag a a) t := by
  simpa [invariant,top,bottom,diag,block] using h.eq

theorem invariant_side (P : B (A:=A)) (t : A)
    (hp : invariant P t) (i : Bool) : invariant (side P i) t := by
  cases i
  · simpa [side] using invariant_sub 1 P t (invariant_one t) hp
  · simpa [side] using hp

theorem invariant_joint (P Q : B (A:=A)) (t : A)
    (hp : invariant P t) (hq : invariant Q t) (l : Label) :
    invariant (JointProjectors.P P Q l) t :=
  invariant_mul _ _ t (invariant_side P t hp l.1)
    (invariant_side Q t hq l.2)

end Ring

section Field
variable {K : Type*} [Field K] [CharZero K] [Algebra Rat K]
open MarkedJointOperators
abbrev M := ActualGraphAnchor.MK K
abbrev B8 := B (A:=M (K:=K))

def scalar (x : K) : B8 (K:=K) :=
  diag (x • (1 : M (K:=K))) (x • (1 : M (K:=K)))

theorem scalar_mul (x y : K) :
    scalar x*scalar y=scalar (x*y) := by
  simp [scalar,diag,block_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem scalar_one : scalar (1 : K)=1 := by
  simp [scalar,diag,block_one]

theorem scalar_add (x y : K) : scalar (x+y)=scalar x+scalar y := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [scalar,diag,block,add_smul]

theorem scalar_commutes (x : K) (P : B8 (K:=K)) : Commute (scalar x) P := by
  show scalar x*P=P*scalar x
  rw [← block_eta P]
  simp [scalar,diag,block_mul,Matrix.smul_mul,Matrix.mul_smul]

def normalizedS (g : Fin 9) (e l : K) : B8 (K:=K) := scalar l⁻¹*S g e
def normalizedJ (g : Fin 9) (e m : K) : B8 (K:=K) := scalar m⁻¹*J g e

theorem norm_square (P : B8 (K:=K)) (l : K) (hl : l≠0)
    (hp : P*P=scalar (l*l)) :
    (scalar l⁻¹*P)*(scalar l⁻¹*P)=1 := by
  calc
    _ = (scalar l⁻¹)*(P*scalar l⁻¹)*P := by noncomm_ring
    _ = (scalar l⁻¹*scalar l⁻¹)*(P*P) := by
      rw [← (scalar_commutes l⁻¹ P).eq]
      noncomm_ring
    _ = scalar ((l⁻¹*l⁻¹)*(l*l)) := by rw [hp,scalar_mul,scalar_mul]
    _ = 1 := by
      have h : (l⁻¹*l⁻¹)*(l*l)=1 := by field_simp
      rw [h,scalar_one]

theorem norm_commute (P Q : B8 (K:=K)) (l m : K)
    (h : Commute P Q) : Commute (scalar l*P) (scalar m*Q) := by
  show (scalar l*P)*(scalar m*Q)=(scalar m*Q)*(scalar l*P)
  calc
    _ = scalar l*(P*scalar m)*Q := by noncomm_ring
    _ = (scalar l*scalar m)*(P*Q) := by
      rw [← (scalar_commutes m P).eq]
      noncomm_ring
    _ = (scalar m*scalar l)*(Q*P) := by
      rw [(scalar_commutes l (scalar m)).eq,h.eq]
    _ = scalar m*(Q*scalar l)*P := by
      rw [← (scalar_commutes l Q).eq]
      noncomm_ring
    _ = _ := by noncomm_ring

def markedP (g : Fin 9) (e l m : K) (j : Label) : B8 (K:=K) :=
  JointProjectors.P
    (positive (scalar (1/2 : K)) (normalizedS g e l))
    (positive (scalar (1/2 : K)) (normalizedJ g e m)) j

theorem half_add : scalar (1/2 : K)+scalar (1/2 : K)=1 := by
  rw [← scalar_add,show (1/2 : K)+1/2=1 by norm_num,scalar_one]

/-- The actual joint projectors exist and are complete, orthogonal,
and graph-preserving once the three nonzero square roots are chosen. -/
theorem marked_projectors (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (lambdaSq g))
    (hm : m*m=algebraMap Rat K (muSq g)) :
    (∀ i j, markedP g e l m i*markedP g e l m j=
      if i=j then markedP g e l m i else 0) ∧
    (∑ i, markedP g e l m i)=1 ∧
    (∀ i, invariant (markedP g e l m i) (ActualGraphAnchor.T g e)) := by
  have hl0 : l≠0 := by
    intro h
    apply lambdaSq_ne g
    apply (algebraMap Rat K).injective
    simpa [h] using hl.symm
  have hm0 : m≠0 := by
    intro h
    apply muSq_ne g
    apply (algebraMap Rat K).injective
    simpa [h] using hm.symm
  have hs : normalizedS g e l*normalizedS g e l=1 := by
    apply norm_square _ _ hl0
    rw [hl]
    exact squareS g e he
  have hj : normalizedJ g e m*normalizedJ g e m=1 := by
    apply norm_square _ _ hm0
    rw [hm]
    exact squareJ g e he
  have hc := norm_commute (S g e) (J g e) l⁻¹ m⁻¹ (commute g e he)
  let h := scalar (1/2 : K)
  let p := positive h (normalizedS g e l)
  let q := positive h (normalizedJ g e m)
  have hp : p*p=p := positive_idempotent h _ half_add (scalar_commutes _ _) hs
  have hq : q*q=q := positive_idempotent h _ half_add (scalar_commutes _ _) hj
  have hpq : Commute p q := positive_commute h _ _ (scalar_commutes _ _)
    (scalar_commutes _ _) hc
  refine ⟨orthogonal p q hp hq hpq,complete p q,?_⟩
  intro i
  obtain ⟨hS,hJ⟩ := marked_invariant g e he
  have hscalar (x : K) : invariant (scalar x) (ActualGraphAnchor.T g e) := by
    apply invariant_scalar
    show (x • (1 : M (K:=K)))*ActualGraphAnchor.T g e=
      ActualGraphAnchor.T g e*(x • (1 : M (K:=K)))
    simp [Matrix.smul_mul,Matrix.mul_smul]
  apply invariant_joint
  · exact invariant_mul _ _ _ (hscalar _) (invariant_add _ _ _
      (invariant_one _) (invariant_mul _ _ _ (hscalar _) hS))
  · exact invariant_mul _ _ _ (hscalar _) (invariant_add _ _ _
      (invariant_one _) (invariant_mul _ _ _ (hscalar _) hJ))

end Field
end Brent.Paper2.Spectral.InvariantProjectors
