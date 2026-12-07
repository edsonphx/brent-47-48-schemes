import Brent.Paper2.Spectral.MovingGraphChart

/-! Nine-group specialization of the moving chart. The dimension
and choice of sixteen source coordinates now follow from the actual
marked rational certificates. The remaining input is the varying
projector family, to be constructed from the two quadric parameters. -/
namespace Brent.Paper2.Spectral.ActualMovingGraph
open scoped BigOperators
open MvPowerSeries GraphTransport JointProjectors
open IntertwinerFormalCoordinates
open BlockCoefficientMap (BM map)
open InvariantProjectors (markedP marked_projectors)
open MarkedJointOperators (lambdaSq muSq)
open MarkedGraphSplit (upper lower)

variable {K σ : Type*} [Field K] [CharZero K] [Algebra Rat K]

abbrev PS (σ K : Type*) := R σ K
abbrev M8 (K : Type*) := Matrix (Fin 8) (Fin 8) K

def q (g : Fin 9) (e l m : K) := markedP g e l m
def t (g : Fin 9) (e : K) := ActualGraphAnchor.T g e

abbrev A (g : Fin 9) (e l m : K) := upper (q g e l m) (t g e)
abbrev D (g : Fin 9) (e l m : K) := lower (q g e l m) (t g e)

noncomputable def basis (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (lambdaSq g))
    (hm : m*m=algebraMap Rat K (muSq g)) :
    Module.Basis (Fin 16) K (E (A g e l m) (D g e l m)) :=
  actualBasis g e l m he hl hm

theorem chart (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (lambdaSq g))
    (hm : m*m=algebraMap Rat K (muSq g))
    (p : Label → BM (Fin 8) (PS σ K))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (hmark : ∀ i, map constantCoeff (p i)=q g e l m i) :
    ∃ T : M8 (PS σ K), ∃ Q : BM (Fin 8) (PS σ K),
      ∃ u : (M8 (PS σ K))ˣ,
      T.map constantCoeff=t g e ∧
      (∀ i, invariant (p i) T) ∧
      top Q T=(↑u⁻¹ : M8 (PS σ K)) ∧
      (∀ i, recover (A g e l m) (D g e l m)
        (basis g e l m he hl hm) (transform Q T u⁻¹) i=X (Sum.inr i)) := by
  obtain ⟨ho,hc,hi⟩ := marked_projectors g e l m he hl hm
  exact MovingGraphChart.exists_chart (q g e l m) (t g e) p hp hmark
    ho hc hi (basis g e l m he hl hm)

section RecoverOperators
variable {R₀ : Type*} [CommRing R₀]
abbrev N := M8 R₀
abbrev B8 := BM (Fin 8) R₀

theorem invariant_smul (r : R₀) (P : B8 (R₀:=R₀)) (T : N (R₀:=R₀))
    (h : invariant P T) : invariant (r • P) T := by
  unfold invariant top bottom at *
  simp only [Matrix.smul_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_add]
  rw [h]

theorem invariant_sum {ι : Type*} (s : Finset ι)
    (p : ι → B8 (R₀:=R₀)) (T : N (R₀:=R₀))
    (h : ∀ i ∈ s, invariant (p i) T) :
    invariant (∑ i ∈ s, p i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invariant,top,bottom]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply InvariantProjectors.invariant_add
    · exact h i (Finset.mem_insert_self i s)
    · apply ih
      intro j hj
      exact h j (Finset.mem_insert_of_mem hj)

/-- Recover invariance under both actual operators from the four
projectors. Completeness and the eigenvalue equations are enough;
no separate graph equation is required. -/
theorem invariant_operator (p : Label → B8 (R₀:=R₀))
    (P : B8 (R₀:=R₀)) (lam : Label → R₀)
    (hc : ∑ i, p i=1)
    (he : ∀ i, P*p i=lam i • p i)
    (T : N (R₀:=R₀)) (ht : ∀ i, invariant (p i) T) :
    invariant P T := by
  have h : P=∑ i, lam i • p i := by
    calc
      P = P*(∑ i, p i) := by rw [hc,mul_one]
      _ = _ := by rw [Finset.mul_sum]; simp_rw [he]
  rw [h]
  apply invariant_sum
  intro i _
  exact invariant_smul _ _ _ (ht i)

end RecoverOperators

/-- The same constructed graph satisfies both varying operator
equations and retains all sixteen independent coordinates. -/
theorem operator_chart (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (lambdaSq g))
    (hm : m*m=algebraMap Rat K (muSq g))
    (p : Label → BM (Fin 8) (PS σ K))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (hc : ∑ i, p i=1)
    (hmark : ∀ i, map constantCoeff (p i)=q g e l m i)
    (S J : BM (Fin 8) (PS σ K))
    (lam mu : Label → PS σ K)
    (hs : ∀ i, S*p i=lam i • p i)
    (hj : ∀ i, J*p i=mu i • p i) :
    ∃ T : M8 (PS σ K), ∃ Q : BM (Fin 8) (PS σ K),
      ∃ u : (M8 (PS σ K))ˣ,
      T.map constantCoeff=t g e ∧
      invariant S T ∧ invariant J T ∧
      top Q T=(↑u⁻¹ : M8 (PS σ K)) ∧
      (∀ i, recover (A g e l m) (D g e l m)
        (basis g e l m he hl hm) (transform Q T u⁻¹) i=X (Sum.inr i)) := by
  obtain ⟨T,Q,u,hT,hi,hu,hr⟩ := chart g e l m he hl hm p hp hmark
  exact ⟨T,Q,u,hT,invariant_operator p S lam hc hs T hi,
    invariant_operator p J mu hc hj T hi,hu,hr⟩

end Brent.Paper2.Spectral.ActualMovingGraph
