import Brent.Paper2.Spectral.JointProjectors
import Brent.Paper2.Spectral.GraphTransport

/-! Transport the marked simultaneous eigenspace decomposition without
choosing a moving eigenbasis. The intertwiner is the sum of the products
of the moving and constant projectors. Its reduction is the identity.
The final lemma transports an arbitrary invariant graph, not merely a
graph on which the marked operator acts by a scalar. -/
namespace Brent.Paper2.Spectral.ProjectorTransport
open scoped BigOperators

section Ring
variable {A L : Type*} [Ring A] [Fintype L] [DecidableEq L]

def transport (p q : L → A) : A := ∑ i, p i * q i

theorem left_projector (p q : L → A)
    (hp : ∀ i j, p i * p j = if i = j then p i else 0) (j : L) :
    p j * transport p q = p j * q j := by
  classical
  rw [transport, Finset.mul_sum]
  calc
    _ = ∑ i : L, if j = i then p j * q i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc, hp j i]
      split <;> simp
    _ = _ := by simp [eq_comm]

theorem right_projector (p q : L → A)
    (hq : ∀ i j, q i * q j = if i = j then q i else 0) (j : L) :
    transport p q * q j = p j * q j := by
  classical
  rw [transport, Finset.sum_mul]
  calc
    _ = ∑ i : L, if i = j then p i * q i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc, hq i j]
      split <;> simp
    _ = _ := by simp

theorem intertwines (p q : L → A)
    (hp : ∀ i j, p i * p j = if i = j then p i else 0)
    (hq : ∀ i j, q i * q j = if i = j then q i else 0) (j : L) :
    p j * transport p q = transport p q * q j := by
  rw [left_projector p q hp, right_projector p q hq]

theorem transport_self (q : L → A)
    (hq : ∀ i, q i * q i = q i) (hc : ∑ i, q i = 1) :
    transport q q = 1 := by
  unfold transport
  simp_rw [hq]
  exact hc

end Ring

section Matrix
variable {R L I : Type*} [CommRing R] [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I]

abbrev Mat (I R : Type*) := Matrix I I R

/-- On the marked decomposition the moving eigenvalues are used on
both sides. No equality between moving and marked eigenvalues is needed. -/
theorem operator_intertwines (p q : L → Mat I R) (S S₀ : Mat I R)
    (lam : L → R)
    (hp : ∀ i, S * p i = lam i • p i)
    (hq : ∀ i, q i * S₀ = lam i • q i) :
    S * transport p q = transport p q * S₀ := by
  rw [transport, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, hp i, mul_assoc, hq i,
    Matrix.smul_mul, Matrix.mul_smul]

/-- The constant projector decomposition supports any chosen formal
eigenvalues, by weighting its constant projectors. -/
def weighted (q : L → Mat I R) (lam : L → R) : Mat I R :=
  ∑ i, lam i • q i

theorem weighted_right (q : L → Mat I R) (lam : L → R)
    (hq : ∀ i j, q i * q j = if i = j then q i else 0) (j : L) :
    q j * weighted q lam = lam j • q j := by
  classical
  rw [weighted, Finset.mul_sum]
  calc
    _ = ∑ i : L, if j = i then lam i • q j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mul_smul, hq j i]
      split <;> simp
    _ = _ := by simp [eq_comm]

theorem moving_operator (p q : L → Mat I R) (S : Mat I R)
    (lam : L → R)
    (hp : ∀ i, S * p i = lam i • p i)
    (hq : ∀ i j, q i * q j = if i = j then q i else 0) :
    S * transport p q = transport p q * weighted q lam :=
  operator_intertwines p q S (weighted q lam) lam hp (weighted_right q lam hq)

end Matrix

section Formal
open MvPowerSeries
variable {K σ I L : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L]

abbrev PS (σ K : Type*) := MvPowerSeries σ K

noncomputable def constMatrix (q : Mat I K) : Mat I (PS σ K) :=
  q.map MvPowerSeries.C

theorem constMatrix_mark (q : Mat I K) :
    (constMatrix (σ:=σ) q).map constantCoeff = q := by
  ext i j
  simp [constMatrix]

theorem reduction (p : L → Mat I (PS σ K)) (q : L → Mat I K)
    (hp : ∀ i, (p i).map constantCoeff = q i)
    (hq : ∀ i, q i * q i = q i) (hc : ∑ i, q i = 1) :
    (transport p (fun i => constMatrix (σ:=σ) (q i))).map constantCoeff = 1 := by
  have ht (i : L) :
      (p i * constMatrix (σ:=σ) (q i)).map constantCoeff = q i * q i := by
    rw [Matrix.map_mul, hp i, constMatrix_mark]
  calc
    _ = ∑ i : L, q i * q i := by
      ext a b
      simp only [transport, Matrix.map_apply, Matrix.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun m : Mat I K => m a b) (ht i)
    _ = 1 := transport_self q hq hc

theorem transport_unit (p : L → Mat I (PS σ K)) (q : L → Mat I K)
    (hp : ∀ i, (p i).map constantCoeff = q i)
    (hq : ∀ i, q i * q i = q i) (hc : ∑ i, q i = 1) :
    IsUnit (transport p (fun i => constMatrix (σ:=σ) (q i))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det, RingHom.mapMatrix_apply, reduction p q hp hq hc,
    Matrix.det_one]
  exact isUnit_one

end Formal

section Graph
open GraphTransport
variable {A : Type*} [Ring A]

/-- An intertwiner transports any graph invariant under the source
operator. In particular one can use graphs inside each marked joint
eigenspace and vary them before transport. -/
theorem move_invariant (S S₀ W : B (A:=A)) (t : A) (u : Aˣ)
    (hu : top W t = (u : A))
    (hW : S * W = W * S₀)
    (ht : invariant S₀ t) :
    invariant S (transform W t u) := by
  let T := transform W t u
  let d := top S₀ t
  have hc : W * col t = col T * diag (u : A) (u : A) :=
    transform_col W t u hu
  have ht' : S₀ * col t = col t * diag d d :=
    (inv_iff_col S₀ t).mp ht
  have h : S * (col T * diag (u : A) (u : A)) =
      (col T * diag (u : A) (u : A)) * diag d d := by
    rw [← hc, ← mul_assoc, hW, mul_assoc, ht', ← mul_assoc]
  rw [← mul_assoc, frame_col S T, col_diag] at h
  have h₀ := congrArg (fun M : B (A:=A) => M 0 0) h
  have h₁ := congrArg (fun M : B (A:=A) => M 1 0) h
  simp [diag, block_mul, block] at h₀ h₁
  change bottom S T = T * top S T
  have hh : bottom S T * (u : A) = (T * top S T) * (u : A) := by
    rw [mul_assoc, h₀, ← mul_assoc]
    exact h₁
  have he := congrArg (fun x : A => x * (↑u⁻¹ : A)) hh
  simpa [mul_assoc] using he

theorem move_joint_graph (S J S₀ J₀ W : B (A:=A)) (t : A) (u : Aˣ)
    (hu : top W t = (u : A))
    (hs : S * W = W * S₀) (hj : J * W = W * J₀)
    (hS : invariant S₀ t) (hJ : invariant J₀ t) :
    invariant S (transform W t u) ∧ invariant J (transform W t u) :=
  ⟨move_invariant S S₀ W t u hu hs hS,
    move_invariant J J₀ W t u hu hj hJ⟩

end Graph
end Brent.Paper2.Spectral.ProjectorTransport
