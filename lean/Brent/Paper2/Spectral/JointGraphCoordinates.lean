import Brent.Paper2.Spectral.ProjectorTransport
import Brent.Paper2.Spectral.ActualGraphAnchor

/-! The four two-by-two graph blocks give sixteen independent
coordinates. The inverse fractional-linear chart recovers each of
them individually. The last section binds the trace-two requirement
for the four marked joint projectors to all nine rational graph
certificates. A marked eigenbasis is still needed to identify these
coordinate blocks with the actual ambient eigenspaces. -/
namespace Brent.Paper2.Spectral.JointGraphCoordinates
open scoped BigOperators
open JointProjectors GraphTransport

abbrev Index := Label × Fin 2
abbrev Param := Label × Fin 2 × Fin 2

theorem parameter_count : Fintype.card Param = 16 := by decide

section Coordinates
variable {R : Type*} [CommRing R]

abbrev M (R : Type*) := Matrix Index Index R

def pack (v : Label → Fin 2 → Fin 2 → R) : M R :=
  fun i j => if i.1 = j.1 then v i.1 i.2 j.2 else 0

def unpack (m : M R) : Label → Fin 2 → Fin 2 → R :=
  fun l i j => m (l,i) (l,j)

theorem unpack_pack (v : Label → Fin 2 → Fin 2 → R) :
    unpack (pack v) = v := by
  funext l i j
  simp [pack, unpack]

theorem pack_injective : Function.Injective (pack (R:=R)) := by
  intro v w h
  have he := congrArg unpack h
  simpa only [unpack_pack] using he

def eigenDiagonal (lam : Label → R) : M R :=
  Matrix.diagonal (fun i : Index => lam i.1)

theorem pack_commutes (v : Label → Fin 2 → Fin 2 → R)
    (lam : Label → R) : Commute (eigenDiagonal lam) (pack v) := by
  show eigenDiagonal lam * pack v = pack v * eigenDiagonal lam
  ext i j
  rw [eigenDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i.1 = j.1
  · simp [pack,h,mul_comm]
  · simp [pack,h]

theorem diagonal_graph (v : Label → Fin 2 → Fin 2 → R)
    (lam : Label → R) :
    invariant (diag (eigenDiagonal lam) (eigenDiagonal lam)) (pack v) := by
  simpa [invariant, top, bottom, diag, block] using (pack_commutes v lam).eq

/-- Transport the sixteen-parameter chart into an arbitrary joint
eigenframe. The two eigenvalue lists may vary with the parameters. -/
theorem moving_graph (v : Label → Fin 2 → Fin 2 → R)
    (lam mu : Label → R) (S J W : B (A:=M R)) (u : (M R)ˣ)
    (hu : top W (pack v) = (u : M R))
    (hs : S * W = W * diag (eigenDiagonal lam) (eigenDiagonal lam))
    (hj : J * W = W * diag (eigenDiagonal mu) (eigenDiagonal mu)) :
    invariant S (transform W (pack v) u) ∧
    invariant J (transform W (pack v) u) :=
  ProjectorTransport.move_joint_graph S J _ _ W (pack v) u hu hs hj
    (diagonal_graph v lam) (diagonal_graph v mu)

theorem recover_moving (v : Label → Fin 2 → Fin 2 → R)
    (W Q : B (A:=M R)) (u : (M R)ˣ)
    (hu : top W (pack v) = (u : M R)) (hQ : Q * W = 1) :
    unpack (transform Q (transform W (pack v) u) u⁻¹) = v := by
  rw [inverse_chart_recover W Q (pack v) u hu hQ, unpack_pack]

end Coordinates

section Formal
open MvPowerSeries
variable {K σ : Type*} [Field K]

abbrev PS (σ K : Type*) := MvPowerSeries (σ ⊕ Param) K

noncomputable def centered (v : Label → Fin 2 → Fin 2 → K) :
    Label → Fin 2 → Fin 2 → PS σ K :=
  fun l i j => MvPowerSeries.C (v l i j) + X (Sum.inr (l,i,j))

theorem centered_mark (v : Label → Fin 2 → Fin 2 → K) (l : Label)
    (i j : Fin 2) :
    constantCoeff (centered (σ:=σ) v l i j) = v l i j := by
  simp [centered]

theorem centered_coordinate (v : Label → Fin 2 → Fin 2 → K) (l : Label)
    (i j : Fin 2) :
    unpack (pack (centered (σ:=σ) v)) l i j -
      MvPowerSeries.C (v l i j) = X (Sum.inr (l,i,j)) := by
  rw [unpack_pack]
  simp [centered]

theorem recover_formal_coordinate (v : Label → Fin 2 → Fin 2 → K)
    (W Q : B (A:=M (PS σ K))) (u : (M (PS σ K))ˣ)
    (hu : top W (pack (centered (σ:=σ) v)) = (u : M (PS σ K)))
    (hQ : Q * W = 1) (l : Label) (i j : Fin 2) :
    unpack (transform Q (transform W (pack (centered (σ:=σ) v)) u) u⁻¹)
        l i j - MvPowerSeries.C (v l i j) = X (Sum.inr (l,i,j)) := by
  rw [recover_moving _ W Q u hu hQ]
  simp [centered]

end Formal

section Trace
variable {K : Type*} [Field K] [CharZero K]
abbrev M8 := Matrix (Fin 8) (Fin 8) K

def sign (b : Bool) : K := if b then 1 else -1

def halfProjector (S : M8 (K:=K)) (b : Bool) : M8 (K:=K) :=
  (1 / 2 : K) • ((1 : M8 (K:=K)) + sign b • S)

/-- The trace test is independent of the chosen square-root signs.
For normalized commuting involutions this is the trace of each
joint idempotent. -/
theorem trace_two (S J : M8 (K:=K))
    (hS : S.trace = 0) (hJ : J.trace = 0) (hSJ : (S * J).trace = 0)
    (i j : Bool) :
    (halfProjector S i * halfProjector J j).trace = 2 := by
  have hI : (1 : M8 (K:=K)).trace = 8 := by
    simp [Matrix.trace]
  simp only [halfProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, Matrix.trace_smul,
    Matrix.trace_add, hI, hS, hJ, hSJ, mul_zero, zero_add, add_zero]
  norm_num

variable [Algebra Rat K]

/-- All nine marked graph restrictions pass this joint trace test
over every characteristic-zero splitting field, with arbitrary
scalar normalization of the two restrictions. -/
theorem actual_trace_two (g : Fin 9) (e s j : K)
    (he : e * e = -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (i k : Bool) :
    (halfProjector (s • ActualGraphAnchor.graphSRestriction g e) i *
      halfProjector (j • ActualGraphAnchor.graphJRestriction g e) k).trace = 2 := by
  obtain ⟨hs,hj,hp⟩ := ActualGraphAnchor.restriction_traces g e he
  apply trace_two
  · simp [Matrix.trace_smul,hs]
  · simp [Matrix.trace_smul,hj]
  · simp [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,hp]

end Trace

end Brent.Paper2.Spectral.JointGraphCoordinates
