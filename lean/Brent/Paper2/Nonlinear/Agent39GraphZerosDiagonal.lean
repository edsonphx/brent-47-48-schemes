import Brent.Paper2.Nonlinear.Agent36GraphClosureOddJet
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryClearing

/-! Exact constant graph-diagonal compatibility in the actual physical
receiver.  Unlike the donor-normalized baseline, the graph shift
matrices commute without a normalizing reference: their two parity
blocks have identical diagonal weights. This supplies the physical
constant diagonal equations, not the entire graph coefficient kernel. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
open PhysicalSource
open FirstJetPath (diagonalInput receiving_diagonal)
open DonorCompatibility (commute_smul commute_inverse)
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open ActualNumerators (oddIndex oddAffine affine)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shift_commutes (b : GraphBase K) (h k : Fin 4) :
    Commute (OriginalTotal.shiftFromPhysical b.physical h)
      (OriginalTotal.shiftFromPhysical b.physical k) := by
  show OriginalTotal.shiftFromPhysical b.physical h *
      OriginalTotal.shiftFromPhysical b.physical k =
    OriginalTotal.shiftFromPhysical b.physical k *
      OriginalTotal.shiftFromPhysical b.physical h
  ext i j
  fin_cases h <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [OriginalTotal.shiftFromPhysical, graded, diag,
      ActualDonorCompatibility.E_flip, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.ofNat] <;> ring

theorem commute_mix_right (A : M8 (K:=K)) (M : M2 (K:=K))
    (f : Fin 4 → M8 (K:=K)) (h : Fin 4)
    (hf : ∀ k, Commute A (f k)) :
    Commute A (mix2 M f h) := by
  simp only [mix2, Fin.sum_univ_two]
  exact (commute_smul A _ _ (hf _)).add_right
    (commute_smul A _ _ (hf _))

theorem physical_shift_commutes (b : GraphBase K) (h k : Fin 4) :
    Commute (shiftInPhysical b (gauge b) h)
      (shiftInPhysical b (gauge b) k) := by
  simp only [shiftInPhysical, cache_eq]
  apply commute_mix_right
  intro j
  apply Commute.symm
  apply commute_mix_right
  intro i
  exact shift_commutes b j i

/-- Identify the graph-diagonal point with the original physical
shift, using the actual reflection and the exact odd denominator. -/
theorem diagonal_eq_shift (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0) (h : Fin 4) :
    receiving (EtaArchive.actualSource b) (diagonalInput b) h =
      shiftInPhysical b (gauge b) h := by
  rw [receiving_diagonal b u hQ,
    ← ActualDonorCompatibility.shift_difference b u h]
  abel

def slice (b : GraphBase K) (h : Fin 4) : M8 :=
  receiving (EtaArchive.actualSource b) (diagonalInput b) h

theorem diagonal_commutes (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0)
    (h k : Fin 4) : Commute (slice b h) (slice b k) := by
  unfold slice
  rw [diagonal_eq_shift b u hQ h, diagonal_eq_shift b u hQ k]
  exact physical_shift_commutes b h k

def pencil (b : GraphBase K) (x : K) : M8 :=
  slice b 0+x • slice b 1

theorem slice_pencil_commutes (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0)
    (h : Fin 4) (x : K) : Commute (slice b h) (pencil b x) :=
  (diagonal_commutes b u hQ h 0).add_right
    (commute_smul _ _ x (diagonal_commutes b u hQ h 1))

theorem pencils_commute (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0)
    (x y : K) : Commute (pencil b x) (pencil b y) := by
  apply Commute.symm
  unfold pencil
  change Commute (pencil b y) (slice b 0+x • slice b 1)
  exact (slice_pencil_commutes b u hQ 0 y).symm.add_right
    (commute_smul _ _ x (slice_pencil_commutes b u hQ 1 y).symm)

theorem diagonal_cross (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0)
    (x y : K) (hx : (pencil b x).det≠0) (h : Fin 4) :
    CommutatorIdentities.cross (pencil b y) (inv (pencil b x)) (slice b h)=0 := by
  have h1 := commute_inverse _ _ hx (pencils_commute b u hQ y x)
  have h2 := commute_inverse _ _ hx (slice_pencil_commutes b u hQ h x)
  have h3 := (slice_pencil_commutes b u hQ h y).symm
  unfold CommutatorIdentities.cross
  rw [sub_eq_zero]
  calc
    _ = inv (pencil b x)*(pencil b y*slice b h) := by
      rw [h1.eq]; noncomm_ring
    _ = inv (pencil b x)*(slice b h*pencil b y) := by rw [h3.eq]
    _ = _ := by rw [← mul_assoc, ← h2.eq]

theorem diagonal_odd (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0)
    (x : K) (hx : (pencil b x).det≠0) :
    CommutatorIdentities.odd (slice b 2) (slice b 3) (inv (pencil b x))=0 := by
  have h2 := commute_inverse _ _ hx (slice_pencil_commutes b u hQ 2 x)
  have h3 := commute_inverse _ _ hx (slice_pencil_commutes b u hQ 3 x)
  have h23 := diagonal_commutes b u hQ 2 3
  unfold CommutatorIdentities.odd
  rw [sub_eq_zero]
  calc
    _ = inv (pencil b x)*(slice b 2*slice b 3) := by
      rw [h2.eq]; noncomm_ring
    _ = inv (pencil b x)*(slice b 3*slice b 2) := by rw [h23.eq]
    _ = _ := by rw [← mul_assoc, ← h3.eq]

end
end Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
