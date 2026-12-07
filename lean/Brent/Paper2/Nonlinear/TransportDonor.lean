import Brent.Paper2.Nonlinear.ActualDonorCompatibility

/-! The actual complementary donor theorem is invariant under the
linear changes of the slice coordinates used by RelativeTransport.
The new reference must be invertible, but no commutator hypothesis
on a transported slice is required. -/
namespace Brent.Paper2.Nonlinear.Receiving.TransportDonor
open PhysicalSource
open GraphReflection (GraphOpen)
open DonorCompatibility (commute_smul commute_inverse commute_zero)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def moved (s : Source K) (v : Input K) (C : Matrix (Fin 8) (Fin 8) K)
    (i : Fin 8) : M8 :=
  ∑ j : Fin 8,C i j • aggregate s v 1 j

theorem commute_sum (A : M8 (K:=K)) (f : Fin 8 → M8)
    (h : ∀ j, Commute A (f j)) :
    Commute A (∑ j,f j) := by
  show A*(∑ j,f j)=(∑ j,f j)*A
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => (h j).eq)

theorem old_normalized (s : Source K) (v : Input K)
    (C : Matrix (Fin 8) (Fin 8) K) (i : Fin 8) :
    moved s v C i*inv (D s.base.physical 1)=
      ∑ j : Fin 8,C i j • (aggregate s v 1 j*inv (D s.base.physical 1)) := by
  simp only [moved,Finset.sum_mul,Matrix.smul_mul]

theorem moved_old_commutes (s : Source K) (v : Input K)
    (u : GraphOpen s.base) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (C : Matrix (Fin 8) (Fin 8) K)
    (i j : Fin 8) :
    Commute (moved s v C i*inv (D s.base.physical 1))
      (moved s v C j*inv (D s.base.physical 1)) := by
  rw [old_normalized,old_normalized]
  apply commute_sum
  intro b
  apply commute_smul
  apply Commute.symm
  apply commute_sum
  intro a
  apply commute_smul
  exact (ActualDonorCompatibility.complementary_commute s v u hδ hS a b).symm

/-- Directly usable with reference index 4 and generator index 6
in RelativeCenteredPair, after the first-mode linear transport. -/
theorem moved_commutes (s : Source K) (v : Input K)
    (u : GraphOpen s.base) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (C : Matrix (Fin 8) (Fin 8) K)
    (r : Fin 8) (hr : (moved s v C r).det≠0) (i j : Fin 8) :
    Commute (moved s v C i*inv (moved s v C r))
      (moved s v C j*inv (moved s v C r)) := by
  let B := D s.base.physical 1
  let N := fun k => moved s v C k*inv B
  have hB : B*inv B=1 := DonorAlgebra.reference_right s.base.physical u.physical hδ
  have hIB : inv B*B=1 := by
    have hd := congrArg Matrix.det hB
    rw [Matrix.det_mul,Matrix.det_one] at hd
    have hbn : B.det≠0 := by
      intro hz
      rw [hz,zero_mul] at hd
      exact zero_ne_one hd
    exact inv_left B hbn
  have hNr : N r*(B*inv (moved s v C r))=1 := by
    dsimp [N]
    calc
      _ = moved s v C r*(inv B*B)*inv (moved s v C r) := by noncomm_ring
      _ = _ := by rw [hIB,mul_one,inv_right _ hr]
  have hn : (N r).det≠0 := by
    have hd := congrArg Matrix.det hNr
    rw [Matrix.det_mul,Matrix.det_one] at hd
    intro hz
    rw [hz,zero_mul] at hd
    exact zero_ne_one hd
  have hi : inv (N r)=B*inv (moved s v C r) := inv_of_right _ _ hNr
  have he (k : Fin 8) :
      moved s v C k*inv (moved s v C r)=N k*inv (N r) := by
    rw [hi]
    dsimp [N]
    calc
      _ = moved s v C k*(inv B*B)*inv (moved s v C r) := by rw [hIB,mul_one]
      _ = _ := by noncomm_ring
  have hc (a b : Fin 8) : Commute (N a) (N b) :=
    moved_old_commutes s v u hδ hS C a b
  have hinv (a : Fin 8) : Commute (N a) (inv (N r)) :=
    commute_inverse _ _ hn (hc a r)
  rw [he i,he j]
  exact ((hc i j).mul_right (hinv i)).mul_left
    (((hinv j).symm).mul_right (Commute.refl _))

end Brent.Paper2.Nonlinear.Receiving.TransportDonor
