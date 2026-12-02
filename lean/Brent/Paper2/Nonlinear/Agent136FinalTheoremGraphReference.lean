import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateCompatibility
import Brent.Paper2.Nonlinear.Agent65CyclicClosure

/-! Agent 100: exact reference descent on the physical graph plane.
C161/C192 transport supplies commutation with the moved donor as
reference. The marked receiver uses its own slice 1 as reference.
The change of reference below is an algebraic identity; it does not
identify the u=0 plane with the independent marked ruling variable.
-/
namespace Brent.Paper2.Nonlinear.Agent136FinalTheorem
open Residual Receiving
open PhysicalSource GraphReflection
open Receiving.Agent70GraphAxisCertificate
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]
local notation "Mat" => Matrix (Fin 8) (Fin 8) K

/-- Change from a common right reference to a member of the same
commuting family. In particular the second reference need not
commute with the first as an unnormalized matrix. -/
theorem rebase (A : Fin 4 → Mat) (D : Mat) (hd : D.det ≠ 0)
    (hr : (A 1).det ≠ 0)
    (hc : ∀ i j, Commute (A i * inv D) (A j * inv D))
    (i j : Fin 4) : Commute (A i * inv (A 1)) (A j * inv (A 1)) := by
  let T := A 1 * inv D
  let U := D * inv (A 1)
  have hTU : T * U = 1 := by
    dsimp [T,U]
    calc
      _ = A 1 * (inv D * D) * inv (A 1) := by noncomm_ring
      _ = 1 := by rw [inv_left _ hd,mul_one,inv_right _ hr]
  have hUT : U * T = 1 := by
    dsimp [T,U]
    calc
      _ = D * (inv (A 1) * A 1) * inv D := by noncomm_ring
      _ = 1 := by rw [inv_left _ hr,mul_one,inv_right _ hd]
  have hT : T.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hTU
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hU : inv T = U := by
    apply inv_of_right
    exact hTU
  have hcomm (k : Fin 4) : Commute U (A k * inv D) := by
    rw [← hU]
    exact Agent65CyclicClosure.inverse_commutes T _ hT (hc 1 k)
  have hbind (k : Fin 4) : A k * inv (A 1) = (A k * inv D) * U := by
    dsimp [U]
    calc
      _ = A k * (inv D * D) * inv (A 1) := by rw [inv_left _ hd,mul_one]
      _ = _ := by noncomm_ring
  rw [hbind i,hbind j]
  show ((A i * inv D) * U) * ((A j * inv D) * U) =
    ((A j * inv D) * U) * ((A i * inv D) * U)
  calc
    _ = (A i * inv D) * (U * (A j * inv D)) * U := by noncomm_ring
    _ = (A i * inv D) * ((A j * inv D) * U) * U := by rw [(hcomm j).eq]
    _ = ((A i * inv D) * (A j * inv D)) * (U * U) := by noncomm_ring
    _ = ((A j * inv D) * (A i * inv D)) * (U * U) := by rw [(hc i j).eq]
    _ = (A j * inv D) * ((A i * inv D) * U) * U := by noncomm_ring
    _ = (A j * inv D) * (U * (A i * inv D)) * U := by rw [(hcomm i).eq]
    _ = _ := by noncomm_ring

/-- The graph-plane receiving family is compatible in the original
receiver normalization (not merely relative to the moved donor).
The donor reference unit is recovered from the existing physical
donor certificate. -/
theorem graph_plane_receiver_compatible [CharZero K]
    (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det ≠ 0)
    (hu : planeD b a t ≠ 0) (ht : planeDt b a t ≠ 0)
    (hl : planeLg b a t ≠ 0) (hp : planePhi b a t = 0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical ≠ 0)
    (hr : (receiving (EtaArchive.actualSource b) (planeInput b a t) 1).det ≠ 0)
    (i j : Fin 4) :
    Commute
      (receiving (EtaArchive.actualSource b) (planeInput b a t) i *
        inv (receiving (EtaArchive.actualSource b) (planeInput b a t) 1))
      (receiving (EtaArchive.actualSource b) (planeInput b a t) j *
        inv (receiving (EtaArchive.actualSource b) (planeInput b a t) 1)) := by
  apply rebase _ (D (movedBase b a t).physical 1)
    (CubicBalance.donorRefUnit (movedBase b a t) hg.physical hd) hr
  intro k l
  exact graph_plane_compatible b u a t hQ hu ht hl hp hg hd k l

/-- Exact unnormalized triple identity on the physical graph plane.
The trailing inverse in the commutator is cancelled by the true
receiving reference, not by the donor reference. -/
theorem graph_plane_receiver_triple [CharZero K]
    (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det ≠ 0)
    (hu : planeD b a t ≠ 0) (ht : planeDt b a t ≠ 0)
    (hl : planeLg b a t ≠ 0) (hp : planePhi b a t = 0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical ≠ 0)
    (hr : (receiving (EtaArchive.actualSource b) (planeInput b a t) 1).det ≠ 0)
    (i j : Fin 4) :
    let R := receiving (EtaArchive.actualSource b) (planeInput b a t)
    R i * inv (R 1) * R j = R j * inv (R 1) * R i := by
  dsimp only
  let R := receiving (EtaArchive.actualSource b) (planeInput b a t)
  have hc : Commute (R i * inv (R 1)) (R j * inv (R 1)) :=
    graph_plane_receiver_compatible b u a t hQ hu ht hl hp hg hd hr i j
  have he := congrArg (fun X : Mat => X * R 1) hc.eq
  change ((R i * inv (R 1)) * (R j * inv (R 1))) * R 1 =
    ((R j * inv (R 1)) * (R i * inv (R 1))) * R 1 at he
  simpa only [mul_assoc,inv_left _ hr,mul_one] using he

/-- Polynomial/cofactor version of the same physical identity,
without ordered-root normalization or a modular vanishing claim. -/
theorem graph_plane_receiver_cofactor [CharZero K]
    (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det ≠ 0)
    (hu : planeD b a t ≠ 0) (ht : planeDt b a t ≠ 0)
    (hl : planeLg b a t ≠ 0) (hp : planePhi b a t = 0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical ≠ 0)
    (hr : (receiving (EtaArchive.actualSource b) (planeInput b a t) 1).det ≠ 0)
    (i j : Fin 4) :
    let R := receiving (EtaArchive.actualSource b) (planeInput b a t)
    R i * (R 1).adjugate * R j - R j * (R 1).adjugate * R i = 0 := by
  dsimp only
  let R := receiving (EtaArchive.actualSource b) (planeInput b a t)
  have ha : (R 1).adjugate = (R 1).det • inv (R 1) := by
    calc
      _ = ((R 1).adjugate * R 1) * inv (R 1) := by
        rw [mul_assoc,inv_right _ hr,mul_one]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  change R i * (R 1).adjugate * R j - R j * (R 1).adjugate * R i = 0
  rw [ha,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    graph_plane_receiver_triple b u a t hQ hu ht hl hp hg hd hr i j,sub_self]

end
end Brent.Paper2.Nonlinear.Agent136FinalTheorem
