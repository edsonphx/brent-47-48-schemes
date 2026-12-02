import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateCompatibility
import Brent.Paper2.Nonlinear.CubicBalance
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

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
  have hcomm (k : Fin 4) : Commute U (A k * inv D) := by
    let V := A k * inv D
    have hTV : Commute T V := hc 1 k
    show U * V = V * U
    calc
      _ = U * V * (T * U) := by rw [hTU,mul_one]
      _ = U * (V * T) * U := by noncomm_ring
      _ = U * (T * V) * U := by rw [hTV.eq]
      _ = (U * T) * V * U := by noncomm_ring
      _ = _ := by rw [hUT,one_mul]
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
  rw [ha]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [graph_plane_receiver_triple b u a t hQ hu ht hl hp hg hd hr i j,sub_self]

/-- A commuting matrix commutes with the adjugate even when the
matrix being adjugated is singular. Shift the other matrix by a
scalar to obtain a unit, then use multiplicativity of adjugates. -/
theorem commute_adjugate [CharZero K] (A T : Mat)
    (h : Commute A T) : Commute A T.adjugate := by
  obtain ⟨t, ht⟩ : ∃ t : K, A.charpoly.eval t ≠ 0 := by
    by_contra! hn
    exact A.charpoly_monic.ne_zero (Polynomial.zero_of_eval_zero _ hn)
  have hscalar : Matrix.scalar (Fin 8) t = t • (1 : Mat) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hij]
  let S : Mat := t • (1 : Mat) - A
  have hS : S.det ≠ 0 := by
    rw [Matrix.eval_charpoly, hscalar] at ht
    exact ht
  have hST : S * T = T * S := by
    change (t • (1 : Mat) - A) * T = T * (t • (1 : Mat) - A)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, h.eq]
  have he := congrArg Matrix.adjugate hST
  simp only [Matrix.adjugate_mul_distrib] at he
  let U := T.adjugate
  change U * S.adjugate = S.adjugate * U at he
  have hh : S.det • (S * U) = S.det • (U * S) := by
    calc
      _ = S * U * (S.adjugate * S) := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, mul_one]
      _ = S * (U * S.adjugate) * S := by noncomm_ring
      _ = S * (S.adjugate * U) * S := by rw [he]
      _ = (S * S.adjugate) * U * S := by noncomm_ring
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.smul_mul]
  have hSU : S * U = U * S := by
    ext i j
    apply mul_left_cancel₀ hS
    exact congrFun (congrFun hh i) j
  change (t • (1 : Mat) - A) * U = U * (t • (1 : Mat) - A) at hSU
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one] at hSU
  show A * U = U * A
  calc
    _ = t • U - (t • U - A * U) := by abel
    _ = t • U - (t • U - U * A) := by rw [hSU]
    _ = _ := by abel

/-- Cofactor descent requires only the old donor reference to be a
unit. There is no receiving-reference determinant hypothesis. -/
theorem rebase_cofactor [CharZero K] (A : Fin 4 → Mat) (D : Mat)
    (hd : D.det ≠ 0)
    (hc : ∀ i j, Commute (A i * inv D) (A j * inv D))
    (i j : Fin 4) :
    A i * (A 1).adjugate * A j - A j * (A 1).adjugate * A i = 0 := by
  let X (k : Fin 4) : Mat := A k * inv D
  have hX (k : Fin 4) : X k * D = A k := by
    dsimp [X]
    rw [mul_assoc, inv_left _ hd, mul_one]
  have hT (k : Fin 4) : Commute (X k) (X 1).adjugate :=
    commute_adjugate _ _ (hc k 1)
  have hprod (k l : Fin 4) : A k * (A 1).adjugate * A l =
      D.det • (X k * (X 1).adjugate * X l * D) := by
    calc
      _ = (X k * D) * (X 1 * D).adjugate * (X l * D) := by
        rw [hX k, hX 1, hX l]
      _ = X k * (D * D.adjugate) * (X 1).adjugate * X l * D := by
        rw [Matrix.adjugate_mul_distrib]
        noncomm_ring
      _ = _ := by
        rw [Matrix.mul_adjugate]
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
  have hswap : X i * (X 1).adjugate * X j * D =
      X j * (X 1).adjugate * X i * D := by
    calc
      _ = (X 1).adjugate * (X i * X j) * D := by
        rw [(hT i).eq]
        noncomm_ring
      _ = (X 1).adjugate * (X j * X i) * D := by rw [(hc i j).eq]
      _ = _ := by rw [(hT j).eq]; noncomm_ring
  rw [hprod i j, hprod j i, hswap, sub_self]

/-- The exact graph-plane cofactor zeros hold without an additional
receiving-reference unit assumption. All hypotheses are precisely
the open conditions of the original graph-plane compatibility. -/
theorem graph_plane_receiver_cofactor_no_ref_unit [CharZero K]
    (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det ≠ 0)
    (hu : planeD b a t ≠ 0) (ht : planeDt b a t ≠ 0)
    (hl : planeLg b a t ≠ 0) (hp : planePhi b a t = 0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical ≠ 0)
    (i j : Fin 4) :
    let R := receiving (EtaArchive.actualSource b) (planeInput b a t)
    R i * (R 1).adjugate * R j - R j * (R 1).adjugate * R i = 0 := by
  dsimp only
  apply rebase_cofactor _ (D (movedBase b a t).physical 1)
    (CubicBalance.donorRefUnit (movedBase b a t) hg.physical hd)
  intro k l
  exact graph_plane_compatible b u a t hQ hu ht hl hp hg hd k l

end
end Brent.Paper2.Nonlinear.Agent136FinalTheorem
