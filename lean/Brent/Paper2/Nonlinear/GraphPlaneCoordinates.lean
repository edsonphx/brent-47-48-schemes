import Brent.Paper2.Nonlinear.ReceivingMap
import Mathlib.Tactic.Ring

/-! The original graph-plane input and its ordered root coordinates.
These are the same physical inverse frame, gauge center and affine
coordinates used by the graph transport and cross interpolation proofs.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
open PhysicalSource
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def planeDelta (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  (a-(gauge b).av) • (1 : M2)+(t-(gauge b).bv) • (gauge b).B

def planeAe (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  inv ((gauge b).V*(gauge b).J)*planeDelta b a t

def planeInput (b : GraphBase K) (a t : K) : Input K :=
  ⟨0,planeAe b a t 0 0,planeAe b a t 1 0⟩

end
end Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate

namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open PhysicalSource GraphAxisCertificate
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def coord (b : GraphBase K) (l a t : K) : K :=
  (planeInput b a t).a+(planeInput b a t).b*l

theorem coord_affine (b : GraphBase K) (l a t : K) :
    coord b l a t=coord b l 0 0+
      a*(coord b l 1 0-coord b l 0 0)+
      t*(coord b l 0 1-coord b l 0 0) := by
  unfold coord planeInput planeAe planeDelta
  simp [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

def cx (b : GraphBase K) (l : K) : K := coord b l 1 0-coord b l 0 0

def ct (b : GraphBase K) (l : K) : K := coord b l 0 1-coord b l 0 0

def coordDet (b : GraphBase K) (l m : K) : K :=
  cx b l*ct b m-ct b l*cx b m

theorem coord_line (b : GraphBase K) (l a t : K) :
    coord b l a t=coord b l 0 0+a*cx b l+t*ct b l :=
  coord_affine b l a t

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
