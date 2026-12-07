import Brent.Paper2.Archive.Ambient.MarkedChart
import Brent.Paper2.Data
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic

/-! Exact sparse-catalogue gauge from dps48-catalogue-maps.json.
Its order is (v,w,u), with the third factor transposed for matrix
composition. The sparse tensor has scale 4 and the integral
catalogue tensor scale 16, so the scalar product is 1/4. -/
namespace Brent.Paper2.Archive.AmbientChart.Catalogue
open scoped BigOperators
abbrev M := Matrix (Fin 4) (Fin 4) Rat

def G : Fin 3 → M :=
  ![!![0,0,0,2;2,-2,0,0;1,-1,1,1;0,2,0,0],
    !![1,1,0,0;-1,1,1,1;0,-1,0,0;0,1,0,1],
    !![1,1,0,0;0,0,-1,-1;1,0,1,0;-1,-1,-1,1]]

def scale : Fin 48 → Fin 3 → Rat :=
  ![![1,1,1/4],
    ![1,-1/2,-1/2],
    ![-1,-1/4,1],
    ![1,-1/2,-1/2],
    ![1,-1,-1/4],
    ![1,1,1/4],
    ![1,-1/4,-1],
    ![1,-1,-1/4],
    ![1/2,-1,-1/2],
    ![1,1/4,1],
    ![-1,-1,1/4],
    ![-1/2,-1,1/2],
    ![-1,-1/4,1],
    ![-1,1/2,-1/2],
    ![-1,-1/4,1],
    ![-1,-1,1/4],
    ![-1,-1/2,1/2],
    ![1,1,1/4],
    ![1/2,1,1/2],
    ![-1,1,-1/4],
    ![1,1/2,1/2],
    ![1/2,1,1/2],
    ![1,1/4,1],
    ![-1,-1,1/4],
    ![-1/2,-1,1/2],
    ![1,-1,-1/4],
    ![1,-1/2,-1/2],
    ![1/2,1,1/2],
    ![1,-1,-1/4],
    ![1,-1/2,-1/2],
    ![1,-1/2,-1/2],
    ![-1/2,-1,1/2],
    ![-1,-1,1/4],
    ![1,-1/2,-1/2],
    ![1/2,1,1/2],
    ![1,-1,-1/4],
    ![1,-1/4,-1],
    ![1,1/4,1],
    ![1,-1/4,-1],
    ![1,-1/2,-1/2],
    ![1,1,1/4],
    ![-1,1/2,-1/2],
    ![1,1/4,1],
    ![1,1/4,1],
    ![1,1,1/4],
    ![-1,1,-1/4],
    ![1,-1/2,-1/2],
    ![1,-1/4,-1]]

def original (s : Fin 48) (m : Fin 3) : M :=
  if m=0 then fun i j => dps48Int.v s (i,j)
  else if m=1 then fun i j => dps48Int.w s (j,i)
  else fun i j => dps48Int.u s (i,j)

def sparse (s : Fin 48) (m : Fin 3) : M :=
  fun i j => sparseMark s m
    (Fin.ofNat 16 (if m=2 then 4*j.val+i.val else 4*i.val+j.val))

def next (m : Fin 3) : Fin 3 := Fin.ofNat 3 (m.val+1)

theorem scale_product : ∀ s : Fin 48, scale s 0*scale s 1*scale s 2=1/4 := by decide
theorem scale_units : ∀ s : Fin 48, ∀ m : Fin 3, scale s m≠0 := by decide

def Gi (m : Fin 3) : M := Residual.InverseReplay.inverse (G m)
theorem left_entries : ∀ m : Fin 3, ∀ i j : Fin 4,
    (Gi m*G m) i j=(1 : M) i j := by decide
theorem right_entries : ∀ m : Fin 3, ∀ i j : Fin 4,
    (G m*Gi m) i j=(1 : M) i j := by decide
theorem left (m : Fin 3) : Gi m*G m=1 := Matrix.ext (left_entries m)
theorem right (m : Fin 3) : G m*Gi m=1 := Matrix.ext (right_entries m)

private def replaySparse (s : Fin 48) (m : Fin 3) : M :=
  fun i j => sparseMarkReplay s m
    (Fin.ofNat 16 (if m=2 then 4*j.val+i.val else 4*i.val+j.val))

private theorem sparse_replay (s : Fin 48) (m : Fin 3) :
    sparse s m = replaySparse s m := by
  ext i j
  exact sparseMark_replay s m _

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem gauge_entries_replay : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m*original s m)) i j =
      (replaySparse s m*G (next m)) i j := by decide +kernel

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m*original s m)) i j =
      (sparse s m*G (next m)) i j := by
  intro s m i j
  rw [sparse_replay s m]
  exact gauge_entries_replay s m i j

theorem gauge (s : Fin 48) (m : Fin 3) :
    scale s m • (G m*original s m)=sparse s m*G (next m) :=
  Matrix.ext (gauge_entries s m)

/-- Recover the original integral ordered factor, before division
of the original w mode by 16. -/
theorem inverse_gauge (s : Fin 48) (m : Fin 3) :
    original s m=(scale s m)⁻¹ • (Gi m*sparse s m*G (next m)) := by
  have h := congrArg (fun X : M => Gi m*X) (gauge s m)
  rw [Matrix.mul_smul,← Matrix.mul_assoc,left,Matrix.one_mul] at h
  rw [← h,smul_smul,inv_mul_cancel₀ (scale_units s m),one_smul]

end Brent.Paper2.Archive.AmbientChart.Catalogue
