import Brent.Paper2.Ambient.FixedCoreTuple
import Brent.Paper2.Archive.Ambient.CatalogueBinding
import Brent.Paper2.Residual.InverseReplay
import Brent.Paper2.Residual.GaussianInverseCorrectness
import Mathlib.Tactic

/-! The raw five-base core and the archived ambient core have different
coordinate frames. The labels agree. At the mark the actual frame
change is obtained by composing the catalogue embedding, sparse
gauge, and the prescribed pivot projections. This file proves the
marked identity only; it does not infer a moving identity from it. -/
namespace Brent.Paper2.Geometry.MarkedCoreFrameBridge
open Core
open Ambient.MarkedEmbedding
open Archive.AmbientChart
open Archive.AmbientChart.Catalogue
open scoped BigOperators

def rawMode (m : Fin 3) : Mode :=
  if m=0 then .u else if m=1 then .v else .w

def rawEmbedding (m : Fin 3) : Matrix (Fin 16) (Fin 8) Rat :=
  ![E0,E1,E2] m

def flat (i j : Fin 4) : Fin 16 :=
  ⟨4*i.val+j.val,by omega⟩

def embeddedMatrix (m : Fin 3) (j : Fin 8) : Matrix (Fin 4) (Fin 4) Rat :=
  fun a b => rawEmbedding m (flat a b) j

def gaugedMatrix (m : Fin 3) (j : Fin 8) : Matrix (Fin 4) (Fin 4) Rat :=
  G m*(if m=1 then (embeddedMatrix m j).transpose else embeddedMatrix m j)*Gi (next m)

def flattenGauge (m : Fin 3) (i : Fin 16) (j : Fin 8) : Rat :=
  let a : Fin 4 := Fin.ofNat 4 (i.val/4)
  let b : Fin 4 := Fin.ofNat 4 i.val
  if m=2 then gaugedMatrix m j b a else gaugedMatrix m j a b

/-- The actual eight-row pivot projection of the catalogue-derived
16-by-8 map. -/
def frame (m : Fin 3) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => flattenGauge m (pivots m i) j

/- The literal frame table is only a computational certificate.
The original catalogue-derived frame remains the public definition. -/
private def frameTable : Fin 3 → Matrix (Fin 8) (Fin 8) Rat :=
  ![!![-2,-2,0,-2,0,4,-4,4;
    0,0,0,0,0,2,0,0;
    1,1,-1,1,1,-1,0,-2;
    0,0,0,0,2,0,0,0;
    0,0,0,0,0,0,2,0;
    2,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,2;
    2,0,0,2,0,-4,4,-4],
    !![-1/32,1/32,-1/16,-1/32,1/32,0,1/16,0;
    -1/16,0,0,0,0,0,0,0;
    0,0,0,-1/16,0,0,0,0;
    1/32,-1/32,0,-1/32,-1/32,0,0,0;
    0,0,0,0,0,-1/16,0,0;
    0,0,0,0,0,0,-1/16,0;
    0,0,-1/32,-1/32,0,1/32,1/16,-1/32;
    0,-1/16,0,0,0,0,0,0],
    !![-2,0,0,0,0,0,0,0;
    0,-2,0,0,0,0,0,0;
    -2,0,2,2,2,4,2,2;
    0,0,0,-2,0,0,0,0;
    2,0,-2,0,0,-4,-4,0;
    0,-2,0,-2,0,-2,-2,-2;
    0,0,0,0,0,0,0,-2;
    0,0,0,0,0,-2,0,0]]

private def frameWitness : Fin 3 → Matrix (Fin 8) (Fin 8) Rat :=
  ![!![0,0,0,0,0,1/2,0,0;
    -1/2,0,0,0,0,0,0,-1/2;
    -1/2,1/2,-1,1/2,-1,0,0,0;
    0,1,0,0,-1,-1/2,1,1/2;
    0,0,0,1/2,0,0,0,0;
    0,1/2,0,0,0,0,0,0;
    0,0,0,0,1/2,0,0,0;
    0,0,0,0,0,0,1/2,0],
    !![0,-16,0,0,0,0,0,0;
    0,0,0,0,0,0,0,-16;
    -16,0,16,-16,0,-16,0,0;
    0,0,-16,0,0,0,0,0;
    0,-16,16,-32,0,0,0,16;
    0,0,0,0,-16,0,0,0;
    0,0,0,0,0,-16,0,0;
    16,0,0,16,-16,-16,-32,0],
    !![-1/2,0,0,0,0,0,0,0;
    0,-1/2,0,0,0,0,0,0;
    -1/2,-1,0,-1,-1/2,1,-1,0;
    0,0,0,-1/2,0,0,0,0;
    0,1/2,1/2,1,1/2,-1/2,1,1/2;
    0,0,0,0,0,0,0,-1/2;
    0,1/2,0,1/2,0,-1/2,1/2,1/2;
    0,0,0,0,0,0,-1/2,0]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem frame_table_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    frame m i j = frameTable m i j := by decide +kernel

private theorem frame_eq_table (m : Fin 3) : frame m = frameTable m :=
  Matrix.ext (frame_table_entries m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem witness_left_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    (frameWitness m * frameTable m) i j =
      (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem witness_right_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    (frameTable m * frameWitness m) i j =
      (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

def scalar (s : Fin 16) (m : Fin 3) : Rat :=
  if m=0 then scale0 s*scale (labels s) 0
  else if m=1 then 16*scale1 s*scale (labels s) 1
  else scale2 s*scale (labels s) 2

theorem label_binding : ∀ s : Fin 16, labels s=coreLabels s := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem factor_table_binding : ∀ s : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    scalar s m*(frameTable m).mulVec
      (fun j => ActualCore.markFactor (s,rawMode m,j)) i=coreMark s m i := by
  decide +kernel

theorem factor_binding : ∀ s : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    scalar s m*(frame m).mulVec
      (fun j => ActualCore.markFactor (s,rawMode m,j)) i=coreMark s m i := by
  intro s m i
  rw [frame_eq_table m]
  exact factor_table_binding s m i

theorem scalar_product : ∀ s : Fin 16,
    scalar s 0*scalar s 1*scalar s 2=4 := by decide

theorem scalar_nonzero : ∀ s : Fin 16, ∀ m : Fin 3, scalar s m≠0 := by decide

def frameInverse (m : Fin 3) : Matrix (Fin 8) (Fin 8) Rat :=
  Residual.InverseReplay.inverse (frame m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_left_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    (frameInverse m*frame m) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  intro m i j
  have hW : frameWitness m * frame m = 1 := by
    rw [frame_eq_table m]
    exact Matrix.ext (witness_left_entries m)
  have h : frameInverse m * frame m = 1 :=
    Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
      (frame m) (frameWitness m) hW
  exact congrFun (congrFun h i) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frame_right_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    (frame m*frameInverse m) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  intro m i j
  have hL : frameInverse m * frame m = 1 :=
    Matrix.ext (frame_left_entries m)
  have hR : frame m * frameWitness m = 1 := by
    rw [frame_eq_table m]
    exact Matrix.ext (witness_right_entries m)
  have hI : frameInverse m = frameWitness m := by
    calc
      frameInverse m = frameInverse m * 1 := (mul_one _).symm
      _ = frameInverse m * (frame m * frameWitness m) := by rw [hR]
      _ = (frameInverse m * frame m) * frameWitness m := (mul_assoc _ _ _).symm
      _ = frameWitness m := by rw [hL, one_mul]
  rw [hI]
  exact congrFun (congrFun hR i) j

theorem frame_left (m : Fin 3) : frameInverse m*frame m=1 :=
  Matrix.ext (frame_left_entries m)

theorem frame_right (m : Fin 3) : frame m*frameInverse m=1 :=
  Matrix.ext (frame_right_entries m)

def frameUnit (m : Fin 3) : (Matrix (Fin 8) (Fin 8) Rat)ˣ :=
  ⟨frame m,frameInverse m,frame_right m,frame_left m⟩

end Brent.Paper2.Geometry.MarkedCoreFrameBridge
