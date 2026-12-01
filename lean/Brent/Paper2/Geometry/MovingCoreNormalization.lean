import Brent.Paper2.Geometry.MovingCoreBase
import Brent.Paper2.Geometry.MovingCoreFrameAnchors
import Brent.Paper2.Archive.AnchorPreservation

/-! Anchor restoration and its inverse on the product-one scaling
orbits, valid over arbitrary coefficient rings. -/
namespace Brent.Paper2.Geometry.MovingCoreFrame
open Archive.AnchorNormalization
open scoped BigOperators
noncomputable section
variable {R T : Type*} [CommRing R] [CommRing T]

theorem transform_map (f : R →+* T) (M : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (z : Tuple (R:=R)) (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    f (transform M z s m i)=
      transform (fun j => (M j).map f) (fun a b k => f (z a b k)) s m i := by
  simp [transform,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem transform_rescale (M : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (z : Tuple (R:=R)) (a b : Fin 16 → Rˣ) :
    transform M (rescale z a b)=rescale (transform M z) a b := by
  funext s m i
  fin_cases m <;> simp [transform,rescale,Matrix.mulVec,dotProduct,Finset.mul_sum] <;>
    (apply Finset.sum_congr rfl; intro j hj; ring)

theorem transform_cancel (M N : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (h : ∀ m,N m*M m=1) (z : Tuple (R:=R)) :
    transform N (transform M z)=z := by
  funext s m
  change (N m).mulVec ((M m).mulVec (z s m))=z s m
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem rescale_map (f : R →+* T) (z : Tuple (R:=R)) (a b : Fin 16 → Rˣ) :
    (fun s m i => f (rescale z a b s m i))=
      rescale (fun s m i => f (z s m i))
        (fun s => Units.map f.toMonoidHom (a s))
        (fun s => Units.map f.toMonoidHom (b s)) := by
  funext s m i
  fin_cases m <;> simp [rescale,map_mul]

theorem rescale_comp (z : Tuple (R:=R)) (a b c d : Fin 16 → Rˣ) :
    rescale (rescale z a b) c d=
      rescale z (fun s => c s*a s) (fun s => d s*b s) := by
  funext s m i
  fin_cases m <;> simp [rescale,mul_inv_rev] <;> ring

theorem rescale_fixed (z : Tuple (R:=R)) (a b : Fin 16 → Rˣ)
    (i j : Fin 16 → Fin 8)
    (hu : ∀ s,IsUnit (z s 0 (i s))) (hv : ∀ s,IsUnit (z s 1 (j s)))
    (ha : ∀ s,rescale z a b s 0 (i s)=z s 0 (i s))
    (hb : ∀ s,rescale z a b s 1 (j s)=z s 1 (j s)) :
    rescale z a b=z := by
  have hA (s : Fin 16) : a s=1 := by
    apply Units.ext
    apply (hu s).mul_right_cancel
    simpa [rescale] using ha s
  have hB (s : Fin 16) : b s=1 := by
    apply Units.ext
    apply (hv s).mul_right_cancel
    simpa [rescale] using hb s
  funext s m k
  fin_cases m <;> simp [rescale,hA,hB]

/-- A rescaling to the specified anchors, retaining the actual
termwise multipliers for later inverse recovery. -/
structure Restored (z : Tuple (R:=R)) (i j : Fin 16 → Fin 8) (v w : Fin 16 → R) where
  a : Fin 16 → Rˣ
  b : Fin 16 → Rˣ
  anchor0 : ∀ s,rescale z a b s 0 (i s)=v s
  anchor1 : ∀ s,rescale z a b s 1 (j s)=w s

def restore (z : Tuple (R:=R)) (i j : Fin 16 → Fin 8) (v w : Fin 16 → R)
    (hu : ∀ s,IsUnit (z s 0 (i s))) (hv : ∀ s,IsUnit (z s 1 (j s)))
    (hV : ∀ s,IsUnit (v s)) (hW : ∀ s,IsUnit (w s)) : Restored z i j v w where
  a s := multiplier _ _ (hu s) (hV s)
  b s := multiplier _ _ (hv s) (hW s)
  anchor0 s := multiplier_binding _ _ _ _
  anchor1 s := multiplier_binding _ _ _ _

def Restored.tuple {z : Tuple (R:=R)} {i j : Fin 16 → Fin 8} {v w : Fin 16 → R}
    (p : Restored z i j v w) : Tuple (R:=R) := rescale z p.a p.b

theorem Restored.aggregate {z : Tuple (R:=R)} {i j : Fin 16 → Fin 8} {v w : Fin 16 → R}
    (p : Restored z i j v w) (e : Archive.TransportCheck.Equation) :
    Archive.AnchorNormalization.aggregate p.tuple e=Archive.AnchorNormalization.aggregate z e :=
  aggregate_rescale z p.a p.b e

theorem Restored.mark {z : Tuple (R:=R)} {i j : Fin 16 → Fin 8} {v w : Fin 16 → R}
    (p : Restored z i j v w) (ρ : R →+* Rat)
    (hu : ∀ s,ρ (z s 0 (i s))≠0) (hv : ∀ s,ρ (z s 1 (j s))≠0)
    (h0 : ∀ s,ρ (z s 0 (i s))=ρ (v s))
    (h1 : ∀ s,ρ (z s 1 (j s))=ρ (w s)) :
    ∀ s m k,ρ (p.tuple s m k)=ρ (z s m k) := by
  have ha (s : Fin 16) : ρ (p.a s : R)=1 := by
    have h := congrArg ρ (p.anchor0 s)
    simp only [rescale,if_pos rfl,map_mul] at h
    rw [←h0] at h
    apply mul_right_cancel₀ (hu s)
    simpa using h
  have hb (s : Fin 16) : ρ (p.b s : R)=1 := by
    have h := congrArg ρ (p.anchor1 s)
    simp [rescale] at h
    rw [←h1] at h
    apply mul_right_cancel₀ (hv s)
    simpa using h
  have hai (s : Fin 16) : ρ (↑(p.a s)⁻¹ : R)=1 := by
    have h := congrArg ρ (Units.inv_mul (p.a s))
    simpa [ha] using h
  have hbi (s : Fin 16) : ρ (↑(p.b s)⁻¹ : R)=1 := by
    have h := congrArg ρ (Units.inv_mul (p.b s))
    simpa [hb] using h
  intro s m k
  fin_cases m <;> simp [Restored.tuple,rescale,ha,hb,hai,hbi]

end
end Brent.Paper2.Geometry.MovingCoreFrame
