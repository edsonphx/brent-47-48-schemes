import Brent.Paper2.Archive.Ambient.CatalogueBinding
import Brent.Paper2.Archive.Ambient.AmbientFormalQuotient

/-! The archived catalogue gauge as an invertible transformation of
arbitrary coefficient-ring decompositions. In contrast to the rational
mark check, residual equivalence holds off shell, including on rings
with nilpotents. -/
namespace Brent.Paper2.Archive.AmbientChart.CatalogueGauge

open Catalogue ScaledSymmetry
open scoped BigOperators

variable {R : Type*} [CommRing R]

def rotate (d : Dec R) : Dec R :=
  ⟨d.v,fun s a => d.w s (a.2,a.1),fun s a => d.u s (a.2,a.1)⟩

def unrotate (d : Dec R) : Dec R :=
  ⟨fun s a => d.w s (a.2,a.1),d.u,fun s a => d.v s (a.2,a.1)⟩

theorem unrotate_rotate (d : Dec R) : unrotate (rotate d)=d := by
  cases d
  rfl

theorem rotate_unrotate (d : Dec R) : rotate (unrotate d)=d := by
  cases d
  rfl

theorem rotate_entry (d : Dec R) (a b c : Fin 4 × Fin 4) :
    (rotate d).entry a b c=d.entry (c.2,c.1) a (b.2,b.1) := by
  unfold Brent.Decomposition.entry
  apply Finset.sum_congr rfl
  intro s _
  simp only [rotate]
  ring

theorem rotate_target (a b c : Fin 4 × Fin 4) :
    Brent.matrixMultiplicationEntry R (c.2,c.1) a (b.2,b.1)=
      Brent.matrixMultiplicationEntry R a b c := by
  simp only [Brent.matrixMultiplicationEntry]
  congr 1
  constructor
  · intro h
    exact ⟨h.2.2,h.1.symm,h.2.1.symm⟩
  · intro h
    exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

theorem rotate_solves_iff (d : Dec R) : (rotate d).Solves ↔ d.Solves := by
  constructor
  · intro h a b c
    have h' := h b (c.2,c.1) (a.2,a.1)
    rw [rotate_entry] at h'
    exact h'.trans (rotate_target (R:=R) b (c.2,c.1) (a.2,a.1)).symm
  · intro h a b c
    rw [rotate_entry,h,rotate_target]

def vertexQ (m : Fin 3) : Mˣ :=
  ⟨(G m).transpose,(Gi m).transpose,
    by rw [← Matrix.transpose_mul,left,Matrix.transpose_one],
    by rw [← Matrix.transpose_mul,right,Matrix.transpose_one]⟩

def vertex (f : Rat →+* R) (m : Fin 3) :
    (Matrix (Fin 4) (Fin 4) R)ˣ :=
  Units.map f.mapMatrix.toMonoidHom (vertexQ m)

def firstScale (f : Rat →+* R) (s : Fin 48) : Rˣ :=
  Units.map f.toMonoidHom (Units.mk0 (scale s 0) (scale_units s 0))

def secondScale (f : Rat →+* R) (s : Fin 48) : Rˣ :=
  Units.map f.toMonoidHom
    (Units.mk0 (16*scale s 1) (mul_ne_zero (by norm_num) (scale_units s 1)))

def toSparse (f : Rat →+* R) (d : Dec R) : Dec R :=
  scaleOutput (f 4) (((rotate d).changeBasis
    (vertex f 0) (vertex f 1) (vertex f 2)).rescale
    (firstScale f) (secondScale f))

def toCatalogue (f : Rat →+* R) (d : Dec R) : Dec R :=
  unrotate (((scaleOutput (f (1/4)) d).rescale
    (fun s => (firstScale f s)⁻¹) (fun s => (secondScale f s)⁻¹)).changeBasis
      (vertex f 0)⁻¹ (vertex f 1)⁻¹ (vertex f 2)⁻¹)

theorem scale_cancel (f : Rat →+* R) (d : Dec R) :
    scaleOutput (f (1/4)) (scaleOutput (f 4) d)=d := by
  have h : f (1/4)*f 4=1 := by rw [← map_mul]; norm_num
  apply Brent.Decomposition.eq_of_components
  · rfl
  · rfl
  · funext s a
    simp [scaleOutput,← mul_assoc,h]

theorem scale_cancel' (f : Rat →+* R) (d : Dec R) :
    scaleOutput (f 4) (scaleOutput (f (1/4)) d)=d := by
  have h : f 4*f (1/4)=1 := by rw [← map_mul]; norm_num
  apply Brent.Decomposition.eq_of_components
  · rfl
  · rfl
  · funext s a
    simp [scaleOutput,← mul_assoc,h]

theorem catalogue_sparse (f : Rat →+* R) (d : Dec R) :
    toCatalogue f (toSparse f d)=d := by
  unfold toCatalogue toSparse
  rw [scale_cancel,undo_rescale,undo_basis,unrotate_rotate]

theorem sparse_catalogue (f : Rat →+* R) (d : Dec R) :
    toSparse f (toCatalogue f d)=d := by
  unfold toSparse toCatalogue
  rw [rotate_unrotate]
  have hb := undo_basis
    ((scaleOutput (f (1/4)) d).rescale
      (fun s => (firstScale f s)⁻¹) (fun s => (secondScale f s)⁻¹))
    (vertex f 0)⁻¹ (vertex f 1)⁻¹ (vertex f 2)⁻¹
  simp only [inv_inv] at hb
  rw [hb]
  have hs := undo_rescale (scaleOutput (f (1/4)) d)
      (fun s => (firstScale f s)⁻¹) (fun s => (secondScale f s)⁻¹)
  simp only [inv_inv] at hs
  rw [hs,scale_cancel']

theorem toSparse_solves_iff (f : Rat →+* R) (d : Dec R) :
    (∀ i, error (f 4) (toSparse f d) i=0) ↔ d.Solves := by
  have h : f (1/4)*f 4=1 := by rw [← map_mul]; norm_num
  rw [zero_iff_normalized _ _ h,toSparse,scale_cancel,solves_iff_acted,rotate_solves_iff]

theorem toCatalogue_solves_iff (f : Rat →+* R) (d : Dec R) :
    (toCatalogue f d).Solves ↔ ∀ i, error (f 4) d i=0 := by
  rw [← toSparse_solves_iff f (toCatalogue f d),sparse_catalogue]

theorem map_rotate {S : Type*} [CommRing S] (g : R →+* S) (d : Dec R) :
    (rotate d).map g=rotate (d.map g) := rfl

theorem map_toSparse {S : Type*} [CommRing S] (g : R →+* S)
    (f : Rat →+* R) (d : Dec R) :
    (toSparse f d).map g=toSparse (g.comp f) (d.map g) := by
  simp only [toSparse,map_scaleOutput,Brent.Decomposition.map_rescale,
    Brent.Decomposition.map_changeBasis,map_rotate]
  rfl

theorem map_toCatalogue {S : Type*} [CommRing S] (g : R →+* S)
    (f : Rat →+* R) (d : Dec R) :
    (toCatalogue f d).map g=toCatalogue (g.comp f) (d.map g) := by
  apply (Function.LeftInverse.injective (catalogue_sparse (g.comp f)))
  rw [← map_toSparse,sparse_catalogue,sparse_catalogue]

def sparsePoint : Dec Rat :=
  ⟨fun s a => sparseMark s 0 (FormalSource.flatIndex a),
   fun s a => sparseMark s 1 (FormalSource.flatIndex a),
   fun s a => sparseMark s 2 (FormalSource.flatIndex a)⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem sparse_mark_entries_replay :
    ∀ s : Fin 48, ∀ m : Fin 3, ∀ i : Fin 16,
      FormalSource.factor (toSparse (RingHom.id Rat) (dps48 Rat)) s m i =
        sparseMarkReplay s m i := by
  decide +kernel

/-- Exact rational verification of the marked point for the actual
invertible gauge, including the normalization of the catalogue output
by 16. This check is not used to infer the off-shell identities. -/
theorem sparse_mark_entries :
    ∀ s : Fin 48, ∀ m : Fin 3, ∀ i : Fin 16,
      FormalSource.factor (toSparse (RingHom.id Rat) (dps48 Rat)) s m i =
        sparseMark s m i := by
  intro s m i
  rw [sparseMark_replay]
  exact sparse_mark_entries_replay s m i

end Brent.Paper2.Archive.AmbientChart.CatalogueGauge
