import Brent.Paper2.Archive.Ambient.FormalSymmetry
import Brent.Paper2.Closure

/-! Scheme-theoretic invariance of the scaled tensor residual ideal.
The proof applies the inverse symmetry in the quotient itself.
In particular equality of zero sets is never substituted for
equality of ideals. -/
namespace Brent.Paper2.Archive.AmbientChart.ScaledSymmetry
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev Dec (R : Type*) := Brent.Decomposition R (Fin 4) (Fin 48)
abbrev EqIdx := (Fin 4 × Fin 4) × (Fin 4 × Fin 4) × (Fin 4 × Fin 4)

def scaleOutput (r : R) (d : Dec R) : Dec R :=
  ⟨d.u,d.v,fun s a => r*d.w s a⟩

theorem scaled_entry (r : R) (d : Dec R) (a b c : Fin 4 × Fin 4) :
    (scaleOutput r d).entry a b c=r*d.entry a b c := by
  simp only [scaleOutput,Brent.Decomposition.entry,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

theorem map_scaleOutput {T : Type*} [CommRing T] (f : R →+* T) (r : R) (d : Dec R) :
    (scaleOutput r d).map f=scaleOutput (f r) (d.map f) := by
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    simp [scaleOutput,Brent.Decomposition.map]

theorem scale_changeBasis (r : R) (d : Dec R)
    (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ) :
    scaleOutput r (d.changeBasis P Q T)=(scaleOutput r d).changeBasis P Q T := by
  apply Brent.Decomposition.eq_of_components
  · rfl
  · rfl
  · funext s a
    have h : (fun i j => r*d.w s (i,j)) =
        r • (fun i j => d.w s (i,j) : Matrix (Fin 4) (Fin 4) R) := rfl
    simp only [scaleOutput,Brent.Decomposition.changeBasis]
    change r*(P.inv*(fun i j => d.w s (i,j))*T.val) a.1 a.2 =
      (P.inv*(fun i j => r*d.w s (i,j))*T.val) a.1 a.2
    rw [h,Matrix.mul_smul,Matrix.smul_mul]
    rfl

theorem scale_rescale (r : R) (d : Dec R) (a b : Fin 48 → Rˣ) :
    scaleOutput r (d.rescale a b)=(scaleOutput r d).rescale a b := by
  apply Brent.Decomposition.eq_of_components
  · rfl
  · rfl
  · funext s x
    simp [scaleOutput,Brent.Decomposition.rescale]
    ring

theorem undo_basis (d : Dec R) (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ) :
    (d.changeBasis P Q T).changeBasis P⁻¹ Q⁻¹ T⁻¹=d := by
  apply Brent.Decomposition.eq_of_components <;> funext s a
  · change (P.inv.transpose*(P.val.transpose*(fun i j => d.u s (i,j))*
      Q.inv.transpose)*Q.val.transpose) a.1 a.2=d.u s a
    rw [show P.inv.transpose*(P.val.transpose*(fun i j => d.u s (i,j))*
        Q.inv.transpose)*Q.val.transpose =
        (P.inv.transpose*P.val.transpose)*(fun i j => d.u s (i,j))*
          (Q.inv.transpose*Q.val.transpose) by noncomm_ring,
      ← Matrix.transpose_mul,← Matrix.transpose_mul]
    simp
  · change (Q.inv.transpose*(Q.val.transpose*(fun i j => d.v s (i,j))*
      T.inv.transpose)*T.val.transpose) a.1 a.2=d.v s a
    rw [show Q.inv.transpose*(Q.val.transpose*(fun i j => d.v s (i,j))*
        T.inv.transpose)*T.val.transpose =
        (Q.inv.transpose*Q.val.transpose)*(fun i j => d.v s (i,j))*
          (T.inv.transpose*T.val.transpose) by noncomm_ring,
      ← Matrix.transpose_mul,← Matrix.transpose_mul]
    simp
  · change (P.val*(P.inv*(fun i j => d.w s (i,j))*T.val)*T.inv) a.1 a.2=d.w s a
    rw [show P.val*(P.inv*(fun i j => d.w s (i,j))*T.val)*T.inv=
      (P.val*P.inv)*(fun i j => d.w s (i,j))*(T.val*T.inv) by noncomm_ring]
    simp

theorem undo_rescale (d : Dec R) (a b : Fin 48 → Rˣ) :
    (d.rescale a b).rescale (fun s => (a s)⁻¹) (fun s => (b s)⁻¹)=d := by
  apply Brent.Decomposition.eq_of_components <;> funext s x <;>
    simp [Brent.Decomposition.rescale,← mul_assoc]
  calc
    _ = ((a s).val*↑((a s)⁻¹))*((b s).val*↑((b s)⁻¹))*d.w s x := by ring
    _ = _ := by simp

theorem solves_iff_acted (d : Dec R) (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ)
    (a b : Fin 48 → Rˣ) :
    ((d.changeBasis P Q T).rescale a b).Solves ↔ d.Solves := by
  constructor
  · intro h
    have hr := Brent.Decomposition.solves_rescale h (fun s => (a s)⁻¹) (fun s => (b s)⁻¹)
    rw [undo_rescale] at hr
    have hb := Brent.Decomposition.solves_changeBasis hr P⁻¹ Q⁻¹ T⁻¹
    rwa [undo_basis] at hb
  · intro h
    exact Brent.Decomposition.solves_rescale (Brent.Decomposition.solves_changeBasis h P Q T) a b

def error (r : R) (d : Dec R) (i : EqIdx) : R :=
  d.entry i.1 i.2.1 i.2.2-r*Brent.matrixMultiplicationEntry R i.1 i.2.1 i.2.2

theorem error_map {T : Type*} [CommRing T] (f : R →+* T) (r : R) (d : Dec R) (i : EqIdx) :
    f (error r d i)=error (f r) (d.map f) i := by
  simp [error,Brent.Decomposition.entry,Brent.Decomposition.map,map_sum,
    Brent.matrixMultiplicationEntry,apply_ite f]

theorem zero_iff_normalized (r u : R) (h : u*r=1) (d : Dec R) :
    (∀ i, error r d i=0) ↔ (scaleOutput u d).Solves := by
  constructor
  · intro hz a b c
    rw [scaled_entry,← sub_eq_zero]
    have he := hz (a,b,c)
    unfold error at he
    rw [sub_eq_zero.mp he,← mul_assoc,h,one_mul,sub_self]
  · intro hs i
    unfold error
    apply sub_eq_zero.mpr
    have he := hs i.1 i.2.1 i.2.2
    rw [scaled_entry] at he
    calc
      _ = (u*r)*d.entry i.1 i.2.1 i.2.2 := by rw [h,one_mul]
      _ = r*(u*d.entry i.1 i.2.1 i.2.2) := by ring
      _ = _ := by rw [he]

theorem zero_iff_acted (r u : R) (hu : u*r=1) (d : Dec R)
    (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ) (a b : Fin 48 → Rˣ) :
    (∀ i,error r ((d.changeBasis P Q T).rescale a b) i=0) ↔
      (∀ i,error r d i=0) := by
  rw [zero_iff_normalized r u hu,zero_iff_normalized r u hu,
    scale_rescale,scale_changeBasis,solves_iff_acted]

theorem ideal_eq (r u : R) (hu : u*r=1) (d : Dec R)
    (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ) (a b : Fin 48 → Rˣ) :
    Closure.equationsIdeal (error r ((d.changeBasis P Q T).rescale a b))=
      Closure.equationsIdeal (error r d) := by
  let e := (d.changeBasis P Q T).rescale a b
  let I := Closure.equationsIdeal (error r d)
  let J := Closure.equationsIdeal (error r e)
  have transfer (L : Ideal R) :
      (∀ i, Ideal.Quotient.mk L (error r e i)=0) ↔
        (∀ i, Ideal.Quotient.mk L (error r d i)=0) := by
    let f := Ideal.Quotient.mk L
    have hh : f u*f r=1 := by rw [← map_mul,hu,map_one]
    simp only [error_map, e,Brent.Decomposition.map_rescale,Brent.Decomposition.map_changeBasis]
    exact zero_iff_acted _ _ hh (d.map f) _ _ _ _ _
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (transfer I).mpr (fun j => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Closure.mem_equationsIdeal (error r d) j)) i
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (transfer J).mp (fun j => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Closure.mem_equationsIdeal (error r e) j)) i

end Brent.Paper2.Archive.AmbientChart.ScaledSymmetry
