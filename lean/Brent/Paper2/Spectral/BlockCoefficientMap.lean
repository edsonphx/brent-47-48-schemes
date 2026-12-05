import Brent.Paper2.Spectral.IntertwinerFormalCoordinates

/-! Entrywise coefficient maps for matrices of matrices. Keeping the
block layout avoids an extra reindexing of the physical 16-space. -/
namespace Brent.Paper2.Spectral.BlockCoefficientMap
open scoped BigOperators
open GraphTransport

variable {R S I : Type*} [CommRing R] [CommRing S]
  [Fintype I] [DecidableEq I]

abbrev M (I R : Type*) := Matrix I I R
abbrev BM (I R : Type*) := B (A:=M I R)

def map (f : R →+* S) (P : BM I R) : BM I S :=
  fun i j => (P i j).map f

theorem map_block (f : R →+* S) (a b c d : M I R) :
    map f (block a b c d)=block (a.map f) (b.map f) (c.map f) (d.map f) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

theorem map_one (f : R →+* S) : map f (1 : BM I R)=1 := by
  ext i j : 1
  by_cases h : i=j <;> simp [map,Matrix.one_apply,h]

theorem map_zero (f : R →+* S) : map f (0 : BM I R)=0 := by
  ext i j : 1
  simp [map]

theorem map_add (f : R →+* S) (P Q : BM I R) :
    map f (P+Q)=map f P+map f Q := by
  ext i j : 1
  ext a b
  simp [map,Matrix.add_apply]

theorem map_mul (f : R →+* S) (P Q : BM I R) :
    map f (P*Q)=map f P*map f Q := by
  ext i j : 1
  ext a b
  simp [map,Matrix.mul_apply,Matrix.sum_apply,map_sum,_root_.map_mul]

def hom (f : R →+* S) : BM I R →+* BM I S where
  toFun := map f
  map_one' := map_one f
  map_zero' := map_zero f
  map_add' := map_add f
  map_mul' := map_mul f

theorem map_comp (f : R →+* S) {T : Type*} [CommRing T]
    (g : S →+* T) (P : BM I R) :
    map g (map f P)=map (g.comp f) P := rfl

theorem map_top (f : R →+* S) (P : BM I R) (t : M I R) :
    (top P t).map f=top (map f P) (t.map f) := by
  ext i j
  simp [top,map,Matrix.add_apply,Matrix.mul_apply,map_sum,_root_.map_mul]

theorem map_bottom (f : R →+* S) (P : BM I R) (t : M I R) :
    (bottom P t).map f=bottom (map f P) (t.map f) := by
  ext i j
  simp [bottom,map,Matrix.add_apply,Matrix.mul_apply,map_sum,_root_.map_mul]

theorem map_invariant (f : R →+* S) (P : BM I R) (t : M I R)
    (h : invariant P t) : invariant (map f P) (t.map f) := by
  change bottom P t=t*top P t at h
  have hh := congrArg (fun m : M I R => m.map f) h
  rw [map_bottom,Matrix.map_mul,map_top] at hh
  exact hh

section Formal
open MvPowerSeries
variable {K σ : Type*} [Field K]
abbrev PS (σ K : Type*) := MvPowerSeries σ K

theorem const_mark (P : BM I K) :
    map constantCoeff (map (MvPowerSeries.C : K →+* PS σ K) P)=P := by
  ext i j : 1
  ext a b
  simp [map]

theorem matrix_unit_of_mark (A : M I (PS σ K))
    (h : IsUnit (A.map constantCoeff)) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

/-- Schur factorization gives a block inverse using only units in
the two smaller matrix algebras. -/
theorem block_unit (a b c d : M I (PS σ K))
    (u : (M I (PS σ K))ˣ) (hu : a=(u : M I (PS σ K)))
    (v : (M I (PS σ K))ˣ)
    (hv : d-c*(↑u⁻¹ : M I (PS σ K))*b=(v : M I (PS σ K))) :
    IsUnit (block a b c d) := by
  let L : BM I (PS σ K) := block 1 0 (c*↑u⁻¹) 1
  let U : BM I (PS σ K) := block 1 ((↑u⁻¹ : M I (PS σ K))*b) 0 1
  let D : BM I (PS σ K) := diag (↑u) (↑v)
  have hL : IsUnit L := by
    refine ⟨⟨L,block 1 0 (-(c*↑u⁻¹)) 1,?_,?_⟩,rfl⟩ <;>
      simp [L,block_mul]
  have hU : IsUnit U := by
    refine ⟨⟨U,block 1 (-((↑u⁻¹ : M I (PS σ K))*b)) 0 1,?_,?_⟩,rfl⟩ <;>
      simp [U,block_mul]
  have hD : IsUnit D := by
    refine ⟨⟨D,diag (↑u⁻¹) (↑v⁻¹),?_,?_⟩,rfl⟩ <;>
      simp [D,diag,block_mul]
  have hf : L*D*U=block a b c d := by
    simp only [L,D,U,diag,block_mul,one_mul,mul_one,mul_zero,zero_mul,
      add_zero,zero_add]
    rw [hu,← hv]
    congr 1
    · rw [← mul_assoc,Units.mul_inv,one_mul]
    · rw [mul_assoc,Units.inv_mul,mul_one]
    · rw [mul_assoc,Units.inv_mul,mul_one]
      abel
  rw [← hf]
  exact (hL.mul hD).mul hU

theorem unit_of_identity_mark (P : BM I (PS σ K))
    (h : map constantCoeff P=1) : IsUnit P := by
  have h00 : (P 0 0).map constantCoeff=1 := by
    have hh := congrArg (fun m : BM I K => m 0 0) h
    simpa [map,Matrix.one_apply] using hh
  have h01 : (P 0 1).map constantCoeff=0 := by
    have hh := congrArg (fun m : BM I K => m 0 1) h
    simpa [map,Matrix.one_apply] using hh
  have h11 : (P 1 1).map constantCoeff=1 := by
    have hh := congrArg (fun m : BM I K => m 1 1) h
    simpa [map,Matrix.one_apply] using hh
  obtain ⟨u,hu⟩ := matrix_unit_of_mark (P 0 0) (by rw [h00]; exact isUnit_one)
  have hs : ((P 1 1)-P 1 0*(↑u⁻¹ : M I (PS σ K))*P 0 1).map constantCoeff=1 := by
    rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,h01,h11,mul_zero,sub_zero]
  obtain ⟨v,hv⟩ := matrix_unit_of_mark _ (by rw [hs]; exact isUnit_one)
  rw [← block_eta P]
  exact block_unit _ _ _ _ u hu.symm v hv.symm

end Formal
end Brent.Paper2.Spectral.BlockCoefficientMap
