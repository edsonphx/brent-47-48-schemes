import Brent.Paper2.SymmetryClassification.TraceCertificate
import Brent.Paper2.Orbit.CoefficientKernel
import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.PackedTrace
import Brent.Paper2.DPS48Coordinates
import Brent.Paper2.Data
import Brent.FamilyTangents
import Brent.Census.Minors

/-! The full original Jacobian is used. Modular arithmetic proves
nonvanishing of minors; exact integer products prove vanishing. -/
namespace Brent.Paper2.SymmetryClassification.Rank
open Brent.Paper2.Orbit
open scoped BigOperators
abbrev PInt := Decomposition Int Vertex Term48

def packedPoint (rows : Array Nat) : PInt where
  u s a := packed32 rows s (entryIndex a)
  v s a := packed32 rows s (16+entryIndex a)
  w s a := packed32 rows s (32+entryIndex a)

private theorem unpack_factor (rows : Array Nat) (s : Term48)
    (m : Nat) (hm : m < 3) (a : MatEntry) :
    (unpack32 rows).getD (48*s.val+16*m+entryIndex a) 0 =
      packed32 rows s (16*m+entryIndex a) := by
  have ha : entryIndex a < 16 := by
    rcases a with ⟨i,j⟩
    unfold entryIndex
    omega
  have hk : 16*m+entryIndex a < 48 := by omega
  rw [unpack32_getD _ _ (by omega)]
  have hd : (48*s.val+16*m+entryIndex a)/48 = s.val := by omega
  have hr : (48*s.val+16*m+entryIndex a)%48 = 16*m+entryIndex a := by omega
  rw [hr]
  congr 1
  exact Fin.ext hd

theorem packedPoint_binding (rows : Array Nat) :
    packedPoint rows = ofTable (unpack32 rows) := by
  apply Decomposition.eq_of_components <;> funext s a
  · simpa [packedPoint,ofTable,factorIndex] using
      (unpack_factor rows s 0 (by decide) a).symm
  · simpa [packedPoint,ofTable,factorIndex] using
      (unpack_factor rows s 1 (by decide) a).symm
  · simpa [packedPoint,ofTable,factorIndex] using
      (unpack_factor rows s 2 (by decide) a).symm

def integralJac (p : PInt) : Matrix E48 V48 Int :=
  fun e x => p.jacobianColumn x e.1 e.2.1 e.2.2

def kernelRow (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int) (i : Fin 151) (x : V48) : Int :=
  if h : i.val < 141 then coefficient p (dir ⟨i.val,h⟩) x
  else (tail ⟨i.val-141,by omega⟩).getD (variableNumber 48 x).val 0

def kernelMatrix (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int) : Matrix (Fin 151) V48 Int :=
  kernelRow p dir tail

def kernelOriginal (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int) (i : Fin 151) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,kernelRow p dir tail i ((variableNumber 48).symm j))

theorem kernelOriginal_entry (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int) (i : Fin 151) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (kernelOriginal p dir tail i) =
      kernelRow p dir tail i x := by
  rw [kernelOriginal,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def evalRow (p : PInt) (v : V48 → Int) (e : E48) : Int :=
  ∑ s : Fin 48,
    (p.v s e.2.1 * p.w s e.2.2 * v (s,.u,e.1) +
     p.u s e.1 * p.w s e.2.2 * v (s,.v,e.2.1) +
     p.u s e.1 * p.v s e.2.1 * v (s,.w,e.2.2))

def evalTail (p : PInt) (v : Array Int) (e : E48) : Int :=
  evalRow p (fun x => v.getD (variableNumber 48 x).val 0) e

theorem sum_modes (f : Mode → Int) : (∑ m,f m)=f .u+f .v+f .w := by
  rw [show (Finset.univ : Finset Mode)={.u,.v,.w} by decide]
  simp [add_assoc]

theorem product_entry (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int) (i : Fin 151) (e : E48) :
    (integralJac p * (kernelMatrix p dir tail).transpose) e i =
      evalRow p (kernelRow p dir tail i) e := by
  classical
  rw [Matrix.mul_apply]
  change (∑ x : V48, integralJac p e x * kernelRow p dir tail i x)=_
  change (∑ x : Fin 48 × (Mode × MatEntry),
    integralJac p e x * kernelRow p dir tail i x)=_
  rw [Fintype.sum_prod_type]
  unfold evalRow
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,sum_modes]
  simp [integralJac,Decomposition.jacobianColumn_eq,ite_mul,
    Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem kernel_product (p : PInt) (c : Int)
    (hp : ∀ a b d, p.entry a b d = c * matrixMultiplicationEntry Int a b d)
    (dir : Fin 141 → Generator 48) (tail : Fin 10 → Array Int)
    (ht : ∀ i e, evalTail p (tail i) e = 0) :
    integralJac p * (kernelMatrix p dir tail).transpose = 0 := by
  ext e i
  rw [product_entry]
  change evalRow p (kernelRow p dir tail i) e = 0
  by_cases hi : i.val < 141
  · simpa [evalRow,kernelRow,hi] using
      coefficient_differential p c hp (dir ⟨i.val,hi⟩) e.1 e.2.1 e.2.2
  · let j : Fin 10 := ⟨i.val-141,by omega⟩
    simpa [evalTail,kernelRow,hi,j] using ht j e

theorem rank_rat_ge_mod3 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n Int) :
    (A.map (Int.castRingHom (ZMod 3))).rank ≤
      (A.map (Int.castRingHom Rat)).rank := by
  let N := A.map (Int.castRingHom (ZMod 3))
  by_contra hbad
  obtain ⟨f,g,hdet⟩ := Census.Minors.exists_minor_ne_zero N
    (n := N.rank) (by rfl)
  have hz : ((A.submatrix f g).map (Int.castRingHom (ZMod 3))).det ≠ 0 := hdet
  have hrat := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hz)
  exact hrat (Census.Minors.det_submatrix_eq_zero
    (A.map (Int.castRingHom Rat)) f g (by simpa [N] using (lt_of_not_ge hbad)))

theorem integral_jacobian_rank_rat (p : PInt)
    (dir : Fin 141 → Generator 48) (tail : Fin 10 → Array Int)
    (hj : ((integralJac p).map (Int.castRingHom (ZMod 3))).rank = 2153)
    (hk : ((kernelMatrix p dir tail).map (Int.castRingHom (ZMod 3))).rank = 151)
    (hz : integralJac p * (kernelMatrix p dir tail).transpose = 0) :
    ((integralJac p).map (Int.castRingHom Rat)).rank = 2153 := by
  let A := (integralJac p).map (Int.castRingHom Rat)
  let B := (kernelMatrix p dir tail).transpose.map (Int.castRingHom Rat)
  have hA : 2153 ≤ A.rank := by
    rw [← hj]
    exact rank_rat_ge_mod3 _
  have hB : 151 ≤ B.rank := by
    change 151 ≤ ((kernelMatrix p dir tail).transpose.map (Int.castRingHom Rat)).rank
    rw [← Matrix.transpose_map,Matrix.rank_transpose,← hk]
    exact rank_rat_ge_mod3 _
  have hAB : A*B=0 := by
    have h := congrArg (fun M : Matrix E48 (Fin 151) Int =>
      M.map (Int.castRingHom Rat)) hz
    simpa only [Matrix.map_mul,Matrix.map_zero] using h
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro y hy
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    change A.mulVec (B.mulVec v)=0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hle : B.rank ≤ Module.finrank Rat (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hsub
  have hdim : A.rank+Module.finrank Rat (LinearMap.ker A.mulVecLin)=2304 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa only [Matrix.rank,Module.finrank_pi,variable_count_48] using h
  change A.rank=2153
  omega

def normalPoint (K : Type*) [Field K] (p : PInt) (c : K) :
    Decomposition K Vertex Term48 where
  u s a := p.u s a
  v s a := p.v s a
  w s a := (p.w s a : K)/c

def columnScale {K : Type*} [Field K] (c : K) (x : V48) : K :=
  match x.2.1 with | .u => c | .v => c | .w => 1

theorem normal_column {K : Type*} [Field K] (p : PInt) (c : K)
    (hc : c ≠ 0) (x : V48) :
    ((integralJac p).map (Int.castRingHom K)).col x =
      columnScale c x • (fun e : E48 =>
        (normalPoint K p c).jacobianColumn x e.1 e.2.1 e.2.2) := by
  funext e
  obtain ⟨s,m,a⟩ := x
  cases m with
  | u => by_cases h : a = e.1 <;>
      simp [integralJac,columnScale,Decomposition.jacobianColumn_eq,normalPoint,
        Matrix.col,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,h] <;>
      field_simp [hc] <;> ring
  | v => by_cases h : a = e.2.1 <;>
      simp [integralJac,columnScale,Decomposition.jacobianColumn_eq,normalPoint,
        Matrix.col,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,h] <;>
      field_simp [hc] <;> ring
  | w => by_cases h : a = e.2.2 <;>
      simp [integralJac,columnScale,Decomposition.jacobianColumn_eq,normalPoint,
        Matrix.col,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,h]

theorem normalized_jacobian_rank {K : Type*} [Field K] (p : PInt)
    (c : K) (hc : c ≠ 0) :
    Module.finrank K (Submodule.span K (Set.range (fun x : V48 => fun e : E48 =>
      (normalPoint K p c).jacobianColumn x e.1 e.2.1 e.2.2))) =
      ((integralJac p).map (Int.castRingHom K)).rank := by
  let A := (integralJac p).map (Int.castRingHom K)
  let B := fun x : V48 => fun e : E48 =>
    (normalPoint K p c).jacobianColumn x e.1 e.2.1 e.2.2
  have hs (x : V48) : columnScale c x ≠ 0 := by
    rcases x with ⟨s,m,a⟩
    cases m <;> simp [columnScale,hc]
  have he (x : V48) : A.col x = columnScale c x • B x := normal_column p c hc x
  have hspan : Submodule.span K (Set.range B) =
      Submodule.span K (Set.range A.col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      have h := Submodule.smul_mem (Submodule.span K (Set.range A.col))
        (columnScale c x)⁻¹ (Submodule.subset_span ⟨x,rfl⟩)
      simpa only [he,smul_smul,inv_mul_cancel₀ (hs x),one_smul] using h
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
  change Module.finrank K (Submodule.span K (Set.range B))=A.rank
  rw [hspan,Matrix.rank_eq_finrank_span_cols]

end Brent.Paper2.SymmetryClassification.Rank
