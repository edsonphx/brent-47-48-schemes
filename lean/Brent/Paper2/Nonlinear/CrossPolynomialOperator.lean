import Brent.Paper2.Nonlinear.PolynomialRankTransfer
import Brent.Paper2.Nonlinear.CrossCoefficient
import Brent.Paper2.Nonlinear.RankWitnessCubic
import Brent.Paper2.Nonlinear.CrossRulingCubicNonvanishing
import Brent.Paper2.Nonlinear.ActualNumerators

/-! The cross-rank certificate is the specialization of a polynomial
operator in the two chart coordinates. Its 48 interior rows are
polynomial rows; its 48 extra rows are constant polynomial rows.
Consequently no lifting of the twenty modular cubic points is needed. -/
namespace Brent.Paper2.Nonlinear.CrossPolynomialOperator
open scoped BigOperators
open MvPolynomial

abbrev M (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

structure Ref (R : Type*) where
  r : M R 8
  u : M R 8
  j0 : M R 8
  j1 : M R 8
  s : R
  b : R

structure Data (R : Type*) where
  left : Ref R
  right : Ref R
  diagonalC : R
  diagonalD : R

variable {R S : Type*} [CommRing R] [CommRing S]

def Ref.map (f : R →+* S) (a : Ref R) : Ref S :=
  ⟨a.r.map f,a.u.map f,a.j0.map f,a.j1.map f,f a.s,f a.b⟩

def Data.map (f : R →+* S) (a : Data R) : Data S :=
  ⟨a.left.map f,a.right.map f,f a.diagonalC,f a.diagonalD⟩

def H (a : Ref R) (c : R) : M R 8 := a.r+c • a.u
def J (a : Ref R) (c : R) : M R 8 := a.j0+c • a.j1
def q (a : Ref R) (c : R) : R := 1+a.s*c+a.b*c*c

def block (a : M R 8) (g : Fin 2) : M R 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

def kron (a b : M R 4) : M R 16 := fun i j =>
  a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (j.val/4))*
  b (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def other (g : Fin 2) : Fin 2 := if g=0 then 1 else 0

def projector (h j : M R 8) (g : Fin 2) : M R 16 :=
  let a := h*j
  let ap := block a g
  let am := block a (other g)
  let L := kron ap 1
  let D := kron 1 am.transpose
  let C4 : M R 16 := ∑ i : Fin 4,L^i.val*D^(3-i.val)
  (C4+∑ k : Fin 3,
    (SmallDet.coeff ap (k.val+1)) •
      (∑ i : Fin 3,if i.val≤k.val then
        L^i.val*D^(k.val-i.val) else 0))*kron 1 (block j (other g)).transpose

def sample (a : Data R) (g : Fin 2) (c d : R) : CrossCoefficient.Sample R :=
  let h := H a.right d
  let j := J a.left c
  let hs := H a.left c
  let js := J a.right d
  ⟨kron (block (h*j) g) (block (j*h) (other g)).transpose,
    projector h j g,projector hs js g,q a.left c*q a.right d,c,d⟩

def coefficientData (a : Data R) (g : Fin 2) (c d : R) :
    CrossCoefficient.Data R :=
  ⟨fun _ => sample a g c d,SmallDet.det4 (block a.left.r g),
    SmallDet.det4 (block a.right.r g),a.diagonalC,a.diagonalD⟩

def row (a : Data R) (g : Fin 2) (c d : R) (i : Fin 96) (k : Fin 160) : R :=
  if i.val<48 then CrossCoefficient.pointRow (sample a g c d) (Fin.ofNat 48 i.val) k
  else if i.val<64 then CrossCoefficient.rulingRow (coefficientData a g c d)
    (Fin.ofNat 16 (i.val-48)) k
  else CrossCoefficient.diagonalRow (coefficientData a g c d)
    (Fin.ofNat 32 (i.val-64)) k

def cubic (a : Data R) (c d : R) : R :=
  let v := H a.right d-H a.left c
  SmallDet.det4 (block v 0)-SmallDet.det4 (block v 1)

-- All mapping statements are proved over commutative rings, including
-- the polynomial ring itself.
@[simp] theorem map_block (f : R →+* S) (a : M R 8) (g : Fin 2) :
    (block a g).map f=block (a.map f) g := rfl

@[simp] theorem map_kron (f : R →+* S) (a b : M R 4) :
    (kron a b).map f=kron (a.map f) (b.map f) := by
  ext i j
  simp [kron,Matrix.map_apply]

@[simp] theorem map_H (f : R →+* S) (a : Ref R) (c : R) :
    (H a c).map f=H (a.map f) (f c) := by
  ext i j
  simp [H,Ref.map,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]

@[simp] theorem map_J (f : R →+* S) (a : Ref R) (c : R) :
    (J a c).map f=J (a.map f) (f c) := by
  ext i j
  simp [J,Ref.map,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]

@[simp] theorem map_q (f : R →+* S) (a : Ref R) (c : R) :
    f (q a c)=q (a.map f) (f c) := by simp [q,Ref.map]

@[simp] theorem map_det4 (f : R →+* S) (a : M R 4) :
    f (SmallDet.det4 a)=SmallDet.det4 (a.map f) := by
  simp [SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,Matrix.map_apply]

@[simp] theorem map_coeff (f : R →+* S) (a : M R 4) (k : Nat) :
    f (SmallDet.coeff a k)=SmallDet.coeff (a.map f) k := by
  unfold SmallDet.coeff
  split_ifs <;> simp [SmallDet.c1,SmallDet.c2,SmallDet.c3,SmallDet.principal2,
    SmallDet.det3,Matrix.submatrix_apply,Matrix.map_apply]

private theorem map_matrix_add (f : R →+* S) {n : Nat} (a b : M R n) :
    (a+b).map f=a.map f+b.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.add_apply]

private theorem map_matrix_sub (f : R →+* S) {n : Nat} (a b : M R n) :
    (a-b).map f=a.map f-b.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.sub_apply]

private theorem map_matrix_sum (f : R →+* S) {n : Nat} {ι : Type*}
    [Fintype ι] (a : ι → M R n) :
    (∑ i,a i).map f=∑ i,(a i).map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.sum_apply]

private theorem map_matrix_smul (f : R →+* S) {n : Nat} (c : R) (a : M R n) :
    (c • a).map f=f c • a.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]

private theorem map_matrix_transpose (f : R →+* S) {n : Nat} (a : M R n) :
    a.transpose.map f=(a.map f).transpose := rfl

private theorem map_matrix_one (f : R →+* S) {n : Nat} :
    (1 : M R n).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]

private theorem map_matrix_zero (f : R →+* S) {n : Nat} :
    (0 : M R n).map f=0 := by
  ext i j
  simp [Matrix.map_apply]

@[simp] theorem map_projector (f : R →+* S) (h j : M R 8) (g : Fin 2) :
    (projector h j g).map f=projector (h.map f) (j.map f) g := by
  -- Use the matrix ring homomorphism so powers and finite sums map
  -- without expanding the 16-by-16 matrix products.
  unfold projector
  simp [Matrix.map_mul,Matrix.map_pow,apply_ite,
    map_matrix_add, map_matrix_sum, map_matrix_smul, map_matrix_transpose,
    map_matrix_one, map_matrix_zero]

theorem sample_map (f : R →+* S) (a : Data R) (g : Fin 2) (c d : R) :
    CrossCoefficient.mapSample f (sample a g c d)=sample (a.map f) g (f c) (f d) := by
  simp [CrossCoefficient.mapSample,sample,Data.map,Matrix.map_mul,map_matrix_transpose]

theorem data_map (f : R →+* S) (a : Data R) (g : Fin 2) (c d : R) :
    CrossCoefficient.mapData f (coefficientData a g c d)=
      coefficientData (a.map f) g (f c) (f d) := by
  simp [CrossCoefficient.mapData,coefficientData,sample_map,Data.map,Ref.map]

theorem row_map (f : R →+* S) (a : Data R) (g : Fin 2) (c d : R)
    (i : Fin 96) (k : Fin 160) :
    f (row a g c d i k)=row (a.map f) g (f c) (f d) i k := by
  simp [row,apply_ite,CrossCoefficient.map_pointRow,CrossCoefficient.map_rulingRow,
    CrossCoefficient.map_diagonalRow,sample_map,data_map]

theorem cubic_map (f : R →+* S) (a : Data R) (c d : R) :
    f (cubic a c d)=cubic (a.map f) (f c) (f d) := by
  simp [cubic,Data.map,map_matrix_sub]

def polyRow (a : Data R) (g : Fin 2) (i : Fin 96) (k : Fin 160) :
    MvPolynomial (Fin 2) R := row (a.map C) g (X 0) (X 1) i k

def polyCubic (a : Data R) : MvPolynomial (Fin 2) R :=
  cubic (a.map C) (X 0) (X 1)

theorem map_map_data {T : Type*} [CommRing T] (f : R →+* S) (h : S →+* T)
    (a : Data R) : (a.map f).map h=a.map (h.comp f) := by
  cases a
  rfl

theorem eval_polyRow (f : R →+* S) (a : Data R) (g : Fin 2) (c d : S)
    (i : Fin 96) (k : Fin 160) :
    eval ![c,d] (MvPolynomial.map f (polyRow a g i k))=
      row (a.map f) g c d i k := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyRow a g i k)=_
  rw [polyRow,row_map,map_map_data]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

theorem eval_polyCubic (f : R →+* S) (a : Data R) (c d : S) :
    eval ![c,d] (MvPolynomial.map f (polyCubic a))=
      cubic (a.map f) c d := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyCubic a)=_
  rw [polyCubic,cubic_map,map_map_data]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

def ofWitness (a : CrossRuling.Ref) : Ref F :=
  ⟨a.r,a.u,a.j0,a.j1,a.s,a.b⟩

def witness (o : Fin 2) : Data F :=
  ⟨ofWitness (CrossRuling.leftRef o),ofWitness (CrossRuling.rightRef o),
    CrossRuling.ell o/CrossRuling.A,CrossRuling.mu o/CrossRuling.A⟩

theorem cache_eq {n : Nat} (a : CrossRuling.M n) : CrossRuling.cache a=a := by
  ext i j
  simp [CrossRuling.cache,Array.getD,Fin.isLt]

theorem projector_witness (h j : M F 8) (g : Fin 2) :
    projector h j g=CrossRuling.projector h j g := by
  simp [projector,CrossRuling.projector,cache_eq,block,CrossRuling.block,
    kron,CrossRuling.kron,other,CrossRuling.other]

theorem sample_witness (o g : Fin 2) (i : Fin 20) :
    sample (witness o) g (CrossRuling.points o i).1 (CrossRuling.points o i).2=
      (CrossCoefficient.witness o g).sample i := by
  simp [sample,CrossCoefficient.witness,CrossRuling.sample,cache_eq,
    projector_witness,block,CrossRuling.block,kron,CrossRuling.kron,
    other,CrossRuling.other,witness,ofWitness,H,J,q]

theorem cubic_witness (o : Fin 2) (c d : F) :
    cubic (witness o) c d=RankWitnessCubic.Cross.cubic o c d := rfl

def rowIndex (i : Fin 1008) : Fin 96 :=
  if i.val<960 then Fin.ofNat 96 (i.val%48)
  else Fin.ofNat 96 (48+i.val-960)

def sampleIndex (i : Fin 1008) : Fin 20 :=
  if i.val<960 then Fin.ofNat 20 (i.val/48) else 0

def point (o : Fin 2) (i : Fin 1008) : Fin 2 → F :=
  let t := CrossRuling.points o (sampleIndex i)
  ![t.1,t.2]

theorem witness_row (o g : Fin 2) (i : Fin 1008) (k : Fin 160) :
    row (witness o) g (CrossRuling.points o (sampleIndex i)).1
      (CrossRuling.points o (sampleIndex i)).2 (rowIndex i) k=
        CrossCoefficient.operator (CrossCoefficient.witness o g) i k := by
  have hi := i.isLt
  unfold rowIndex sampleIndex
  by_cases h : i.val<960
  · rw [if_pos h,if_pos h]
    have hm : i.val%48<48 := Nat.mod_lt _ (by decide)
    have he : i.val%48<96 := by omega
    simp only [row,CrossCoefficient.operator,h,if_true,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hm]
    rw [sample_witness]
    congr 1
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_mod]
  · rw [if_neg h,if_neg h]
    have he : 48+i.val-960<96 := by omega
    have hl : ¬48+i.val-960<48 := by omega
    simp only [row,CrossCoefficient.operator,h,if_false,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hl]
    by_cases h' : i.val<976
    · have h'' : 48+i.val-960<64 := by omega
      simp only [h',h'',if_true]
      have ha : 48+i.val-960-48=i.val-960 := by omega
      rw [ha]
      rfl
    · have h'' : ¬48+i.val-960<64 := by omega
      simp only [h',h'',if_false]
      have ha : 48+i.val-960-64=i.val-976 := by omega
      rw [ha]
      rfl

-- At (1,0) the two orders give 48 and 646 modulo 1021.
theorem cubic_nonzero_witness : ∀ o : Fin 2,
    RankWitnessCubic.Cross.cubic o 1 0≠0 :=
  CrossRulingCubicNonvanishing.original_axis_cubic_nonzero

/-- Direct coefficient descent from the actual polynomial row
expressions. The characteristic-zero vector may have arbitrary
coefficients in K, not merely elements regular at the witness. -/
theorem kernel {K : Type*} [Field K]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (a : Data R) (o g : Fin 2) (ha : a.map s=witness o)
    (v : Fin 160 → K)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (polyRow a g i k)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj (polyRow a g)
    (polyCubic a) _ rowIndex (point o) _ _ v hv
  · intro hz
    have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_polyCubic,ha,cubic_witness,map_zero] at he
    exact cubic_nonzero_witness o he
  · intro i
    unfold point
    rw [eval_polyCubic,ha,cubic_witness]
    exact (RankWitnessCubic.Cross.all_points o (sampleIndex i)).1
  · intro w hw
    have hM : (CrossRuling.operator o g).mulVec w=0 := by
      funext i
      have he := hw i
      simp only [point,eval_polyRow,ha,witness_row,
        CrossCoefficient.witness_operator] at he
      exact he
    apply Closure.mulVec_zero_of_unit_det (CrossRuling.minor o g)
      (Ne.isUnit (CrossRuling.minor_nonzero o g)) w
    funext i
    exact congrFun hM (CrossRuling.selected i)

/-- The characteristic-zero reference data, with the exact definitions
already used in the physical source and the numerator proof. -/
noncomputable def physicalRef {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l : K) : Ref K :=
  ⟨PhysicalReference.refR b l,PhysicalReference.refU b l,
    PhysicalReference.refJ0 b l,PhysicalReference.refJ1 b l,
    PhysicalReference.refS b l,PhysicalReference.refB b l⟩

noncomputable def physicalData {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l m : K) : Data K :=
  ⟨physicalRef b l,physicalRef b m,l/b.physical.A,m/b.physical.A⟩

end Brent.Paper2.Nonlinear.CrossPolynomialOperator
