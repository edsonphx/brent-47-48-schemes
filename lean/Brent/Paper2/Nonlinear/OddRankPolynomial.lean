import Brent.Paper2.Nonlinear.OddRankInterfaces
import Brent.Paper2.Nonlinear.OddRulingCoefficient
import Brent.Paper2.Nonlinear.PolynomialRankTransfer

/-! The final odd operator as polynomial rows over a common ring.
Rows 0..103 are on the cubic; rows 104..167 are on the actual
normalized boundary quadratic with d=d0+d1*c; the other rows
are constant coefficient equations. No modular point is lifted. -/
namespace Brent.Paper2.Nonlinear.OddRankPolynomial
open scoped BigOperators
open MvPolynomial
open CrossPolynomialOperator (Ref M H J q block kron)
noncomputable section
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

structure Data (R : Type*) where
  left : Ref R
  right : Ref R
  om : M R 8
  p : R
  l : R
  m : R
  el : R
  em : R
  d0 : R
  d1 : R
  bs : R
  bt : R

def Data.map (f : R →+* S) (a : Data R) : Data S :=
  ⟨a.left.map f,a.right.map f,a.om.map f,f a.p,f a.l,f a.m,
    f a.el,f a.em,f a.d0,f a.d1,f a.bs,f a.bt⟩

theorem map_map (f : R →+* S) (h : S →+* T) (a : Data R) :
    (a.map f).map h=a.map (h.comp f) := by
  cases a
  rfl

def comm (a : M R 4) : M R 16 := kron a 1-kron 1 a.transpose

def sample (a : Data R) (c d : R) : OddRulingCoefficient.Sample R :=
  let j := J a.left c
  let js := J a.right d
  let A := H a.right d*j
  let B := H a.left c*js
  ⟨fun g => kron (block A g) 1,
    fun g => comm (block A g)*kron 1 (block j g).transpose,
    fun g => comm (block B g)*kron 1 (block js g).transpose,
    fun ch n => (if ch=0 then j*A^n else js*B^n).transpose,
    q a.right d,c,d⟩

def rulingM (a : Data R) (right quadratic : Bool) (g : Fin 2) : M R 4 :=
  let r := if right then a.right.r else a.left.r
  let x := if right then a.m else a.l
  ((if quadratic then 1 else 1+a.p*x)*SmallDet.det4 (block r g)) •
    block (r.transpose*a.om) g

def rulingRow (a : Data R) (quadratic : Bool) (i : Fin 32) (j : Fin 448) : R :=
  let g := i.val/16
  let ch := j.val/112%2
  let k := j.val/16%7
  let row := Fin.ofNat 4 (i.val/4)
  let col := Fin.ofNat 4 i.val
  let t := Fin.ofNat 4 (j.val/4)
  if g≠j.val/224 ∨ col≠Fin.ofNat 4 j.val then 0
  else if ch=0 ∧ k=(if quadratic then 2 else 5) then
    rulingM a false quadratic (Fin.ofNat 2 g) row t
  else if ch=1 ∧ k=(if quadratic then 4 else 5) then
    -(rulingM a true quadratic (Fin.ofNat 2 g) row t)
  else 0

def row (a : Data R) (c d : R) (i : Fin 296) (j : Fin 448) : R :=
  if i.val<104 then
    OddRulingCoefficient.pointRow (sample a c d) (Fin.ofNat 104 i.val) j
  else if i.val<168 then
    OddJetCoefficient.evalRow c (a.d0+a.d1*c) (Fin.ofNat 64 (i.val-104)) j false
  else if i.val<232 then
    OddJetCoefficient.evalRow a.em (-a.el) (Fin.ofNat 64 (i.val-168)) j true
  else if i.val<264 then rulingRow a false (Fin.ofNat 32 (i.val-232)) j
  else rulingRow a true (Fin.ofNat 32 (i.val-264)) j

def equation (a : Data R) (c d : R) (i : Fin 296) : R :=
  if i.val<104 then
    CrossPolynomialOperator.cubic (⟨a.left,a.right,0,0⟩ :
      CrossPolynomialOperator.Data R) c d
  else if i.val<168 then c^2+a.bs*c+a.bt
  else c

private theorem matrix_sub_map (f : R →+* S) {n : Nat} (A B : M R n) :
    (A-B).map f=A.map f-B.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.sub_apply]

private theorem matrix_one_map (f : R →+* S) {n : Nat} :
    (1 : M R n).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]

private theorem matrix_transpose_map (f : R →+* S) {n : Nat} (A : M R n) :
    A.transpose.map f=(A.map f).transpose := rfl

private theorem matrix_smul_map (f : R →+* S) {n : Nat} (x : R) (A : M R n) :
    (x • A).map f=f x • A.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]

@[simp] theorem comm_map (f : R →+* S) (A : M R 4) :
    (comm A).map f=comm (A.map f) := by
  simp [comm,matrix_sub_map,matrix_one_map,matrix_transpose_map]

theorem sample_map (f : R →+* S) (a : Data R) (c d : R) :
    OddRulingCoefficient.mapSample f (sample a c d)=sample (a.map f) (f c) (f d) := by
  simp [OddRulingCoefficient.mapSample,sample,Data.map,Matrix.map_mul,
    Matrix.map_pow,matrix_transpose_map,matrix_one_map,
    apply_ite (fun A : M R 8 => A.map f)]

theorem rulingM_map (f : R →+* S) (a : Data R) (right quadratic : Bool) (g : Fin 2) :
    (rulingM a right quadratic g).map f=rulingM (a.map f) right quadratic g := by
  cases right <;> cases quadratic <;>
    simp [rulingM,Data.map,Ref.map,matrix_smul_map,Matrix.map_mul,matrix_transpose_map]

theorem rulingRow_map (f : R →+* S) (a : Data R) (quadratic : Bool)
    (i : Fin 32) (j : Fin 448) :
    f (rulingRow a quadratic i j)=rulingRow (a.map f) quadratic i j := by
  have hL (g : Fin 2) (u v : Fin 4) :
      f (rulingM a false quadratic g u v)=
        rulingM (a.map f) false quadratic g u v :=
    congrFun (congrFun (rulingM_map f a false quadratic g) u) v
  have hR (g : Fin 2) (u v : Fin 4) :
      f (rulingM a true quadratic g u v)=
        rulingM (a.map f) true quadratic g u v :=
    congrFun (congrFun (rulingM_map f a true quadratic g) u) v
  simp only [rulingRow,apply_ite (f : R → S),hL,hR,map_zero,map_neg]

theorem row_map (f : R →+* S) (a : Data R) (c d : R) (i : Fin 296) (j : Fin 448) :
    f (row a c d i j)=row (a.map f) (f c) (f d) i j := by
  simp only [row,apply_ite (f : R → S),OddRulingCoefficient.map_pointRow,sample_map,
    OddJetCoefficient.map_evalRow,rulingRow_map,Data.map,map_add,map_mul,map_neg]

theorem equation_map (f : R →+* S) (a : Data R) (c d : R) (i : Fin 296) :
    f (equation a c d i)=equation (a.map f) (f c) (f d) i := by
  simp only [equation,apply_ite (f : R → S),CrossPolynomialOperator.cubic_map,
    CrossPolynomialOperator.Data.map,Data.map,map_add,map_mul,map_pow,map_zero]

def polyRow (a : Data R) (i : Fin 296) (j : Fin 448) : MvPolynomial (Fin 2) R :=
  row (a.map C) (X 0) (X 1) i j

def polyEquation (a : Data R) (i : Fin 296) : MvPolynomial (Fin 2) R :=
  equation (a.map C) (X 0) (X 1) i

theorem eval_row (f : R →+* S) (a : Data R) (c d : S)
    (i : Fin 296) (j : Fin 448) :
    eval ![c,d] (MvPolynomial.map f (polyRow a i j))=row (a.map f) c d i j := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyRow a i j)=_
  rw [polyRow,row_map,map_map]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

theorem eval_equation (f : R →+* S) (a : Data R) (c d : S) (i : Fin 296) :
    eval ![c,d] (MvPolynomial.map f (polyEquation a i))=equation (a.map f) c d i := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyEquation a i)=_
  rw [polyEquation,equation_map,map_map]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

theorem map_polyRow (f : R →+* S) (a : Data R) (i : Fin 296) (j : Fin 448) :
    MvPolynomial.map f (polyRow a i j)=polyRow (a.map f) i j := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyRow,row_map,map_map,hf,←map_map]
  simp [polyRow]

theorem map_polyEquation (f : R →+* S) (a : Data R) (i : Fin 296) :
    MvPolynomial.map f (polyEquation a i)=polyEquation (a.map f) i := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyEquation,equation_map,map_map,hf,←map_map]
  simp [polyEquation]

end
end Brent.Paper2.Nonlinear.OddRankPolynomial
