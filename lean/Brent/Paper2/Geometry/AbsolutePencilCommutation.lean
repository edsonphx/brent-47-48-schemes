import Brent.Paper2.Geometry.AbsoluteJointCover
import Brent.Paper2.Residual.ActualAggregateCommutation

/-! Descent of commutation from the explicit polynomial pair to the
actual absolute aggregate coordinate ring. First-mode operations are
linear combinations; the two other modes are common left/right
matrix factors. Invertibility is needed only for the chosen reference,
and follows from its original rational mark. -/
namespace Brent.Paper2.Geometry.AbsolutePencilCommutation
open scoped BigOperators
open Nonlinear Residual
open RelativeTransport RelativeFrame RelativeCommuteTransport
open AbsoluteRawDescent AbsoluteGraphDescent AbsoluteRankSeparation
open AbsoluteMarkedSpectra
noncomputable section

section Linear
variable {E : Type*} [Field E] [DecidableEq E]
abbrev Mat (E : Type*) := Matrix (Fin 8) (Fin 8) E

def slicesOf (T : Full (R:=E)) : Fin 8 → Mat E :=
  fun k i j => T k (pairCol (i,j))

theorem full_slicesOf (T : Full (R:=E)) : full (slicesOf T)=T := by
  ext k j
  change T k (pairCol (colPair j))=T k j
  rw [pairCol_colPair]

theorem slicesOf_full (T : Fin 8 → Mat E) : slicesOf (full T)=T := by
  funext k i j
  change T k (colPair (pairCol (i,j))).1 (colPair (pairCol (i,j))).2=T k i j
  rw [colPair_pairCol]

theorem full_injective : Function.Injective (full (R:=E)) :=
  Function.LeftInverse.injective slicesOf_full

theorem full_linear (W : Mat E) (T : Fin 8 → Mat E) :
    full (fun k => linear T (W k))=W*full T := by
  ext k j
  simp [full,linear,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]

/-- Exact two-mode action on the flattened 64-column index. No
64-by-64 inverse or determinant is computed. -/
theorem full_sandwich (L R : Mat E) (T : Fin 8 → Mat E) :
    full (fun k => L*T k*R)=full T*tensorColumns L.transpose R := by
  ext k j
  let a := (colPair j).1
  let b := (colPair j).2
  change (L*T k*R) a b=_
  rw [Matrix.mul_apply]
  simp only [full,tensorColumns,Matrix.mul_apply,Matrix.transpose_apply] at *
  calc
    _ = ∑ y : Fin 8, ∑ x : Fin 8, L a x*T k x y*R y b := by
      simp only [Finset.sum_mul]
    _ = ∑ x : Fin 8, ∑ y : Fin 8,
      T k x y*(L a x*R y b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [← Fintype.sum_prod_type]
      symm
      apply Fintype.sum_equiv columnEquiv
      intro p
      rfl

def unchangeMatrix : Mat E := fun i j =>
  (if i=j then 1 else 0)-(if i=6 ∧ j=7 then 3 else 0)

theorem unchange_matrix (T : Full (R:=E)) :
    unchange T=unchangeMatrix*T := by
  ext i j
  simp only [unchangeMatrix,Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib]
  by_cases h : i=6
  · subst i
    simp [unchange]
  · simp [unchange,h]

def undoMatrix (b : Receiving.GraphBase E) : Mat E :=
  redoMatrix (-(graphMatrix b*Receiving.inv (lowerGraph b)))
    (Receiving.inv (lowerGraph b))

theorem undo_matrix (b : Receiving.GraphBase E) (T : Full (R:=E)) :
    undoField b T=undoMatrix b*T := by
  ext i j
  fin_cases i <;>
    simp [undoField,undoMatrix,redoMatrix,stack,firstHalf,secondHalf,
      lo,hi,Matrix.mul_apply,Matrix.add_apply,Matrix.neg_apply,
      Fin.sum_univ_succ] <;> ring

variable [CharZero E]

def leftMode (b : Receiving.GraphBase E) : Mat E :=
  OriginalFrames.frame1 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)*
    Matrix.diagonal (leftScale b.A b.T b.s b.r)
def rightMode (b : Receiving.GraphBase E) : Mat E :=
  Matrix.diagonal (rightScale b.A b.T b.s b.r b.c)*
    (OriginalFrames.frame2 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).transpose

theorem diagonalWeight (b : Receiving.GraphBase E) :
    Matrix.diagonal (weight b.A b.T b.s b.r b.c)=
      tensorColumns (Matrix.diagonal (leftScale b.A b.T b.s b.r))
        (Matrix.diagonal (rightScale b.A b.T b.s b.r b.c)) := by
  ext i j
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    change weight b.A b.T b.s b.r b.c i=_
    rw [← pairCol_colPair i,weight_pair]
    simp [tensorColumns,colPair_pairCol]
  · have hc : colPair i≠colPair j := fun e => h (columnEquiv.injective e)
    by_cases ha : (colPair i).1=(colPair j).1
    · have hb : (colPair i).2≠(colPair j).2 := fun e => hc (Prod.ext ha e)
      simp [tensorColumns,Matrix.diagonal_apply,h,ha,hb]
    · simp [tensorColumns,Matrix.diagonal_apply,h,ha]

theorem raw_tensorColumns (b : Receiving.GraphBase E) (T : Full (R:=E)) :
    raw b.A b.T b.s b.r b.c T=
      OriginalFrames.frame0 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)*
        T*tensorColumns (leftMode b).transpose (rightMode b) := by
  unfold raw ungauge leftMode rightMode
  rw [Matrix.transpose_mul,Matrix.transpose_diagonal,← tensorColumns_mul]
  rw [← diagonalWeight]
  have h : rightFrame (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)=
      tensorColumns
        (OriginalFrames.frame1 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).transpose
        (OriginalFrames.frame2 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).transpose := rfl
  rw [← h]
  simp only [mul_assoc]

/-- Normalization of a pencil of commuting middle factors is
invariant under arbitrary common left/right factors once the actual
reference is a unit. The factors themselves need not be supplied as
separate unit hypotheses. -/
theorem sandwich_adjugates (L R X Y Z : Mat E)
    (hx : Commute X Z) (hy : Commute Y Z) (hxy : Commute X Y)
    (hd : (L*Z*R).det≠0) :
    Commute ((L*X*R)*(L*Z*R).adjugate)
      ((L*Y*R)*(L*Z*R).adjugate) := by
  have hL : L.det≠0 := by
    intro h
    apply hd
    rw [Matrix.det_mul,Matrix.det_mul,h,zero_mul,zero_mul]
  have hZ : Z.det≠0 := by
    intro h
    apply hd
    rw [Matrix.det_mul,Matrix.det_mul,h,mul_zero,zero_mul]
  have hR : R.det≠0 := by
    intro h
    apply hd
    rw [Matrix.det_mul,h,mul_zero]
  let Li := Receiving.inv L
  let Zi := Receiving.inv Z
  let Ri := Receiving.inv R
  have hI : Receiving.inv (L*Z*R)=Ri*Zi*Li := by
    apply Receiving.inv_of_right
    calc
      _ = L*Z*(R*Ri)*Zi*Li := by noncomm_ring
      _ = L*(Z*Zi)*Li := by rw [Receiving.inv_right _ hR,one_mul]; noncomm_ring
      _ = _ := by rw [Receiving.inv_right _ hZ,mul_one,Receiving.inv_right _ hL]
  have hAdj : (L*Z*R).adjugate=(L*Z*R).det • Receiving.inv (L*Z*R) := by
    calc
      _ = ((L*Z*R).adjugate*(L*Z*R))*Receiving.inv (L*Z*R) := by
        rw [mul_assoc,Receiving.inv_right _ hd,mul_one]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have hnorm (P : Mat E) :
      (L*P*R)*(L*Z*R).adjugate=(L*Z*R).det • (L*P*Zi*Li) := by
    rw [hAdj,Matrix.mul_smul,hI]
    congr 1
    calc
      _ = L*P*(R*Ri)*Zi*Li := by noncomm_ring
      _ = _ := by rw [Receiving.inv_right _ hR,mul_one]
  have hXZ := commute_inverse_of_units X Z Zi
    (Receiving.inv_right _ hZ) (Receiving.inv_left _ hZ) hx
  have hYZ := commute_inverse_of_units Y Z Zi
    (Receiving.inv_right _ hZ) (Receiving.inv_left _ hZ) hy
  have hmid : Commute (X*Zi) (Y*Zi) :=
    (hxy.mul_right hXZ).mul_left (hYZ.symm.mul_right (Commute.refl Zi))
  rw [hnorm,hnorm]
  show _*_= _*_
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  calc
    _ = L*(X*Zi)*(Li*L)*(Y*Zi)*Li := by noncomm_ring
    _ = L*((X*Zi)*(Y*Zi))*Li := by rw [Receiving.inv_left _ hL,mul_one,mul_assoc L]
    _ = L*((Y*Zi)*(X*Zi))*Li := by rw [hmid.eq]
    _ = L*(Y*Zi)*(Li*L)*(X*Zi)*Li := by rw [Receiving.inv_left _ hL,mul_one,mul_assoc L]
    _ = _ := by noncomm_ring

end Linear

section Actual
open AbsoluteTransverseImage (K referenceBase relative Cphysical Cmap Cideal)
open AbsoluteAggregates
open ActualAggregateCommutation (pol)
open MarkedSpectral

def intoField : A →+* K :=
  Ideal.Quotient.lift Cideal Cmap.toRingHom (fun _ h => h)

theorem intoField_injective : Function.Injective intoField := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : a-b ∈ Cideal := by
    change Cmap (a-b)=0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk Cideal a-Ideal.Quotient.mk Cideal b=0
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

theorem entry_field (g : Fin 2) (k i j : Fin 8) :
    intoField (entry g k i j)=AbsoluteTransverseImage.Centries (g,k,i,j) := by
  simp [intoField,entry,Cmap,evaluation,outputs]

def b := referenceBase
def v := OriginalFrames.graphModuli b.A b.T b.s b.r b.c
def left : Mat K := frameInv1.map (algebraMap Rat K)*leftMode b
def right : Mat K := rightMode b*frameInv2.transpose.map (algebraMap Rat K)
def W : Mat K := frameInv0.map (algebraMap Rat K)*OriginalFrames.frame0 v*
  undoMatrix b*unchangeMatrix

def middle (g : Fin 2) (k : Fin 8) : Mat K :=
  linear (fun j => (pol g j).map AbsoluteTransverseImage.emb) (W k)
def refField (g : Fin 2) : Mat K :=
  (ActualAggregateCommutation.ref g).map AbsoluteTransverseImage.emb

theorem relative_full (g : Fin 2) :
    relative g=full (fun k => (RelativeActualTensor.pair g k).map
      AbsoluteTransverseImage.emb) := by
  ext k j
  unfold relative relativeEntries RelativeActualTensor.pair
  have h := RelativePairChart.map_pair MvPowerSeries.C RelativeTarget.solution
    RelativeAugmentedChart.x g k
  exact congrArg (fun M => AbsoluteTransverseImage.emb
    (M (colPair j).1 (colPair j).2)) h

theorem middle_commutes (g : Fin 2) (i j : Fin 8) :
    Commute (middle g i) (middle g j) := by
  apply linear_commutes
  intro a b
  show _*_= _*_
  rw [← Matrix.map_mul,← Matrix.map_mul,(ActualAggregateCommutation.pol_comm g a b).eq]

theorem slice_field (g : Fin 2) (k : Fin 8) :
    (slice g k).map intoField=left*middle g k*(refField g*right) := by
  have hc (r : Rat) : intoField (algebraMap Rat A r)=algebraMap Rat K r := by
    change Cmap (MvPolynomial.C r)=_
    simp
  have hraw : full (fun k i j => intoField (entry g k i j))=
      raw b.A b.T b.s b.r b.c (Cphysical g) := by
    ext k j
    rw [full,entry_field]
    change raw b.A b.T b.s b.r b.c (Cphysical g) k
      (pairCol (colPair j))=_
    rw [pairCol_colPair]
  have hf : full (fun k => (slice g k).map intoField)=
      frameInv0.map (algebraMap Rat K)*
        raw b.A b.T b.s b.r b.c (Cphysical g)*
        tensorColumns (frameInv1.map (algebraMap Rat K)).transpose
          (frameInv2.transpose.map (algebraMap Rat K)) := by
    have he : (fun k => (slice g k).map intoField)=
        fun k => frameInv1.map (algebraMap Rat K)*
          linear (fun l i j => intoField (entry g l i j))
            ((frameInv0.map (algebraMap Rat K)) k)*
          frameInv2.transpose.map (algebraMap Rat K) := by
      funext k
      simp only [slice,linear,Matrix.map_mul,Matrix.map_sum,Matrix.map_smul,
        Matrix.map_apply,hc]
      rfl
    rw [he,full_sandwich,full_linear,hraw]
  have hrel : relative g=full (fun k =>
      (pol g k).map AbsoluteTransverseImage.emb*refField g) := by
    rw [relative_full]
    congr 1
    funext k
    rw [ActualAggregateCommutation.pair_pol,Matrix.map_mul]
    rfl
  have hmix : W*relative g=full (fun k => middle g k*refField g) := by
    rw [hrel,← full_linear]
    apply congrArg full
    funext k
    exact (linear_mul _ _ _).symm
  have hcanon : full (fun k => (slice g k).map intoField)=
      full (fun k => left*middle g k*(refField g*right)) := by
    calc
      _ = _ := hf
      _ = (W*relative g)*tensorColumns left.transpose right := by
        rw [raw_tensorColumns,Cphysical,undoReceiver,undo_matrix,unchange_matrix]
        simp only [W,left,right,Matrix.transpose_mul,Matrix.transpose_transpose,
          ← tensorColumns_mul,← mul_assoc]
      _ = full (fun k => middle g k*refField g)*tensorColumns left.transpose right := by
        rw [hmix]
      _ = _ := by
        rw [← full_sandwich]
        congr 1
        funext k
        simp only [mul_assoc]
  exact congrFun (full_injective hcanon) k

def refMiddle (g : Fin 2) : Mat K :=
  if g=0 then middle g 0+2 • middle g 1 else middle g 4+2 • middle g 5
def numMiddle (g : Fin 2) : Mat K :=
  if g=0 then middle g 2+3 • middle g 3 else middle g 6+3 • middle g 7

theorem ref_field (g : Fin 2) :
    (ref g).map intoField=left*refMiddle g*(refField g*right) := by
  fin_cases g <;>
    simp only [ref,refMiddle,Fin.reduceEq,if_true,if_false,Matrix.map_add,
      Matrix.map_smul,slice_field,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,map_ofNat]

theorem num_field (g : Fin 2) :
    (num g).map intoField=left*numMiddle g*(refField g*right) := by
  fin_cases g <;>
    simp only [num,numMiddle,Fin.reduceEq,if_true,if_false,Matrix.map_add,
      Matrix.map_smul,slice_field,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,map_ofNat]

theorem ref_field_nonzero (hr : ActualPhysicalClosure.ReceivingCompatible) (g : Fin 2) :
    ((ref g).map intoField).det≠0 := by
  intro hz
  have h : intoField (ref g).det=0 := by
    rw [RingHom.map_det]
    exact hz
  have hzero : (ref g).det=0 :=
    intoField_injective (by simpa using h)
  apply refMark_det g
  rw [← ref_mark hr g,← RingHom.map_det,hzero,map_zero]

theorem raw_commutes (hr : ActualPhysicalClosure.ReceivingCompatible)
    (g : Fin 2) (k : Fin 8) :
    Commute (num g*(ref g).adjugate) (slice g k*(ref g).adjugate) := by
  have hRef (i : Fin 8) : Commute (middle g i) (refMiddle g) := by
    fin_cases g <;> simp only [refMiddle,Fin.reduceEq,if_true,if_false] <;>
      exact (middle_commutes _ _ _).add_right
        (Receiving.DonorCompatibility.commute_smul _ _ _ (middle_commutes _ _ _))
  have hNum (i : Fin 8) : Commute (middle g i) (numMiddle g) := by
    fin_cases g <;> simp only [numMiddle,Fin.reduceEq,if_true,if_false] <;>
      exact (middle_commutes _ _ _).add_right
        (Receiving.DonorCompatibility.commute_smul _ _ _ (middle_commutes _ _ _))
  have hX : Commute (numMiddle g) (refMiddle g) := by
    apply Commute.symm
    fin_cases g <;> simp only [numMiddle,Fin.reduceEq,if_true,if_false] <;>
      exact (hRef _).symm.add_right
        (Receiving.DonorCompatibility.commute_smul _ _ _ (hRef _).symm)
  have hY := hRef k
  have hXY := (hNum k).symm
  have hd := ref_field_nonzero hr g
  rw [ref_field] at hd
  have h := sandwich_adjugates left (refField g*right)
    (numMiddle g) (middle g k) (refMiddle g) hX hY hXY hd
  rw [← num_field,← slice_field,← ref_field] at h
  apply Matrix.ext
  intro i j
  apply intoField_injective
  change ((_ * _).map intoField) i j=((_ * _).map intoField) i j
  have ha : (ref g).adjugate.map intoField = ((ref g).map intoField).adjugate :=
    intoField.map_adjugate _
  simp only [Matrix.map_mul,ha]
  exact congrFun (congrFun h.eq i) j

end Actual
end
end Brent.Paper2.Geometry.AbsolutePencilCommutation
