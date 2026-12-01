import Brent.Paper2.Geometry.AbsoluteRecoveredFactors
import Brent.Paper2.Geometry.AbsoluteRankSeparation
import Brent.Paper2.Residual.RelativeActualTensor

/-! All normalized raw slices are in one common conjugate of the
polynomial algebra of the actual relative generator. This establishes
commutation on the absolute image before passage to either root tower. -/
namespace Brent.Paper2.Geometry.AbsolutePencilBinding
open scoped BigOperators
open Residual Nonlinear RelativeTransport AbsoluteTransverseImage
open AbsoluteRawDescent AbsoluteRankSeparation AbsoluteMarkedSpectra
open AbsoluteGraphDescent
noncomputable section

def image : A →+* K :=
  Ideal.Quotient.lift Cideal Cmap.toRingHom (fun _ h => h)

theorem image_injective : Function.Injective image := by
  intro x y h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply sub_eq_zero.mp
  rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  change Cmap (p-q)=0
  exact sub_eq_zero.mpr h

theorem image_entry (g : Fin 2) (k i j : Fin 8) :
    image (entry g k i j)=Centries (g,k,i,j) := by
  simp [image,entry,Cmap,AbsoluteAggregates.evaluation,AbsoluteAggregates.outputs]

def f : Rat →+* K := emb.comp (RelativeTarget.solution.comp MvPowerSeries.C)
def x : Fin 176 → K := emb ∘ RelativeTarget.solution ∘ RelativeAugmentedChart.x

def T (g : Fin 2) (k : Fin 8) : M K := RelativePairChart.pair f x g k
def G (g : Fin 2) : M K := RelativePairChart.gen f x g
def B (g : Fin 2) : M K := RelativePairChart.ref f x g

theorem relative_full (g : Fin 2) : relative g=full (T g) := by
  ext i j
  change emb (AbsoluteAggregates.relativeEntries
    (g,i,(colPair j).1,(colPair j).2))=_
  unfold AbsoluteAggregates.relativeEntries
  rw [← Matrix.map_apply,RelativePairChart.map_pair,← Matrix.map_apply,
    RelativePairChart.map_pair]
  rfl

def undoMatrix (b : Receiving.GraphBase K) : M K :=
  let N := Receiving.inv (RelativeFrame.lowerGraph b)
  fun i j => if i.val<4 then
      if j.val<4 then if i=j then 1 else 0
      else (RelativeFrame.graphMatrix b*N) (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else if j.val<4 then 0
      else N (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def unchangeMatrix : M K := fun i j =>
  (if i=j then 1 else 0)-(if i=6 ∧ j=7 then 3 else 0)

theorem unchange_matrix (U : Full (R:=K)) :
    unchange U=unchangeMatrix*U := by
  ext i j
  fin_cases i <;> simp [unchange,unchangeMatrix,Matrix.mul_apply,
    Fin.sum_univ_succ] <;> ring

theorem undo_matrix (b : Receiving.GraphBase K) (U : Full (R:=K)) :
    undoField b U=undoMatrix b*U := by
  ext i j
  fin_cases i <;> simp [undoField,undoMatrix,RelativeFrame.stack,
    firstHalf,secondHalf,lo,hi,Matrix.mul_apply,Matrix.add_apply,
    Fin.sum_univ_succ] <;> ring

local notation "β" => referenceBase
def v := OriginalFrames.graphModuli β.A β.T β.s β.r β.c
def W : M K := (MarkedSpectral.frameInv0.map (algebraMap Rat K))*
  OriginalFrames.frame0 v*undoMatrix β*unchangeMatrix
def L : M K := (MarkedSpectral.frameInv1.map (algebraMap Rat K))*
  OriginalFrames.frame1 v*Matrix.diagonal (leftScale β.A β.T β.s β.r)
def R : M K := Matrix.diagonal (rightScale β.A β.T β.s β.r β.c)*
  (OriginalFrames.frame2 v).transpose*
  (MarkedSpectral.frameInv2.transpose.map (algebraMap Rat K))

/-- General three-mode flattening identity on the original index
equivalence, with no rank or invertibility premise. -/
theorem flatten_transform (D E F : M K) (U : Fin 8 → M K) :
    D*full U*tensorColumns E.transpose F =
      full (fun k => E*(∑ l : Fin 8,D k l • U l)*F) := by
  ext k j
  obtain ⟨a,b⟩ := colPair j
  have hj : pairCol (a,b)=j := by
    rw [← pairCol_colPair j]
    congr
    exact ‹colPair j = (a,b)›.symm
  subst j
  simp only [Matrix.mul_apply,full,tensorColumns,Matrix.transpose_apply,
    colPair_pairCol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [show (∑ q : Fin 64,
      (∑ l : Fin 8,D k l*U l (Fin.ofNat 8 (q.val/8)) (Fin.ofNat 8 q.val)) *
        (E a (colPair q).1*F (colPair q).2 b)) =
      ∑ q : Fin 8 × Fin 8,
        (∑ l : Fin 8,D k l*U l q.1 q.2)*(E a q.1*F q.2 b) by
    apply Fintype.sum_equiv columnEquiv
    intro q
    rfl]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem raw_right :
    Matrix.diagonal (weight β.A β.T β.s β.r β.c)*rightFrame v =
      tensorColumns
        (OriginalFrames.frame1 v*Matrix.diagonal
          (leftScale β.A β.T β.s β.r)).transpose
        (Matrix.diagonal (rightScale β.A β.T β.s β.r β.c)*
          (OriginalFrames.frame2 v).transpose) := by
  ext i j
  rw [Matrix.diagonal_mul]
  have h := weight_pair β.A β.T β.s β.r β.c (colPair i).1 (colPair i).2
  rw [show pairCol ((colPair i).1,(colPair i).2)=i from pairCol_colPair i] at h
  simp only [h,rightFrame,tensorColumns,Matrix.transpose_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

def rawSlice (g : Fin 2) (k : Fin 8) : M K :=
  fun i j => Centries (g,k,i,j)

theorem raw_flat (g : Fin 2) :
    full (rawSlice g)=OriginalFrames.frame0 v*undoMatrix β*unchangeMatrix*
      full (T g)*tensorColumns
        (OriginalFrames.frame1 v*Matrix.diagonal
          (leftScale β.A β.T β.s β.r)).transpose
        (Matrix.diagonal (rightScale β.A β.T β.s β.r β.c)*
          (OriginalFrames.frame2 v).transpose) := by
  have h : full (rawSlice g)=raw β.A β.T β.s β.r β.c (Cphysical g) := by
    ext i j
    change raw β.A β.T β.s β.r β.c (Cphysical g) i
      (pairCol (colPair j))=_
    rw [pairCol_colPair]
  rw [h,Cphysical,undoReceiver,undo_matrix,unchange_matrix,relative_full]
  simp only [raw,ungauge,← raw_right,v]
  noncomm_ring

theorem raw_slice (g : Fin 2) (k : Fin 8) :
    rawSlice g k=
      (OriginalFrames.frame1 v*Matrix.diagonal (leftScale β.A β.T β.s β.r))*
      (∑ l : Fin 8,(OriginalFrames.frame0 v*undoMatrix β*unchangeMatrix) k l • T g l)*
      (Matrix.diagonal (rightScale β.A β.T β.s β.r β.c)*
        (OriginalFrames.frame2 v).transpose) := by
  have h := raw_flat g
  rw [flatten_transform] at h
  ext i j
  have he := congrArg (fun z : Full (R:=K) => z k (pairCol (i,j))) h
  simpa only [full,colPair_pairCol] using he

theorem image_slice (g : Fin 2) (k : Fin 8) :
    (slice g k).map image=L*(∑ l : Fin 8,W k l • T g l)*R := by
  have he : (slice g k).map image=
      (MarkedSpectral.frameInv1.map (algebraMap Rat K))*
        (∑ l : Fin 8,(algebraMap Rat K (MarkedSpectral.frameInv0 k l)) • rawSlice g l)*
        (MarkedSpectral.frameInv2.transpose.map (algebraMap Rat K)) := by
    simp [slice,Matrix.map_mul,Matrix.map_sum,Matrix.map_smul,Matrix.map_map,
      image_entry,rawSlice,image,AlgHom.commutes]
  rw [he]
  simp_rw [raw_slice]
  unfold L R W
  simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul,Matrix.mul_assoc,Matrix.mul_apply]
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  -- All sums are finite. Rearrange only the two first-mode summations.
  simp only [Finset.sum_mul,Finset.mul_sum]
  ring

def polynomial (g : Fin 2) (k : Fin 8) : M K :=
  ∑ l : Fin 4, RelativePairChart.weight f x g k l •
    G g^(2*l.val+RationalAnchor.parity k)

theorem T_factor (g : Fin 2) (k : Fin 8) :
    T g k=polynomial g k*B g := by
  simp [T,RelativePairChart.pair,polynomial,G,B,Finset.sum_mul,Matrix.smul_mul]

def mixed (g : Fin 2) (k : Fin 8) : M K :=
  ∑ l : Fin 8,W k l • polynomial g l

theorem mixed_commute (g : Fin 2) (i j : Fin 8) :
    Commute (mixed g i) (mixed g j) := by
  apply RelativeCommuteTransport.linear_commutes
  intro k l
  unfold polynomial
  apply Finset.commute_sum_left
  intro a ha
  apply Finset.commute_sum_right
  intro b hb
  exact ((Commute.refl (G g)).pow_pow _ _).smul_left _ |>.smul_right _

theorem image_slice_factor (g : Fin 2) (k : Fin 8) :
    (slice g k).map image=L*mixed g k*(B g*R) := by
  rw [image_slice]
  simp_rw [T_factor]
  simp only [Matrix.smul_mul,← Finset.sum_mul,mixed]
  noncomm_ring

def mixedRef (g : Fin 2) : M K :=
  if g=0 then mixed g 0+2•mixed g 1 else mixed g 4+2•mixed g 5

def mixedNum (g : Fin 2) : M K :=
  if g=0 then mixed g 2+3•mixed g 3 else mixed g 6+3•mixed g 7

theorem image_ref (g : Fin 2) :
    (ref g).map image=L*mixedRef g*(B g*R) := by
  fin_cases g <;> simp [ref,mixedRef,Matrix.map_add,Matrix.map_smul,image_slice_factor,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem image_num (g : Fin 2) :
    (num g).map image=L*mixedNum g*(B g*R) := by
  fin_cases g <;> simp [num,mixedNum,Matrix.map_add,Matrix.map_smul,image_slice_factor,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem ref_det_ne (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)
    (g : Fin 2) : ((ref g).map image).det≠0 := by
  intro h
  rw [← RingHom.map_det] at h
  have h0 := image_injective (h.trans (map_zero image).symm)
  have h1 := congrArg (rho hr) h0
  rw [RingHom.map_det,ref_mark hr,map_zero] at h1
  exact refMark_det g h1

theorem normalized_commute (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)
    (g : Fin 2) (k : Fin 8) :
    Commute ((num g).map image*Receiving.inv ((ref g).map image))
      ((slice g k).map image*Receiving.inv ((ref g).map image)) := by
  have hd := ref_det_ne hr g
  rw [image_ref] at hd
  simp only [Matrix.det_mul,mul_ne_zero_iff] at hd
  have hL := hd.1.1
  have hD := hd.1.2
  have hR := hd.2
  let Li := Receiving.inv L
  let Di := Receiving.inv (mixedRef g)
  let Ri := Receiving.inv (B g*R)
  have hI : Receiving.inv ((ref g).map image)=Ri*Di*Li := by
    apply Receiving.inv_of_left
    rw [image_ref]
    calc
      _ = Ri*Di*(Li*L)*mixedRef g*(B g*R) := by noncomm_ring
      _ = Ri*(Di*mixedRef g)*(B g*R) := by rw [Receiving.inv_left _ hL]; noncomm_ring
      _ = 1 := by rw [Receiving.inv_left _ hD,Matrix.mul_one,Receiving.inv_left _ hR]
  have hN (Q : M K) : (L*Q*(B g*R))*(Ri*Di*Li)=L*(Q*Di)*Li := by
    calc
      _ = L*Q*((B g*R)*Ri)*Di*Li := by noncomm_ring
      _ = _ := by rw [Receiving.inv_right _ hR]; noncomm_ring
  have h1 : Commute (mixedNum g) (mixedRef g) := by
    fin_cases g <;> simp only [mixedNum,mixedRef,if_true,if_false] <;>
      exact ((mixed_commute _ _ _).add_right
        ((mixed_commute _ _ _).smul_right _)).add_left
        (((mixed_commute _ _ _).add_right
          ((mixed_commute _ _ _).smul_right _)).smul_left _)
  have h2 : Commute (mixed g k) (mixedRef g) := by
    fin_cases g <;> simp only [mixedRef,if_true,if_false] <;>
      exact (mixed_commute _ _ _).add_right ((mixed_commute _ _ _).smul_right _)
  have h3 : Commute (mixedNum g) (mixed g k) := by
    fin_cases g <;> simp only [mixedNum,if_true,if_false] <;>
      exact (mixed_commute _ _ _).add_left ((mixed_commute _ _ _).smul_left _)
  have h4 := RelativeCommuteTransport.commute_inverse_of_units
    (mixedNum g) (mixedRef g) Di (Receiving.inv_right _ hD) (Receiving.inv_left _ hD) h1
  have h5 := RelativeCommuteTransport.commute_inverse_of_units
    (mixed g k) (mixedRef g) Di (Receiving.inv_right _ hD) (Receiving.inv_left _ hD) h2
  have h6 : Commute (mixedNum g*Di) (mixed g k*Di) :=
    (h3.mul_right h4).mul_left (h5.symm.mul_right (Commute.refl Di))
  rw [image_num,image_slice_factor,hI,hN,hN]
  show _=_
  calc
    _ = L*(mixedNum g*Di)*(Li*L)*(mixed g k*Di)*Li := by noncomm_ring
    _ = L*((mixedNum g*Di)*(mixed g k*Di))*Li := by rw [Receiving.inv_left _ hL]; noncomm_ring
    _ = L*((mixed g k*Di)*(mixedNum g*Di))*Li := by rw [h6.eq]
    _ = L*(mixed g k*Di)*(Li*L)*(mixedNum g*Di)*Li := by rw [Receiving.inv_left _ hL]; noncomm_ring
    _ = _ := by noncomm_ring

/-- Polynomial identity on the actual quotient. Hence the relation
continues to hold even on the common cover without assuming it is
a field. -/
theorem adjugate_commute (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)
    (g : Fin 2) (k : Fin 8) :
    Commute (generator g) (slice g k*(ref g).adjugate) := by
  show _=_
  apply Matrix.ext
  intro i j
  apply image_injective
  have h := normalized_commute hr g k
  let D := (ref g).map image
  have hd := ref_det_ne hr g
  have ha : D.adjugate=D.det • Receiving.inv D := by
    calc
      D.adjugate = D.adjugate*(D*Receiving.inv D) := by rw [Receiving.inv_right _ hd,Matrix.mul_one]
      _ = (D.adjugate*D)*Receiving.inv D := by noncomm_ring
      _ = D.det • Receiving.inv D := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have hc : Commute ((num g).map image*D.adjugate) ((slice g k).map image*D.adjugate) := by
    rw [ha,Matrix.mul_smul,Matrix.mul_smul]
    exact (h.smul_left _).smul_right _
  have hgen : Commute ((generator g).map image) ((slice g k*(ref g).adjugate).map image) := by
    simp only [generator,Matrix.map_smul,Matrix.map_mul,Matrix.adjugate_map]
    exact hc.smul_left _
  exact congrArg (fun N : M K => N i j) hgen.eq

end
end Brent.Paper2.Geometry.AbsolutePencilBinding
