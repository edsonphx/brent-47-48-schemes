import Brent.Paper2.Ambient.FixedCoreTuple

/-! Exact off-shell residual identity, with no assumptions on the
core tuple or the coefficient ring beyond the rational algebra map.
Only the fixed marked base is used in this module. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding
open scoped BigOperators

variable {R : Type*} [CommRing R]

def termEntry (p : Decomposition R Vertex Term48) (s : Term48) (e : Large) : R :=
  p.u s (entry e.1)*p.v s (entry e.2.1)*p.w s (entry e.2.2)

def coreTerm (x : Tuple R) (s : Fin 16) (e : Small) : R :=
  x (s,.u,e.1)*x (s,.v,e.2.1)*x (s,.w,e.2.2)

theorem sum_labels (H : Term48 → R) (h : ∀ s, s∉Set.range labels → H s=0) :
    (∑ s, H s) = ∑ j : Fin 16, H (labels j) := by
  classical
  calc
    _ = ∑ s ∈ Finset.univ.image labels, H s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      apply h s
      rintro ⟨j,rfl⟩
      exact hs (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    _ = _ := by rw [Finset.sum_image (fun _ _ _ _ he => labels_injective he)]

theorem scaled_product (f : Rat →+* R) (s : Fin 16) :
    f (scale2 s)*f (scale0 s)*f (scale1 s)=1 := by
  calc
    _ = f (scale0 s*scale1 s*scale2 s) := by simp only [map_mul]; ring
    _ = 1 := by rw [scale_product,map_one]

theorem embedded_term (f : Rat →+* R) (x : Tuple R) (s : Fin 16) (e : Large) :
    termEntry (liftTuple f x) (labels s) e =
      (tensorMap (E0.map f) (E1.map f) (E2.map f)).mulVec (coreTerm x s) e := by
  simp only [termEntry,liftTuple,replace_label,entryEquiv,← entry_inverse,Equiv.apply_symm_apply]
  unfold modeU modeV modeW
  calc
    _ = (f (scale2 s)*f (scale0 s)*f (scale1 s))*
        (((E2.map f).mulVec (coreFactor x s .w)) e.1 *
         ((E0.map f).mulVec (coreFactor x s .u)) e.2.1 *
         ((E1.map f).mulVec (coreFactor x s .v)) e.2.2) := by ring
    _ = _ := by
      rw [scaled_product,one_mul]
      simp only [Matrix.mulVec,dotProduct,coreFactor,coreTerm,tensorMap,
        Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
      -- Change the order from w,u,v to u,v,w.
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem coreTensor_sum (x : Tuple R) :
    coreTensor x=∑ s : Fin 16, coreTerm x s := by
  funext e
  simp [coreTensor,coreTerm]

theorem residual_identity (f : Rat →+* R) (x : Tuple R) (e : Large) :
    (liftTuple f x).entry (entry e.1) (entry e.2.1) (entry e.2.2)-
      matrixMultiplicationEntry R (entry e.1) (entry e.2.1) (entry e.2.2) =
    (tensorMap (E0.map f) (E1.map f) (E2.map f)).mulVec
      (coreTensor x-coreTensor (markedTuple f)) e := by
  rw [← mark_solves_lift f (entry e.1) (entry e.2.1) (entry e.2.2)]
  change (∑ s, termEntry (liftTuple f x) s e) -
      (∑ s, termEntry (liftTuple f (markedTuple f)) s e)=_
  rw [← Finset.sum_sub_distrib]
  rw [sum_labels (fun s => termEntry (liftTuple f x) s e-
      termEntry (liftTuple f (markedTuple f)) s e) (by
        intro s hs
        simp [termEntry,liftTuple,replace_exterior,hs])]
  let M := tensorMap (E0.map f) (E1.map f) (E2.map f)
  have h : (∑ j : Fin 16, M.mulVec (coreTerm x j) -
      M.mulVec (coreTerm (markedTuple f) j)) =
      M.mulVec (coreTensor x-coreTensor (markedTuple f)) := by
    change (∑ j : Fin 16, M.mulVecLin (coreTerm x j) -
      M.mulVecLin (coreTerm (markedTuple f) j)) = M.mulVecLin _
    rw [coreTensor_sum,coreTensor_sum,map_sub,map_sum,map_sum,Finset.sum_sub_distrib]
  simpa only [embedded_term,M,Finset.sum_apply,Pi.sub_apply] using congrFun h e

end Brent.Paper2.Ambient.MarkedEmbedding
