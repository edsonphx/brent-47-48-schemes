import Brent.Paper2.UnitDeterminantCancellation
import Brent.Census.Minors
import Mathlib.Algebra.MvPolynomial.Eval

/-! Exact specialization of polynomial coefficient constraints modulo a
hypersurface. The archived finite-field samples need NOT lift to points
of the characteristic-zero cubic. Instead include the coefficients of
the actual polynomial quotients as extra unknowns. At the specialized
samples these extra columns vanish; after the original unknowns vanish,
multiplication by the nonzero specialized cubic kills no polynomial.

This proves full column rank of a finite coefficient matrix, then
transfers that rank through a nonzero minor. No bound on the quotient
degrees is assumed: the finitely many actual quotients determine the
finite monomial support used in the proof. -/
namespace Brent.Paper2.Nonlinear.PolynomialRankTransfer
open scoped BigOperators
open MvPolynomial
noncomputable section

variable {R K F : Type*} [CommRing R] [Field K] [Field F]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Rectangular kernel transfer with arbitrary finite row and column
types, including the auxiliary quotient coefficients. -/
theorem matrix_kernel (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (M : Matrix I J R)
    (hs : ∀ w : J → F, (M.map s).mulVec w=0 → w=0)
    (v : J → K) (hv : (M.map j).mulVec v=0) : v=0 := by
  classical
  have hk : LinearMap.ker (M.map s).mulVecLin=⊥ := by
    ext w
    rw [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
    constructor
    · exact hs w
    · rintro rfl
      exact Matrix.mulVec_zero _
  have hr : (M.map s).rank=Fintype.card J := by
    have h := LinearMap.finrank_range_add_finrank_ker (M.map s).mulVecLin
    rw [hk,finrank_bot,add_zero] at h
    simpa [Matrix.rank,Module.finrank_pi] using h
  have hc : Fintype.card J≤Module.finrank F
      (Submodule.span F (Set.range (M.map s).row)) := by
    rw [←Matrix.rank_eq_finrank_span_row,hr]
  obtain ⟨r,hr⟩ := Census.Minors.exists_independent_subfamily (M.map s).row hc
  let e := Fintype.equivFin J
  let B : Matrix J J R := M.submatrix (r ∘ e) id
  have hli : LinearIndependent F (B.map s).row := by
    change LinearIndependent F (((M.map s).row ∘ r) ∘ e)
    exact hr.comp e e.injective
  have hdet : (B.map s).det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero
  have hB : B.det≠0 := by
    intro hz
    apply hdet
    calc
      (B.map s).det = s B.det := (RingHom.map_det s B).symm
      _ = 0 := by rw [hz,map_zero]
  have hBj : (B.map j).det≠0 := by
    intro hz
    apply hB
    apply hj
    rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply]
    exact hz
  have hsmall : (B.map j).mulVec v=0 := by
    funext i
    exact congrFun hv (r (e i))
  exact Closure.mulVec_zero_of_unit_det _ (Ne.isUnit hBj) _ hsmall

variable {σ : Type*}

private theorem coeff_sum_smul_map {L : Type*} [Field L]
    (P : I → J → MvPolynomial σ R) (f : R →+* L)
    (w : J → L) (i : I) (d : σ →₀ Nat) :
    coeff d (∑ k : J,w k • map f (P i k))=
      ∑ k : J,f (coeff d (P i k))*w k := by
  classical
  simp only [coeff_sum,coeff_smul,coeff_map,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- A finite collection of polynomial columns is injective after
specialization if and only if its finite coefficient matrix is.
No monomial order or normalization algorithm is needed. -/
theorem polynomial_kernel (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (P : I → J → MvPolynomial σ R)
    (hs : ∀ w : J → F,
      (∀ i, (∑ k : J,w k • map s (P i k))=0) → w=0)
    (v : J → K)
    (hv : ∀ i, (∑ k : J,v k • map j (P i k))=0) : v=0 := by
  classical
  let T : Finset (σ →₀ Nat) := Finset.univ.biUnion
    (fun i : I => Finset.univ.biUnion (fun k : J => (P i k).support))
  have hT (i : I) (k : J) : (P i k).support⊆T := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,hd⟩⟩
  let M : Matrix (I × {d // d∈T}) J R :=
    fun i k => coeff i.2.val (P i.1 k)
  refine matrix_kernel s j hj M ?_ v ?_
  · intro w hw
    apply hs w
    intro i
    ext d
    rw [coeff_sum_smul_map P s w i d,coeff_zero]
    by_cases hd : d∈T
    · exact congrFun hw (i,⟨d,hd⟩)
    · apply Finset.sum_eq_zero
      intro k _
      have h : coeff d (P i k)=0 := notMem_support_iff.mp (fun hm => hd (hT i k hm))
      rw [h,map_zero,zero_mul]
  · funext i
    have h := congrArg (coeff i.2.val) (hv i.1)
    rw [coeff_sum_smul_map P j v i.1 i.2.val,coeff_zero] at h
    exact h

/-- A polynomial supported on the finite monomial set is reconstructed
by its coordinates in that set. -/
def fromSupport {L : Type*} [CommRing L]
    (T : Finset (σ →₀ Nat)) (w : {d // d∈T} → L) :
    MvPolynomial σ L :=
  ∑ d : {d // d∈T}, monomial d.val (w d)

theorem fromSupport_coeff {L : Type*} [CommRing L]
    (T : Finset (σ →₀ Nat)) (w : {d // d∈T} → L)
    (d : {d // d∈T}) : coeff d.val (fromSupport T w)=w d := by
  classical
  rw [fromSupport,coeff_sum,Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    have hn : b.val≠d.val := fun h => hb (Subtype.ext h)
    simp [coeff_monomial,hn]
  · simp

theorem fromSupport_reconstruct {L : Type*} [CommRing L]
    (T : Finset (σ →₀ Nat)) (p : MvPolynomial σ L)
    (h : p.support⊆T) :
    fromSupport T (fun d => coeff d.val p)=p := by
  classical
  ext d
  by_cases hd : d∈T
  · exact fromSupport_coeff T _ ⟨d,hd⟩
  · have hp : coeff d p=0 :=
      notMem_support_iff.mp (fun hm => hd (h hm))
    rw [hp,fromSupport,coeff_sum]
    apply Finset.sum_eq_zero
    intro b _
    have hn : b.val≠d := fun he => hd (he ▸ b.property)
    simp [coeff_monomial,hn]

/-- Add the unknown quotient coefficients, with the negative sign so
that a polynomial divisibility relation becomes a homogeneous system. -/
def augmented (P : I → J → MvPolynomial σ R) (C₀ : I → MvPolynomial σ R)
    (T : Finset (σ →₀ Nat)) (i : I) :
    J ⊕ (I × {d // d∈T}) → MvPolynomial σ R := by
  classical
  exact fun k => match k with
    | Sum.inl k => P i k
    | Sum.inr (a,d) => if a=i then -(C₀ i*monomial d.val 1) else 0

theorem augmented_sum {L : Type*} [Field L]
    (f : R →+* L) (P : I → J → MvPolynomial σ R)
    (C₀ : I → MvPolynomial σ R) (T : Finset (σ →₀ Nat)) (i : I)
    (w : J ⊕ (I × {d // d∈T}) → L) :
    (∑ k,w k • map f (augmented P C₀ T i k))=
      (∑ k : J,w (.inl k) • map f (P i k))-
        map f (C₀ i)*fromSupport T (fun d => w (.inr (i,d))) := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [augmented]
  rw [Finset.sum_eq_single i]
  · rw [sub_eq_add_neg]
    congr 1
    simp only [if_true,map_neg,map_mul,map_monomial,map_one,
      smul_neg,Finset.sum_neg_distrib,fromSupport,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [smul_eq_C_mul,mul_left_comm,C_mul_monomial,mul_one]
  · intro a _ ha
    simp [ha]
  · simp

/-- Exact rank transfer on a cubic or any nonzero hypersurface.
The witness points are used only to prove injectivity of the coefficient
map in the residue field. The identities themselves must hold as
polynomial divisibilities over the characteristic-zero field.

This eliminates the separate obligation of lifting the finite-field
sample points to the generic coefficient field. -/
theorem kernel_mod_equations {E : Type*} [Fintype E]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (P : I → J → MvPolynomial σ R) (C₀ : I → MvPolynomial σ R)
    (hc : ∀ i,map s (C₀ i)≠0)
    (row : E → I) (point : E → σ → F)
    (hpoint : ∀ t,eval (point t) (map s (C₀ (row t)))=0)
    (hs : ∀ w : J → F,
      (∀ t, (∑ k : J,eval (point t) (map s (P (row t) k))*w k)=0) →
        w=0)
    (v : J → K)
    (hv : ∀ i,map j (C₀ i)∣∑ k : J,v k • map j (P i k)) : v=0 := by
  classical
  choose q hq using hv
  let T : Finset (σ →₀ Nat) := Finset.univ.biUnion
    (fun i : I => (q i).support)
  have hT (i : I) : (q i).support⊆T := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hd⟩
  let w : J ⊕ (I × {d // d∈T}) → K :=
    Sum.elim v (fun a => coeff a.2.val (q a.1))
  have hw : w=0 := by
    refine polynomial_kernel s j hj (augmented P C₀ T) ?_ w ?_
    · intro z hz
      have hv' : (fun k : J => z (.inl k))=0 := by
        apply hs
        intro t
        have h := congrArg (eval (point t)) (hz (row t))
        rw [augmented_sum,map_sub,map_mul,hpoint t,zero_mul,sub_zero,map_zero] at h
        simpa [smul_eq_C_mul,map_sum,map_mul,eval_C,mul_comm] using h
      have hq' (i : I) : fromSupport T (fun d => z (.inr (i,d)))=0 := by
        have h := hz i
        rw [augmented_sum] at h
        have he (k : J) : z (.inl k)=0 := congrFun hv' k
        simp only [he,zero_smul,Finset.sum_const_zero,zero_sub,
          neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (hc i)
      funext k
      cases k with
      | inl k => exact congrFun hv' k
      | inr a =>
        have h := congrArg (coeff a.2.val) (hq' a.1)
        rw [fromSupport_coeff,coeff_zero] at h
        exact h
    · intro i
      rw [augmented_sum]
      change (∑ k : J,v k • map j (P i k))-
        map j (C₀ i)*fromSupport T (fun d => coeff d.val (q i))=0
      rw [fromSupport_reconstruct T (q i) (hT i),hq i,sub_self]
  funext k
  exact congrFun hw (Sum.inl k)

/-- Special case with one equation shared by every row. -/
theorem kernel_mod_equation {E : Type*} [Fintype E]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (P : I → J → MvPolynomial σ R) (C₀ : MvPolynomial σ R)
    (hc : map s C₀≠0)
    (row : E → I) (point : E → σ → F)
    (hpoint : ∀ t,eval (point t) (map s C₀)=0)
    (hs : ∀ w : J → F,
      (∀ t, (∑ k : J,eval (point t) (map s (P (row t) k))*w k)=0) →
        w=0)
    (v : J → K)
    (hv : ∀ i,map j C₀∣∑ k : J,v k • map j (P i k)) : v=0 :=
  kernel_mod_equations s j hj P (fun _ => C₀) (fun _ => hc)
    row point hpoint hs v hv

end
end Brent.Paper2.Nonlinear.PolynomialRankTransfer
