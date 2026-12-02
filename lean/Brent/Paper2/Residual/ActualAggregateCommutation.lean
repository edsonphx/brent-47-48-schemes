import Brent.Paper2.Residual.ActualGroupData
import Brent.Paper2.Residual.RelativeCommuteTransport

/-! The two actual aggregates have polynomial slices in their
centered generator. Both cyclic bases at the rational mark are
units. This proves commutativity after each of the three physical
mode contractions, without spectral-root or generic-rank premises. -/
namespace Brent.Paper2.Residual.ActualAggregateCommutation
open scoped BigOperators
open MvPowerSeries
open RationalAnchor (I parity mode)
open RelativePivotHull (Hull)
open ActualGroupReferences
open RelativeCommuteTransport (linear linear_commutes commute_inverse_of_units)
open RelativeReferenceLift (reference_unit)
open Nonlinear
noncomputable section

abbrev K := FractionRing Hull
def emb : Hull →+* K := algebraMap Hull K
def colK (J : M Hull) : M Hull := fun i j => (J^j.val) i 0
def rowK (J : M Hull) : M Hull := fun i j => (J^i.val) 0 j

def gen (l : Fin 2) : M Hull :=
  RelativePairChart.gen (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) l
def ref (l : Fin 2) : M Hull :=
  RelativePairChart.ref (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) l
def coeff (l : Fin 2) (k : I) (j : Fin 4) : Hull :=
  RelativePairChart.weight (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) l k j
def pol (l : Fin 2) (k : I) : M Hull :=
  ∑ j : Fin 4, coeff l k j • gen l^(2*j.val+parity k)

theorem pair_pol (l : Fin 2) (k : I) :
    RelativeActualTensor.pair l k=pol l k*ref l := by
  simp only [RelativeActualTensor.pair,RelativePairChart.pair,pol,gen,ref,coeff,
    Finset.sum_mul,Matrix.smul_mul]

theorem gen_mark (l : Fin 2) : (gen l).map constantCoeff=RationalAnchor.gen l := by
  rw [gen,RelativePairChart.map_gen]
  have hf : constantCoeff.comp (RelativeTarget.solution.comp C)=RingHom.id Rat := by
    ext q; simp [RelativeNormal.solution_C]
  have hx : constantCoeff ∘ (RelativeTarget.solution ∘ RelativeAugmentedChart.x)=0 := by
    funext j
    simp [Function.comp_apply,RelativeNormal.solution_mark,RelativeAugmentedChart.x]
  rw [hf,hx,RelativePairChart.gen_zero]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem col_anchor_nonzero (l : Fin 2) :
    (Matrix.of (fun i j : I => (RationalAnchor.gen l^j.val) i 0)).det≠0 := by
  fin_cases l <;> decide +kernel

theorem col_unit (l : Fin 2) : IsUnit (colK (gen l)) := by
  apply reference_unit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  have h : (colK (gen l)).map constantCoeff=
      Matrix.of (fun i j : I => (RationalAnchor.gen l^j.val) i 0) := by
    ext i j
    change constantCoeff ((gen l^j.val) i 0)=_
    rw [← Matrix.map_apply,Matrix.map_pow,gen_mark]
    rfl
  rw [h]
  exact col_anchor_nonzero l

theorem row_unit (l : Fin 2) : IsUnit (rowK (gen l)) := by
  apply reference_unit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  have h : (rowK (gen l)).map constantCoeff=
      RelativeSpectralCoordinates.krylov (RationalAnchor.gen l) := by
    ext i j
    change constantCoeff ((gen l^i.val) 0 j)=_
    rw [← Matrix.map_apply,Matrix.map_pow,gen_mark]
    rfl
  rw [h]
  exact RelativeSpectralCoordinates.krylov_anchor_nonzero l

def poly (J : M Hull) (c : I → Hull) : M Hull :=
  ∑ j : I,c j • J^j.val

theorem pow_comm_pol (l : Fin 2) (k : I) (n : Nat) :
    Commute (gen l^n) (pol l k) := by
  show gen l^n*pol l k=pol l k*gen l^n
  simp only [pol,Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_add,← pow_add,Nat.add_comm n]

theorem poly_comm (J : M Hull) (a b : I → Hull) :
    Commute (poly J a) (poly J b) := by
  show poly J a*poly J b=poly J b*poly J a
  simp only [poly,Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_add,← pow_add,Nat.add_comm]
  simp [smul_smul,mul_comm]

theorem pol_comm (l : Fin 2) (i j : I) : Commute (pol l i) (pol l j) := by
  show pol l i*pol l j=pol l j*pol l i
  conv_lhs => rw [pol]
  conv_rhs => rw [show pol l i=∑ a : Fin 4, coeff l i a • gen l^(2*a.val+parity i) from rfl]
  simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [(pow_comm_pol l j (2*a.val+parity i)).eq]

theorem poly_pol_comm (l : Fin 2) (a : I → Hull) (j : I) :
    Commute (poly (gen l) a) (pol l j) := by
  show poly (gen l) a*pol l j=pol l j*poly (gen l) a
  simp only [poly,Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(pow_comm_pol l j i.val).eq]

/-- Exact polynomial sending the first cyclic column to a prescribed
column of the actual reference. -/
def colCoeff (l : Fin 2) (k : I) : I → Hull :=
  (↑(col_unit l).unit⁻¹ : M Hull).mulVec (fun i => ref l i k)
def colPoly (l : Fin 2) (k : I) : M Hull := poly (gen l) (colCoeff l k)
def rowCoeff (l : Fin 2) (k : I) : I → Hull :=
  ((↑(row_unit l).unit⁻¹ : M Hull).transpose).mulVec (fun i => if i=k then 1 else 0)
def rowPoly (l : Fin 2) (k : I) : M Hull := poly (gen l) (rowCoeff l k)

theorem colPoly_entry (l : Fin 2) (k i : I) : colPoly l k i 0=ref l i k := by
  have h : colK (gen l)*(↑(col_unit l).unit⁻¹ : M Hull)=1 := by
    rw [← (col_unit l).unit_spec,Units.mul_inv]
  have hv := congrFun (congrArg (fun M : M Hull => M.mulVec (fun i => ref l i k)) h) i
  rw [Matrix.mulVec_mulVec,Matrix.one_mulVec] at hv
  simpa [colPoly,colCoeff,poly,colK,Matrix.mulVec,dotProduct,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hv

theorem rowPoly_entry (l : Fin 2) (k i : I) :
    rowPoly l k 0 i=if i=k then 1 else 0 := by
  have h : (↑(row_unit l).unit⁻¹ : M Hull)*rowK (gen l)=1 := by
    rw [← (row_unit l).unit_spec,Units.inv_mul]
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_one] at ht
  have hv := congrFun (congrArg (fun M : M Hull =>
    M.mulVec (fun i => if i=k then 1 else 0)) ht) i
  rw [Matrix.mulVec_mulVec,Matrix.one_mulVec] at hv
  simpa [rowPoly,rowCoeff,poly,rowK,Matrix.mulVec,dotProduct,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hv

def colSeed (l : Fin 2) : M Hull := fun i j => pol l j i 0
def rowSeed (l : Fin 2) : M Hull := fun i j => pol l j 0 i

theorem permute_two (g : Fin 9) (hg : mode g=2) (l : Fin 2) (k : I) :
    RelativePhysicalError.permute g (RelativeActualTensor.pair l) k=
      colPoly l k*colSeed l := by
  ext i j
  have h0 : mode g≠0 := by omega
  have h1 : mode g≠1 := by omega
  simp only [RelativePhysicalError.permute,h0,h1,if_false,pair_pol]
  have h := congrFun (congrFun (poly_pol_comm l (colCoeff l k) j).eq i) 0
  change (colPoly l k*pol l j) i 0=(pol l j*colPoly l k) i 0 at h
  simp only [Matrix.mul_apply,colPoly_entry,colSeed] at h ⊢
  exact h.symm

theorem permute_one (g : Fin 9) (hg : mode g=1) (l : Fin 2) (k : I) :
    RelativePhysicalError.permute g (RelativeActualTensor.pair l) k=
      (ref l).transpose*(rowPoly l k).transpose*rowSeed l := by
  have h0 : mode g≠0 := by omega
  ext i j
  simp only [RelativePhysicalError.permute,h0,if_false,hg,if_true,pair_pol]
  have hrow (m : I) : ((rowPoly l k).transpose*rowSeed l) m j=pol l j k m := by
    have h := congrFun (congrFun (poly_pol_comm l (rowCoeff l k) j).eq 0) m
    change (rowPoly l k*pol l j) 0 m=(pol l j*rowPoly l k) 0 m at h
    -- row 0 of the first product is row k of the polynomial.
    have hl : (rowPoly l k*pol l j) 0 m=pol l j k m := by
      rw [Matrix.mul_apply]
      simp [rowPoly_entry]
    rw [hl] at h
    simpa [Matrix.mul_apply,rowSeed,Matrix.transpose_apply,mul_comm] using h.symm
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hrow]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem permute_zero (g : Fin 9) (hg : mode g=0) (l : Fin 2) (k : I) :
    RelativePhysicalError.permute g (RelativeActualTensor.pair l) k=pol l k*ref l := by
  simp [RelativePhysicalError.permute,hg,pair_pol]

/-- The actual mode contractions have common left and right factors
and commuting middle factors. This is not a generic spectral family:
it is the explicit polynomial pair in RelativeTarget.solution. -/
theorem physical_factor (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (l : Fin 2) :
    ∃ L R : M Hull, ∃ Q : Fin 4 → M Hull,
      (∀ k, RelativePhysicalError.combine g (ActualGroupFrames.W s g)
        (RelativeActualTensor.pair l) k=L*Q k*R) ∧
      ∀ i j, Commute (Q i) (Q j) := by
  let W := ActualGroupFrames.W s g
  have hm : mode g=0 ∨ mode g=1 ∨ mode g=2 := by fin_cases g <;> decide
  rcases hm with h|h|h
  · refine ⟨1,ref l,fun k => ∑ j : I,W k j • pol l j,?_,?_⟩
    · intro k
      simp [RelativePhysicalError.combine,permute_zero g h,Finset.sum_mul,Matrix.smul_mul,W]
    · intro i j
      show (∑ k : I,W i k • pol l k)*(∑ k : I,W j k • pol l k)=_
      simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [(pol_comm l a b).eq]
      simp [smul_smul,mul_comm]
  · refine ⟨(ref l).transpose,rowSeed l,
      fun k => ∑ j : I,W k j • (rowPoly l j).transpose,?_,?_⟩
    · intro k
      simp only [RelativePhysicalError.combine,permute_one g h,W,
        Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
    · intro i j
      show (∑ k : I,W i k • (rowPoly l k).transpose)*
        (∑ k : I,W j k • (rowPoly l k).transpose)=_
      simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      have hc := congrArg Matrix.transpose (poly_comm (gen l) (rowCoeff l a) (rowCoeff l b)).eq
      rw [Matrix.transpose_mul,Matrix.transpose_mul] at hc
      change (rowPoly l b).transpose*(rowPoly l a).transpose=
        (rowPoly l a).transpose*(rowPoly l b).transpose at hc
      rw [← hc]
      simp [smul_smul,mul_comm]
  · refine ⟨1,colSeed l,fun k => ∑ j : I,W k j • colPoly l j,?_,?_⟩
    · intro k
      simp [RelativePhysicalError.combine,permute_two g h,Finset.sum_mul,Matrix.smul_mul,W]
    · intro i j
      show (∑ k : I,W i k • colPoly l k)*(∑ k : I,W j k • colPoly l k)=_
      simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [(poly_comm (gen l) (colCoeff l a) (colCoeff l b)).eq]
      simp [smul_smul,mul_comm]

theorem normalized_factor_commutes (T N : Fin 4 → M Hull)
    (hT : IsUnit ((T 0).map emb))
    (hf : ∃ L R : M Hull, ∃ Q : Fin 4 → M Hull,
      (∀ k,T k=L*Q k*R) ∧ ∀ i j,Commute (Q i) (Q j))
    (hn : ∀ k,N k*T 0=T k) (i j : Fin 4) : Commute (N i) (N j) := by
  obtain ⟨L,R,Q,hf,hc⟩ := hf
  let L' := L.map emb
  let R' := R.map emb
  let Q' := fun k => (Q k).map emb
  have ht : IsUnit (L'*Q' 0*R') := by
    simpa only [hf 0,Matrix.map_mul] using hT
  have hL : IsUnit L' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left ht)
  have hQ : IsUnit (Q' 0) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left ht)
  have hR : IsUnit R' := isUnit_of_mul_isUnit_right ht
  let Li := (↑hL.unit⁻¹ : M K)
  let Qi := (↑hQ.unit⁻¹ : M K)
  let Ri := (↑hR.unit⁻¹ : M K)
  have hli : Li*L'=1 := by rw [← hL.unit_spec,Units.inv_mul]
  have hil : L'*Li=1 := by rw [← hL.unit_spec,Units.mul_inv]
  have hqi : Q' 0*Qi=1 := by rw [← hQ.unit_spec,Units.mul_inv]
  have hiq : Qi*Q' 0=1 := by rw [← hQ.unit_spec,Units.inv_mul]
  have hri : R'*Ri=1 := by rw [← hR.unit_spec,Units.mul_inv]
  have hir : Ri*R'=1 := by rw [← hR.unit_spec,Units.inv_mul]
  have hN (k : Fin 4) : (N k).map emb=L'*Q' k*Qi*Li := by
    have h := congrArg (fun A : M Hull => A.map emb) (hn k)
    rw [Matrix.map_mul,hf 0,hf k,Matrix.map_mul,Matrix.map_mul,
      Matrix.map_mul,Matrix.map_mul] at h
    have h' := congrArg (fun A : M K => A*Ri*Qi*Li) h
    calc
      _ = (N k).map emb*((L'*Q' 0*R')*Ri*Qi*Li) := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (Q' 0),hri,mul_one,
          ← Matrix.mul_assoc,hqi,mul_one,hil,mul_one]
      _ = _ := by simpa [Matrix.mul_assoc,hri,mul_one] using h'
  have hC (a b : Fin 4) : Commute (Q' a) (Q' b) := by
    show Q' a*Q' b=Q' b*Q' a
    rw [← Matrix.map_mul,← Matrix.map_mul,(hc a b).eq]
  have hi := commute_inverse_of_units (Q' i) (Q' 0) Qi hqi hiq (hC i 0)
  have hj := commute_inverse_of_units (Q' j) (Q' 0) Qi hqi hiq (hC j 0)
  have hh : Commute (Q' i*Qi) (Q' j*Qi) :=
    ((hC i j).mul_right hi).mul_left (hj.symm.mul_right (Commute.refl Qi))
  show N i*N j=N j*N i
  apply Matrix.ext
  intro a b
  apply IsFractionRing.injective Hull K
  change ((N i*N j).map emb) a b=((N j*N i).map emb) a b
  rw [Matrix.map_mul,Matrix.map_mul,hN i,hN j]
  have hcon : (L'*Q' i*Qi*Li)*(L'*Q' j*Qi*Li)=
      (L'*Q' j*Qi*Li)*(L'*Q' i*Qi*Li) := by
    calc
      _ = L'*(Q' i*Qi)*(Li*L')*(Q' j*Qi)*Li := by noncomm_ring
      _ = L'*((Q' i*Qi)*(Q' j*Qi))*Li := by rw [hli,mul_one,Matrix.mul_assoc L']
      _ = L'*((Q' j*Qi)*(Q' i*Qi))*Li := by rw [hh.eq]
      _ = L'*(Q' j*Qi)*(Li*L')*(Q' i*Qi)*Li := by rw [hli,mul_one,Matrix.mul_assoc L']
      _ = _ := by noncomm_ring
  rw [hcon]

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)

theorem mapped_unit (A : M Hull) (h : IsUnit A) :
    IsUnit (A.map emb) := by
  simpa only [RingHom.mapMatrix_apply] using h.map (RingHom.mapMatrix emb)

theorem rawR_unit_field (g : Fin 9) : IsUnit ((rawR s g 0).map emb) := by
  by_cases hm : RationalAnchor.moving g=true
  · have hr : R P hP s hs g 0=movingR P hP s hs g 0 := by simp [R,hm]
    have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (R_unit P hP s hs g))
    rw [hr] at hd
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.map_det,movingR_binding P hP s hs g hm 0,Matrix.det_smul,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (map_ne_zero_of_injective
      (IsFractionRing.injective Hull K) RelativeParameter.parameter_nonzero))
      (map_ne_zero_of_injective (IsFractionRing.injective Hull K) hd.ne_zero)
  · by_cases ha : mode g≠0
    · let hg := alternate_mode g ha
      have hr : R P hP s hs g 0=RelativeAlternateReferences.regular P hP s hs g hg 0 := by
        simp [R,hm,ha,hg]
      have h := RelativeAlternateReferences.regular_binding P hP s hs g hg 0
      have hw : rawR s g 0=RelativeAlternateReferences.raw g 0 := by
        simp [rawR,RelativeAlternateReferences.raw,ActualGroupFrames.W_alternate s g hg]
      rw [← hw,← hr] at h
      have hh := congrArg (fun A : M Hull => A.map emb) h
      rw [Matrix.map_mul,Matrix.map_mul] at hh
      have hd : IsUnit ((Matrix.diagonal RelativeReferenceLift.columnScale).map emb) := by
        apply (Matrix.isUnit_iff_isUnit_det _).mpr
        apply isUnit_iff_ne_zero.mpr
        rw [← RingHom.map_det,Matrix.det_diagonal,map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        apply map_ne_zero_of_injective (IsFractionRing.injective Hull K)
        by_cases hi : i.val<4 <;> simp [RelativeReferenceLift.columnScale,hi,
          RelativeParameter.parameter_nonzero]
      have ht : IsUnit ((rawR s g 0).map emb*
          (RelativeAlternateReferences.columnFrame s).map emb) := by
        rw [← hh]
        exact (mapped_unit _ (R_unit P hP s hs g)).mul hd
      exact isUnit_of_mul_isUnit_left ht
    · have hr : R P hP s hs g 0=rawR s g 0 := by simp [R,hm,ha]
      rw [← hr]
      exact mapped_unit _ (R_unit P hP s hs g)

theorem F_commutes (g : Fin 9) (i j : Fin 4) :
    Commute (ActualGroupData.F P hP s hs g i) (ActualGroupData.F P hP s hs g j) := by
  apply normalized_factor_commutes (rawR s g) _
    (rawR_unit_field P hP s hs g)
  · exact physical_factor s g 0
  · intro k
    exact R_ratio P hP s hs g k

theorem G_commutes (g : Fin 9) (i j : Fin 4) :
    Commute (ActualGroupData.G s g i) (ActualGroupData.G s g j) := by
  apply normalized_factor_commutes (rawS s g) _
    (mapped_unit _ (S_unit s g))
  · exact physical_factor s g 1
  · intro k
    unfold ActualGroupData.G
    rw [← (S_unit s g).unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

/-- No aggregate-commutator input is now required by the physical
block construction. Only the target commutators remain. -/
theorem blocks (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9)
    (ha : Commute (ActualGroupData.data P hP s hs e he g).a
      (ActualGroupData.data P hP s hs e he g).b)
    (hb : Commute (ActualGroupData.data P hP s hs e he g).a
      (ActualGroupData.data P hP s hs e he g).c)
    (hc : Commute (ActualGroupData.data P hP s hs e he g).b
      (ActualGroupData.data P hP s hs e he g).c) :
    ClosureFromGraphFamilies.BlockEquations g
      (ActualGroupData.data P hP s hs e he g) RelativeParameter.parameter e :=
  ActualGroupData.blocks P hP s hs e he g ha hb hc
    (F_commutes P hP s hs g) (G_commutes s g)

end
end Brent.Paper2.Residual.ActualAggregateCommutation
