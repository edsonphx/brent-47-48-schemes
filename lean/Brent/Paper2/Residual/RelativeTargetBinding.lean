import Brent.Paper2.Residual.RelativeActualPair
import Brent.Paper2.Residual.RelativeGraphSource

/-! Exact naturality of the original common total under extension of
the coefficient field. The executable inverse is mathematically
natural even on singular matrices (where it returns zero).
Consequently the reference total in six parameters agrees with
its actual physical realization in the nine-variable field. -/
namespace Brent.Paper2.Residual.RelativeTargetBinding
open scoped BigOperators
open Nonlinear
open RelativeGraphSource (referenceBase fieldMap fieldMap_base packed_reference)
open RelativeSourceSubstitution (K ctx)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeFrameAt (frame slices actualFlat entryIndex entryIndex_left entryIndex_right)
noncomputable section

section Naturality
variable {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E]
variable (f : F →+* E)

theorem map_add_mat {n m : Nat} (A B : Matrix (Fin n) (Fin m) F) :
    (A+B).map f=A.map f+B.map f := by
  ext i j; exact map_add f _ _
theorem map_sub_mat {n m : Nat} (A B : Matrix (Fin n) (Fin m) F) :
    (A-B).map f=A.map f-B.map f := by
  ext i j; exact map_sub f _ _
theorem map_smul_mat {n m : Nat} (a : F) (A : Matrix (Fin n) (Fin m) F) :
    (a • A).map f=f a • A.map f := by
  ext i j; exact map_mul f _ _
theorem map_one_mat (n : Nat) :
    (1 : Matrix (Fin n) (Fin n) F).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem map_mul_mat {n m l : Nat}
    (A : Matrix (Fin n) (Fin m) F) (B : Matrix (Fin m) (Fin l) F) :
    (A*B).map f=A.map f*B.map f := by
  ext i j
  simp [Matrix.mul_apply,map_sum,map_mul]

theorem map_cache {n m : Nat} (A : Matrix (Fin n) (Fin m) F) :
    (Receiving.cache A).map f=Receiving.cache (A.map f) := by
  simp only [Receiving.cache_eq]

theorem inv_eq_zero {n : Nat} (A : Matrix (Fin n) (Fin n) F)
    (h : A.det=0) : Receiving.inv A=0 := by
  rw [Receiving.inv,Receiving.cache_eq]
  unfold InverseReplay.certified
  split
  · rename_i he
    have hm : InverseReplay.cachedInverse A*A=1 := Matrix.ext he
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
    exact (zero_ne_one hd).elim
  · simp [InverseReplay.adjInverse,h]

theorem map_inv_mat {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    (Receiving.inv A).map f=Receiving.inv (A.map f) := by
  by_cases hd : A.det=0
  · have hd' : (A.map f).det=0 := by
      rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hd,map_zero]
    rw [inv_eq_zero A hd,inv_eq_zero _ hd']
    ext i j; exact map_zero f
  · symm
    apply Receiving.inv_of_left
    rw [← map_mul_mat,Receiving.inv_left A hd,map_one_mat]

theorem map_sum_mat {n m : Nat} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin n) (Fin m) F) :
    (∑ i,A i).map f=∑ i,(A i).map f := by
  ext i j
  simp [Matrix.sum_apply,map_sum]

def mapBase (b : Receiving.GraphBase F) : Receiving.GraphBase E :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.y⟩

theorem map_modulus (b : Receiving.GraphBase F) :
    (mapBase f b).c=f b.c := by
  simp [mapBase,Receiving.GraphBase.c,ActualGraph.cgraph,ActualGraph.g0,
    ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,map_div₀]

def mapPhysical (b : PhysicalSource.Base F) : PhysicalSource.Base E :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.w⟩

theorem physical_natural (b : Receiving.GraphBase F) :
    (mapBase f b).physical=mapPhysical f b.physical := by
  simp [mapBase,mapPhysical,Receiving.GraphBase.physical,
    OriginalTotal.physicalBase,map_div₀]

theorem donor_natural (b : PhysicalSource.Base F) (h : Fin 4) :
    (PhysicalSource.D b h).map f=PhysicalSource.D (mapPhysical f b) h := by
  ext i j
  unfold PhysicalSource.D PhysicalSource.graded
  split
  · fin_cases h <;> fin_cases i <;> fin_cases j <;>
      simp [mapPhysical,PhysicalSource.donor,PhysicalSource.diag,
        PhysicalSource.H,PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
        PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,
        PhysicalSource.flipT,PhysicalSource.oddSign,PhysicalSource.columnSign,
        PhysicalSource.E,PhysicalSource.Eraw,PhysicalSource.G,PhysicalSource.G0,
        PhysicalSource.f,PhysicalSource.W,PhysicalSource.L,map_div₀]
  · exact map_zero f

theorem shift_natural (b : PhysicalSource.Base F) (h : Fin 4) :
    (OriginalTotal.shiftFromPhysical b h).map f=
      OriginalTotal.shiftFromPhysical (mapPhysical f b) h := by
  ext i j
  unfold OriginalTotal.shiftFromPhysical PhysicalSource.graded
  split
  · fin_cases h <;> fin_cases i <;> fin_cases j <;>
      simp [mapPhysical,PhysicalSource.diag,PhysicalSource.flip,
        PhysicalSource.E,PhysicalSource.Eraw,PhysicalSource.G,PhysicalSource.G0,
        PhysicalSource.f,PhysicalSource.W,PhysicalSource.L,PhysicalSource.k,
        PhysicalSource.columnSign,map_div₀]
  · exact map_zero f

theorem rawP_natural (b : Receiving.GraphBase F) :
    (MarkedGraph.rawP b.A b.T b.c).map f=
      MarkedGraph.rawP (mapBase f b).A (mapBase f b).T (mapBase f b).c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MarkedGraph.rawP,mapBase,map_modulus f b,map_div₀]

theorem rawQ_natural (b : Receiving.GraphBase F) :
    (MarkedGraph.rawQ b.A b.T).map f=
      MarkedGraph.rawQ (mapBase f b).A (mapBase f b).T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MarkedGraph.rawQ,ActualGraph.q,mapBase,map_div₀]

theorem had_natural (b : Receiving.GraphBase F) :
    (MarkedGraph.had b.A b.T).map f=
      MarkedGraph.had (mapBase f b).A (mapBase f b).T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MarkedGraph.had,mapBase,map_div₀]

theorem adj_natural (A : Matrix (Fin 2) (Fin 2) F) :
    (Receiving.adj A).map f=Receiving.adj (A.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Receiving.adj]

theorem tr_natural (A : Matrix (Fin 2) (Fin 2) F) :
    f (Receiving.tr A)=Receiving.tr (A.map f) := by
  simp [Receiving.tr]
theorem det_natural (A : Matrix (Fin 2) (Fin 2) F) :
    f (Receiving.det A)=Receiving.det (A.map f) := by
  simp [Receiving.det]

def hadMul {G : Type*} [Field G] (A B : Matrix (Fin 2) (Fin 2) G) :
    Matrix (Fin 2) (Fin 2) G := fun i j => A i j*B i j

theorem hadMul_natural (A B : Matrix (Fin 2) (Fin 2) F) :
    (hadMul A B).map f=hadMul (A.map f) (B.map f) := by
  ext i j; exact map_mul f _ _

/-- Only the three actual vertex matrices are needed by the total;
the unrelated tg computation is deliberately not evaluated. -/
theorem gauge_natural (b : Receiving.GraphBase F) :
    let g := Receiving.gauge b
    let g' := Receiving.gauge (mapBase f b)
    g.V.map f=g'.V ∧ g.Vo.map f=g'.Vo ∧ g.J.map f=g'.J := by
  let b' := mapBase f b
  let Y := Receiving.cache (b.z • MarkedGraph.rawP b.A b.T b.c+
    b.y • MarkedGraph.rawQ b.A b.T)
  let Y' := Receiving.cache (b'.z • MarkedGraph.rawP b'.A b'.T b'.c+
    b'.y • MarkedGraph.rawQ b'.A b'.T)
  have hY : Y.map f=Y' := by
    dsimp only [Y,Y']
    rw [map_cache,map_add_mat,map_smul_mat,map_smul_mat,rawP_natural,rawQ_natural]
    rfl
  let B := Receiving.cache (MarkedGraph.rawQ b.A b.T*Receiving.inv Y)
  let B' := Receiving.cache (MarkedGraph.rawQ b'.A b'.T*Receiving.inv Y')
  have hB : B.map f=B' := by
    dsimp only [B,B']
    rw [map_cache,map_mul_mat,rawQ_natural,map_inv_mat,hY]
  let h := Receiving.tr B
  let h' := Receiving.tr B'
  let d := Receiving.det B
  let d' := Receiving.det B'
  have hh : f h=h' := by
    dsimp only [h,h']
    rw [tr_natural,hB]
  have hd : f d=d' := by
    dsimp only [d,d']
    rw [det_natural,hB]
  let den := 4*d*(b.z+1)^2-h*h*b.z*(b.z+2)
  let den' := 4*d'*(b'.z+1)^2-h'*h'*b'.z*(b'.z+2)
  have hden : f den=den' := by
    simp [den,den',hh,hd,b',mapBase]
  let av := -2*d*(b.z+1)*(b.z+2)/den
  let av' := -2*d'*(b'.z+1)*(b'.z+2)/den'
  let bv := h*b.z*(b.z+2)/den
  let bv' := h'*b'.z*(b'.z+2)/den'
  have ha : f av=av' := by simp [av,av',hd,hden,b',mapBase,map_div₀]
  have hb : f bv=bv' := by simp [bv,bv',hh,hden,b',mapBase,map_div₀]
  let Had := MarkedGraph.had b.A b.T
  let Had' := MarkedGraph.had b'.A b'.T
  let Bo := Receiving.cache (hadMul (MarkedGraph.rawQ b.A b.T) Had*
    Receiving.inv (hadMul Y Had))
  let Bo' := Receiving.cache (hadMul (MarkedGraph.rawQ b'.A b'.T) Had'*
    Receiving.inv (hadMul Y' Had'))
  have hBo : Bo.map f=Bo' := by
    dsimp only [Bo,Bo',Had,Had']
    rw [map_cache,map_mul_mat,map_inv_mat,hadMul_natural,hadMul_natural,
      rawQ_natural,had_natural,hY]
  let lv := 1+2*av+b.z*h*bv/(b.z+1)
  let lv' := 1+2*av'+b'.z*h'*bv'/(b'.z+1)
  have hlv : f lv=lv' := by simp [lv,lv',ha,hb,hh,b',mapBase,map_div₀]
  let N := Receiving.cache ((1+av+h*bv) • (1 : Matrix (Fin 2) (Fin 2) F)-
    ((b.z+1)*bv) • Bo)
  let N' := Receiving.cache ((1+av'+h'*bv') • (1 : Matrix (Fin 2) (Fin 2) E)-
    ((b'.z+1)*bv') • Bo')
  have hN : N.map f=N' := by
    dsimp only [N,N']
    rw [map_cache,map_sub_mat,map_smul_mat,map_smul_mat,map_one_mat,hBo]
    simp [ha,hb,hh,b',mapBase]
  constructor
  · change (Receiving.cache ((1+av) • (1 : Matrix (Fin 2) (Fin 2) F)+bv • B)).map f=
      Receiving.cache ((1+av') • (1 : Matrix (Fin 2) (Fin 2) E)+bv' • B')
    rw [map_cache,map_add_mat,map_smul_mat,map_smul_mat,map_one_mat,hB,hb,map_add,map_one,ha]
  constructor
  · change (Receiving.cache (lv⁻¹ • Receiving.adj N)).map f=
      Receiving.cache (lv'⁻¹ • Receiving.adj N')
    rw [map_cache,map_smul_mat,map_inv₀,hlv,adj_natural,hN]
  · change (!![0,-b.A;1,0] : Matrix (Fin 2) (Fin 2) F).map f=
      !![0,-b'.A;1,0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b',mapBase]

theorem mix2_natural (A : Matrix (Fin 2) (Fin 2) F)
    (T : Fin 4 → Matrix (Fin 8) (Fin 8) F) (h : Fin 4) :
    (Receiving.mix2 A T h).map f=
      Receiving.mix2 (A.map f) (fun i => (T i).map f) h := by
  rw [Receiving.mix2,map_sum_mat]
  simp only [Receiving.mix2,map_smul_mat,Matrix.map_apply]

theorem shifted_natural (b : Receiving.GraphBase F) (h : Fin 4) :
    (Receiving.shiftInPhysical b (Receiving.gauge b) h).map f=
      Receiving.shiftInPhysical (mapBase f b) (Receiving.gauge (mapBase f b)) h := by
  obtain ⟨hV,hVo,hJ⟩ := gauge_natural f b
  unfold Receiving.shiftInPhysical
  rw [map_cache,mix2_natural]
  have hs : (fun i => (OriginalTotal.shiftFromPhysical b.physical i).map f)=
      OriginalTotal.shiftFromPhysical (mapBase f b).physical := by
    funext i
    rw [shift_natural,physical_natural]
  rw [hs]
  congr 1
  congr 1
  split
  · rw [map_inv_mat,map_mul_mat,hV,hJ]
  · rw [map_inv_mat,map_mul_mat,hVo,hJ]

theorem total_natural (s : Receiving.Source F) (h : Fin 8) :
    (Receiving.total s h).map f=
      Receiving.total (⟨mapBase f s.base,fun _ => 0⟩ : Receiving.Source E) h := by
  unfold Receiving.total
  split
  · rw [donor_natural,physical_natural]
  · exact shifted_natural f _ _

theorem slice_natural (T : Fin 8 → Matrix (Fin 8) (Fin 8) F) (h : Fin 8) :
    (Receiving.sliceChange T h).map f=
      Receiving.sliceChange (fun k => (T k).map f) h := by
  unfold Receiving.sliceChange
  split
  · rw [map_add_mat,map_smul_mat,map_ofNat]
  · rfl
end Naturality

def referenceSource : Receiving.Source K := ⟨referenceBase,fun _ => 0⟩

theorem referenceBase_natural :
    mapBase fieldMap RelativeTarget.base=referenceBase := by
  unfold mapBase RelativeTarget.base referenceBase RelativeGraphSource.referenceSeries
  simp only [fieldMap_base]

theorem reference_total (k : Fin 8) :
    (RelativeTarget.totalField k).map fieldMap=
      Receiving.sliceChange (Receiving.total referenceSource) k := by
  unfold RelativeTarget.totalField
  rw [slice_natural]
  have he : (fun j => (Receiving.total RelativeTarget.source j).map fieldMap)=
      Receiving.total referenceSource := by
    funext j
    rw [total_natural]
    change Receiving.total (⟨mapBase fieldMap RelativeTarget.base,fun _ => 0⟩ : Receiving.Source K) j=_
    rw [referenceBase_natural]
    rfl
  rw [he]

theorem slices_total (k : Fin 8) :
    slices 0 k+slices 1 k=(RelativeTarget.totalField k).map fieldMap := by
  rw [reference_total]
  have h := RelativeTransport.transported_total referenceBase actualSource actualInput
    frame referenceSource rfl
  ext i j
  have he := congrFun (congrFun h k) (entryIndex i j)
  simpa only [Matrix.add_apply,RelativeTransport.full,entryIndex_left,
    entryIndex_right,actualFlat,slices] using he

theorem packed_total (i : Fin 256) :
    let k := Fin.ofNat 8 (i.val/32)
    let j := Fin.ofNat 32 i.val
    (slices 0 k+slices 1 k)
      (Spectral.TransferJacobian.row j)
      (Spectral.TransferJacobian.col (RationalAnchor.parity k) j)=
        ctx.emb (RelativeSourceSubstitution.baseMap (RelativeTarget.packed i)) := by
  dsimp only
  rw [slices_total,packed_reference]
  rfl

variable (hc : ∀ g i j,
  Commute (Receiving.aggregate actualSource actualInput g i*
    Receiving.inv (RelativeCommuteTransport.oldReference g))
    (Receiving.aggregate actualSource actualInput g j*
    Receiving.inv (RelativeCommuteTransport.oldReference g)))

/-- All 256 equations are instantiated with the actual varying
target; there is no remaining independent total-equality input. -/
theorem actual_totals (i : Fin 256) :
    MvPowerSeries.subst (RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc))
      (RelativeAugmentedChart.total i-RelativeTarget.target i)=0 :=
  RelativeSourceSubstitution.totals (RelativeActualPair.actualPair hc) packed_total i

theorem actual_source_equations :
    (∀ i, MvPowerSeries.constantCoeff
      (RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc) i)=0) ∧
    (∀ i : Fin 256, MvPowerSeries.subst
      (RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc))
      (RelativeAugmentedChart.total i-RelativeTarget.target i)=0) ∧
    MvPowerSeries.subst (RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc))
      RelativeAugmentedChart.h=0 :=
  ⟨RelativeActualPair.actual_centered hc,actual_totals hc,RelativeActualPair.actual_rankFour hc⟩

end
end Brent.Paper2.Residual.RelativeTargetBinding
