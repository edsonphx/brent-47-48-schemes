import Brent.Paper2.Residual.ActualMovingJets

/-! The prescribed moving graph derivative is the derivative of the
actual graph coordinate, with the five common moduli fixed.
No independently fitted derivative is substituted for the graph. -/
namespace Brent.Paper2.Residual.ActualMovingFrameMark
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource
open RelativeMovingFrames
open RelativePivotHull (Hull)
open RelativeSourceJets (jet)
open ActualGroupFrames (liftMat liftMat_emb liftMat_mark)
noncomputable section

abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev M4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

def P : M2 Source := liftMat (RelativeFrameAt.rawP_regular referenceBase reference_marked)
def Q : M2 Source := liftMat (RelativeFrameAt.rawQ_regular referenceBase reference_marked)
def H : M2 Source := liftMat (RelativeFrameAt.had_regular referenceBase reference_marked)

def P₀ : M2 Rat := MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c
def Q₀ : M2 Rat := MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T
def H₀ : M2 Rat := MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T

theorem P_mark : P.map constantCoeff=P₀ := liftMat_mark _
theorem Q_mark : Q.map constantCoeff=Q₀ := liftMat_mark _
theorem H_mark : H.map constantCoeff=H₀ := liftMat_mark _

def z₀ := referenceSeries 4
def y₀ := referenceSeries 5
def z₁ := movingZ
def y₁ := movingY

def E (z y : Source) : M2 Source := z • P+y • Q
def factor (z : Source) : Source := z+1

theorem factor_nonzero (z : Source) (hz : constantCoeff z= -6) :
    IsUnit (factor z) := by
  apply isUnit_iff_constantCoeff.mpr
  rw [factor,map_add,hz,map_one]
  norm_num

def odd (z y : Source) (hz : constantCoeff z= -6) : M2 Source :=
  fun i j => E z y i j*H i j*↑(factor_nonzero z hz).unit⁻¹

theorem z₀_mark : constantCoeff z₀= -6 := by
  rw [z₀,referenceSeries_mark]; rfl

def G (z y : Source) (hz : constantCoeff z= -6) : M4 Source :=
  fun i j => if i.val/2=j.val/2 then
    (if i.val<2 then E z y else odd z y hz) (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val)
  else 0

theorem factor_inv_emb (z : Source) (hz : constantCoeff z= -6) :
    ctx.emb (↑(factor_nonzero z hz).unit⁻¹ : Source)=(ctx.emb z+1)⁻¹ := by
  have he := congrArg ctx.emb (Units.mul_inv (factor_nonzero z hz).unit)
  rw [map_mul,map_one,(factor_nonzero z hz).unit_spec,factor,map_add,map_one] at he
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using he)

theorem G_emb (z y : Source) (hz : constantCoeff z= -6) :
    (G z y hz).map ctx.emb=OriginalTotal.graph referenceBase.A referenceBase.T
      referenceBase.c (ctx.emb z) (ctx.emb y) := by
  have hP : P.map ctx.emb=MarkedGraph.rawP referenceBase.A referenceBase.T referenceBase.c :=
    liftMat_emb _
  have hQ : Q.map ctx.emb=MarkedGraph.rawQ referenceBase.A referenceBase.T := liftMat_emb _
  have hH : H.map ctx.emb=MarkedGraph.had referenceBase.A referenceBase.T := liftMat_emb _
  have hE : (E z y).map ctx.emb=OriginalTotal.graphEven referenceBase.A referenceBase.T
      referenceBase.c (ctx.emb z) (ctx.emb y) := by
    ext i j
    simp [E,OriginalTotal.graphEven,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      ← Matrix.map_apply,hP,hQ]
  ext i j
  unfold G OriginalTotal.graph
  split
  · split
    · exact congrFun (congrFun hE _) _
    · simp [odd,OriginalTotal.graphOdd,div_eq_mul_inv,map_mul,← Matrix.map_apply,
        hE,hH,factor_inv_emb z hz]
  · simp

def diff : M4 Source := G z₀ y₀ z₀_mark-G z₁ y₁ movingZ_mark

theorem diff_emb : diff.map ctx.emb=
    RelativeFrame.graphMatrix referenceBase-RelativeFrame.graphMatrix movingBase := by
  rw [diff,Matrix.map_sub,G_emb,G_emb]
  unfold RelativeFrame.graphMatrix
  rw [← same_modulus]
  rfl

def lowerInv : M4 Source := liftMat refInverse_regular

theorem lowerInv_emb : lowerInv.map ctx.emb=(↑refUnit⁻¹ : M4 K) := liftMat_emb _
theorem lowerInv_mark : lowerInv.map constantCoeff=(↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat) :=
  liftMat_mark _

def lowerPart : M4 Source := diff*lowerInv*undoLower Source

theorem sourceFrame_binding :
    sourceFrame=fun i j => if j.val<4 then (if i.val=j.val then 1 else 0)
      else lowerPart i (Fin.ofNat 4 j.val) := by
  apply Spectral.TargetSpanDescent.injective_matrix ctx.emb ctx.inj
  rw [sourceFrame_emb]
  have hundo : (undoLower Source).map ctx.emb=undoLower K := by
    ext i j; simp [undoLower,apply_ite]
  have hL : lowerPart.map ctx.emb=shear*undoLower K := by
    rw [lowerPart,Matrix.map_mul,Matrix.map_mul,diff_emb,lowerInv_emb,hundo,shear]
  ext i j
  unfold unmix
  split
  · simp [apply_ite]
  · exact (congrFun (congrFun hL i) _).symm

def qder : Rat := 3995/10563
def dEven : M2 Rat := -(P₀+qder • Q₀)
def dOdd : M2 Rat := fun i j =>
  ((dEven i j)*(-5)+((-6 : Rat) • P₀+(-5/2 : Rat) • Q₀) i j)*H₀ i j/25

def diffDerivative : M4 Rat :=
  fun i j => if i.val/2=j.val/2 then
    (if i.val<2 then dEven else dOdd) (Fin.ofNat 2 i.val) (Fin.ofNat 2 j.val)
  else 0

theorem factor_jet_inv (z : Source) (hz : constantCoeff z= -6) :
    jet 0 (↑(factor_nonzero z hz).unit⁻¹ : Source)=
      (⟨-1/5,-(jet 0 z).snd/25⟩ : DualNumber Rat) := by
  have h := congrArg (jet 0) (Units.mul_inv (factor_nonzero z hz).unit)
  rw [map_mul,map_one,(factor_nonzero z hz).unit_spec,factor,map_add] at h
  have hm := congrArg (fun x : DualNumber Rat => x.fst) h
  have hd := congrArg (fun x : DualNumber Rat => x.snd) h
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_one,
    RelativeSourceJets.jet_fst,hz,DualNumber.snd_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_one,add_zero] at hm hd
  have hv : (jet 0 (↑(factor_nonzero z hz).unit⁻¹ : Source)).fst= -1/5 := by
    linarith
  apply TrivSqZeroExt.ext
  · exact hv
  · rw [hv] at hd
    linarith

theorem diff_jet (i j : Fin 4) :
    jet 0 (diff i j)=⟨0,diffDerivative i j⟩ := by
  have hz₀ := RelativeSourceJets.reference_jet 0 4
  have hy₀ := RelativeSourceJets.reference_jet 0 5
  have hz₁ := RelativeSourceJets.movingZ_jet 0
  have hy₁ := RelativeSourceJets.movingY_jet 0
  have hP (i j : Fin 2) : (jet 0 (P i j)).fst=P₀ i j :=
    congrFun (congrFun P_mark i) j
  have hQ (i j : Fin 2) : (jet 0 (Q i j)).fst=Q₀ i j :=
    congrFun (congrFun Q_mark i) j
  have hH (i j : Fin 2) : (jet 0 (H i j)).fst=H₀ i j :=
    congrFun (congrFun H_mark i) j
  unfold diff
  rw [Matrix.sub_apply,map_sub]
  unfold G diffDerivative
  by_cases h : i.val/2=j.val/2
  · simp only [h,if_true]
    by_cases hi : i.val<2
    · simp only [hi,if_true,E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        map_add,map_mul,z₀,y₀,z₁,y₁,hz₀,hy₀,hz₁,hy₁]
      apply TrivSqZeroExt.ext <;>
        simp [RelativeTarget.baseMark,dEven,qder,DualNumber.snd_mul,hP,hQ] <;> ring
    · simp only [hi,if_false,odd,E,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        map_add,map_mul,factor_jet_inv,z₀,y₀,z₁,y₁,hz₀,hy₀,hz₁,hy₁]
      apply TrivSqZeroExt.ext <;>
        simp [RelativeTarget.baseMark,dOdd,dEven,qder,DualNumber.snd_mul,hP,hQ,hH] <;> ring
  · simp [h]

theorem lowerPart_snd (i j : Fin 4) :
    (jet 0 (lowerPart i j)).snd=
      (diffDerivative*(↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat)*undoLower Rat) i j := by
  have hI (a b : Fin 4) : (jet 0 (lowerInv a b)).fst=
      (↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat) a b :=
    congrFun (congrFun lowerInv_mark a) b
  have hU (a b : Fin 4) :
      jet 0 (undoLower Source a b)=Brent.Jets.constant Rat (undoLower Rat a b) := by
    unfold undoLower
    split <;> split <;>
      simp [map_sub,RelativeSourceJets.jet_C,Brent.Jets.constant]
  unfold lowerPart
  simp only [Matrix.mul_apply,map_sum,map_mul,hU,diff_jet]
  simp [DualNumber.snd_mul,hI,Brent.Jets.constant]

def frameDerivative : Matrix (Fin 4) (Fin 8) Rat :=
  fun i j => if j.val<4 then 0 else
    (diffDerivative*(↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat)*undoLower Rat) i (Fin.ofNat 4 j.val)

/-- Use the explicit inverse, rather than the noncomputable
unit witness, for the exact rational comparison. -/
theorem anchor_inv :
    (↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat)=
      Receiving.inv (RelativeFrame.lowerGraph Receiving.anchorBase) := by
  symm
  apply Receiving.inv_of_left
  rw [← RelativeFrameAt.anchorUnit_val,Units.inv_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem frameDerivative_binding : frameDerivative=RationalAnchor.frameDerivative := by
  rw [frameDerivative,anchor_inv]
  decide +kernel

theorem frame_snd (i : Fin 4) (j : Fin 8) :
    (jet 0 (sourceFrame i j)).snd=RationalAnchor.frameDerivative i j := by
  rw [← frameDerivative_binding,sourceFrame_binding,frameDerivative]
  split
  · split <;> simp
  · exact lowerPart_snd _ _

theorem physicalFrame_jet (s : RelativeDivisor.CompatibleSource)
    (v : Fin 2) (i : Fin 4) (j : Fin 8) :
    RelativeNormal.hullJet (physicalFrame s v i j)=
      ⟨upperSelect Rat i j,(v.val : Rat)*RationalAnchor.frameDerivative i j⟩ := by
  change RelativeNormal.hullJet (RelativeSourceSections.graphSection s v (sourceFrame i j))=_
  have hm : constantCoeff (sourceFrame i j)=upperSelect Rat i j :=
    congrFun (congrFun sourceFrame_mark i) j
  fin_cases v
  · rw [ActualMovingJets.zero_section,hm]
    simp [Brent.Jets.constant]
  · rw [ActualMovingJets.one_section]
    apply TrivSqZeroExt.ext
    · exact hm
    · simpa using frame_snd i j

end
end Brent.Paper2.Residual.ActualMovingFrameMark
