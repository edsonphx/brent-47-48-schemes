import Brent.Paper2.Residual.RelativeFixedRuling

/-! Explicit even receiver derivative in the u and a directions.
No eta coefficients enter these two slices. The root derivative
is a closed rational determinant replay on two 4 by 4 blocks. -/
namespace Brent.Paper2.Residual.RelativeEvenDerivative
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeJetArithmetic
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase rulingU receivingA)
open RelativeReceivingRoot
open RelativeSourceJets (jet first)
open PhysicalSource (M8)
noncomputable section

local notation "s" => actualSource
local notation "v" => actualInput
local notation "b" => movingBase
local notation "s₀" => Receiving.anchorSource
local notation "v₀" => Receiving.anchorInput
local notation "b₀" => Receiving.anchorBase
local notation "g" => Receiving.gauge b
local notation "g₀" => Receiving.gauge b₀

def du (j : Fin 3) : Rat := if j=1 then 1 else 0
def da (j : Fin 3) : Rat := if j=2 then 1 else 0
def D₀ : M8 (K:=Rat) := PhysicalSource.D b₀.physical 0
def D₁ : M8 (K:=Rat) := PhysicalSource.D b₀.physical 1
def R₀ : M8 (K:=Rat) := PhysicalSource.R b₀.physical 0
def R₁ : M8 (K:=Rat) := PhysicalSource.R b₀.physical 1
def Q₀ : M8 (K:=Rat) := Receiving.Q b₀
def S₀ : M8 (K:=Rat) := Receiving.S s₀ v₀
def L₀ : M8 (K:=Rat) := Receiving.L s₀ v₀
def p₀ : Rat := Receiving.ruling b₀ g₀ 0
def p₁ : Rat := Receiving.ruling b₀ g₀ 1
def c₀ : Rat := PhysicalSource.cg b₀.physical
def Sdot (j : Fin 3) : M8 (K:=Rat) :=
  du j • (p₀ • (1 : M8 (K:=Rat))-p₁ • Receiving.X b₀)
def offsetDot (j : Fin 3) : M8 (K:=Rat) :=
  Sdot j*R₁-Q₀*(da j • D₁)

def dual (A B : M8 (K:=Rat)) : Matrix (Fin 8) (Fin 8) (DualNumber Rat) :=
  fun i k => ⟨A i k,B i k⟩

def cubicAt : M8 (K:=Rat) := offsetMark+v₀.b • slopeMark

def determinantJet (A B : M8 (K:=Rat)) : Rat :=
  (SmallDet.det4 (block4 (dual A B) 0)-
    SmallDet.det4 (block4 (dual A B) 1)).snd

def cubicPartial : Rat :=
  (cubicPolynomial offsetMark slopeMark).derivative.eval v₀.b

def bdot (j : Fin 3) : Rat := -determinantJet cubicAt (offsetDot j)/cubicPartial

def Ldot (j : Fin 3) : M8 (K:=Rat) :=
  -(Q₀*Receiving.inv S₀*Sdot j*Receiving.inv S₀)

def mnDot (j : Fin 3) : Rat :=
  da j*(-c₀-v₀.u*p₁)-v₀.a*du j*p₁+
    bdot j*(v₀.u*p₀-b₀.A)+v₀.b*du j*p₀

def evenDot (j : Fin 3) : M8 (K:=Rat) :=
  Ldot j*(v₀.a • D₀+Receiving.mn s₀ v₀ • D₁)+
  L₀*(da j • D₀+mnDot j • D₁)

theorem u_d (j : Fin 3) : d j U_regular=du j := by
  rw [d_of_series j rulingU]
  exact congrArg (fun x : DualNumber Rat => x.snd) (RelativeSourceJets.rulingU_jet j)

theorem a_d (j : Fin 3) : d j a_regular=da j := by
  rw [d_of_series j receivingA]
  exact congrArg (fun x : DualNumber Rat => x.snd) (RelativeSourceJets.receivingA_jet j)

variable (j : Fin 3) (hj : j≠0)
include hj

theorem D_d (k : Fin 4) :
    dmat j (RelativeMovingRegular.donor_regular k)=0 :=
  RelativeFixedGraphJets.matrix_derivative
    (RelativeFixedGraphJets.donor_regular j hj k) _

theorem R_d (k : Fin 4) :
    dmat j (RelativeMovingRegular.receiver_regular k)=0 :=
  RelativeFixedGraphJets.matrix_derivative
    (RelativeFixedGraphJets.receiver_regular j hj k) _

theorem Q_d : dmat j Q_regular=0 :=
  RelativeFixedGraphJets.matrix_derivative (RelativeFixedRuling.Q_fixed j hj) _

def rulingAt : MatAt ctx
    (Receiving.ruling b g 0 • (1 : M8 (K:=K))-Receiving.ruling b g 1 • Receiving.X b)
    (p₀ • (1 : M8 (K:=Rat))-p₁ • Receiving.X b₀) :=
  matrix_sub ctx (matrix_smul ctx (ruling_regular 0) (matrix_one ctx))
    (matrix_smul ctx (ruling_regular 1) X_regular)

theorem ruling_d : dmat j rulingAt=0 :=
  RelativeFixedGraphJets.matrix_derivative
    (RelativeFixedGraphJets.matrix_sub
      (RelativeFixedGraphJets.matrix_smul (RelativeFixedRuling.ruling_fixed j hj 0)
        (RelativeFixedGraphJets.matrix_one j))
      (RelativeFixedGraphJets.matrix_smul (RelativeFixedRuling.ruling_fixed j hj 1)
        (RelativeFixedRuling.X_fixed j hj))) _

theorem S_d (x : K) : dmat j (S_regular x)=Sdot j := by
  rw [dmat_congr j _ (matrix_add ctx Q_regular (matrix_smul ctx U_regular rulingAt))
    (by simp [Receiving.S,Receiving.cache_eq]),
    dmat_add,dmat_smul,Q_d j hj,ruling_d j hj,u_d]
  simp [Sdot]

theorem offset_d : dmat j offset_regular=offsetDot j := by
  rw [dmat_congr j _ (matrix_sub ctx
    (matrix_mul ctx (S_regular 0) (RelativeMovingRegular.receiver_regular 1))
    (matrix_mul ctx Q_regular (matrix_smul ctx a_regular
      (RelativeMovingRegular.donor_regular 1)))) rfl,
    dmat_sub,dmat_mul,dmat_mul,dmat_smul,S_d j hj,R_d j hj,
    D_d j hj,Q_d j hj,a_d]
  simp [offsetDot,D₁,R₁,Q₀]

theorem slope_d : dmat j slope_regular=0 := by
  rw [dmat_congr j _ (matrix_mul ctx Q_regular
    (RelativeMovingRegular.donor_regular 0)) rfl,dmat_mul,Q_d j hj,D_d j hj]
  simp

theorem coeff0_jet : coeff0.map (jet j)=dual offsetMark (offsetDot j) := by
  ext i k
  apply TrivSqZeroExt.ext
  · exact RegularAt.lift_mark ctx _
  · exact congrFun (congrFun (offset_d j hj) i) k

theorem coeff1_jet : coeff1.map (jet j)=dual slopeMark 0 := by
  ext i k
  apply TrivSqZeroExt.ext
  · exact RegularAt.lift_mark ctx _
  · exact congrFun (congrFun (slope_d j hj) i) k

theorem cubic_numerator :
    ((p.map (jet j)).eval (TrivSqZeroExt.inl v₀.b)).snd=
      determinantJet cubicAt (offsetDot j) := by
  rw [p,map_cubicPolynomial,coeff0_jet j hj,coeff1_jet j hj,cubicPolynomial_eval]
  have he : dual offsetMark (offsetDot j)+
      (TrivSqZeroExt.inl v₀.b : DualNumber Rat) • dual slopeMark 0=
      dual cubicAt (offsetDot j) := by
    ext i k
    apply TrivSqZeroExt.ext <;>
      simp [dual,cubicAt,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  rw [he]
  rfl

theorem b_d : d j b_regular=bdot j := by
  rw [d_of_series j receivingB,RelativeSourceJets.receivingB_first,
    cubic_numerator j hj]
  rfl

theorem L_d : dmat j RelativeAggregateRegular.L_regular=Ldot j := by
  rw [dmat_congr j _ (matrix_mul ctx Q_regular
    (matrix_inv ctx (S_regular v.b) RelativeAggregateRegular.S_anchor_nonzero))
    (by simp [Receiving.L,Receiving.cache_eq]),dmat_mul,Q_d j hj,
    dmat_inv,S_d j hj]
  simp [Ldot,Q₀,S₀,Matrix.mul_assoc,Matrix.mul_neg]

theorem mn_d : d j RelativeAggregateRegular.mn_regular=mnDot j := by
  let h0 := ruling_regular 0
  let h1 := ruling_regular 1
  let hc := RelativeMovingRegular.cg_regular
  let hA := RelativeMovingRegular.A_regular
  have h0d := (RelativeFixedRuling.ruling_fixed j hj 0).derivative h0
  have h1d := (RelativeFixedRuling.ruling_fixed j hj 1).derivative h1
  have hcd := (RelativeFixedGraphJets.cg_regular j hj).derivative hc
  have hAd := (RelativeFixedGraphJets.A_regular j hj).derivative hA
  rw [d_congr j _ (RegularAt.add ctx
    (RegularAt.mul ctx a_regular (RegularAt.sub ctx (RegularAt.neg ctx hc)
      (RegularAt.mul ctx U_regular h1)))
    (RegularAt.mul ctx b_regular (RegularAt.sub ctx (RegularAt.mul ctx U_regular h0) hA))) rfl]
  simp only [d_add,d_mul,d_sub,d_neg,u_d,a_d,b_d j hj,h0d,h1d,hcd,hAd]
  unfold mnDot c₀ p₀ p₁
  ring

theorem even_d : dmat j (RelativeAggregateRegular.receiving_regular 0)=evenDot j := by
  rw [dmat_congr j _ (matrix_add ctx (RelativeMovingRegular.receiver_regular 0)
    (matrix_mul ctx RelativeAggregateRegular.L_regular (matrix_add ctx
      (matrix_smul ctx a_regular (RelativeMovingRegular.donor_regular 0))
      (matrix_smul ctx RelativeAggregateRegular.mn_regular
        (RelativeMovingRegular.donor_regular 1)))))
    (by simp [Receiving.receiving,Receiving.cache_eq]),
    dmat_add,dmat_mul,dmat_add,dmat_smul,dmat_smul,
    R_d j hj,D_d j hj,D_d j hj,L_d j hj,a_d,mn_d j hj]
  simp only [evenDot,D₀,D₁,L₀,smul_zero,zero_add,add_zero]
  abel

/-- The only four rational entries needed after the first-row
elimination. They are independent of the odd correction archive. -/
def lowerReplay : Matrix (Fin 2) (Fin 2) Rat :=
  fun i k => evenDot (Fin.succ k) 0 (Fin.castLE (by decide : 2≤8) i)

theorem lowerReplay_binding (i k : Fin 2) :
    dmat (Fin.succ k) (RelativeAggregateRegular.receiving_regular 0)
      0 (Fin.castLE (by decide : 2≤8) i)=lowerReplay i k := by
  rw [even_d _ (by simp)]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lowerReplay_certificate :
    ∀ i k : Fin 2, RationalReduction.good (p:=3943) (lowerReplay i k) ∧
      RationalReduction.red (p:=3943) (lowerReplay i k)=
        ActualAnchor.verticalMinorF (Fin.succ i) (Fin.succ k) := by
  unfold RationalReduction.good
  decide +kernel

end
end Brent.Paper2.Residual.RelativeEvenDerivative
