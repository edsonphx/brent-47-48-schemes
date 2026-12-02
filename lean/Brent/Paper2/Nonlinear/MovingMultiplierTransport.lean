import Brent.Paper2.Nonlinear.MovingInversePencilTransport
import Brent.Paper2.Nonlinear.Agent36GraphClosurePhysicalJet

/-! The original ruling multiplier, transported through the actual
regular ring. The transverse root product has velocity one. Its
inverse equation determines the full multiplier jet. -/
namespace Brent.Paper2.Nonlinear.MovingReferenceTransport
open Receiving Receiving.FirstJetPath Receiving.Agent26CrossBoundary
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent2RegularRootJet (localJet)
open Agent2MovingTransport ModularRegularAt
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def transverse : K := firstRoot*secondRoot+base.A

theorem transverse_regular : At (ctx o) transverse 0 := by
  have h := ModularRegularAt.add (ctx o)
    (ModularRegularAt.mul (ctx o) (first_regular o)
      (Agent27RankReference.second_regular o)) (Agent27RankPhysical.A_regular o)
  have hz : CrossRuling.ell o*CrossRuling.mu o+anchor.A=0 := by
    fin_cases o <;> decide
  simpa only [transverse,hz] using h

theorem transverse_transport :
    transport (ctx o) (localJet o) (transverse_regular o)=(⟨0,1⟩ : DualNumber (L o)) := by
  rw [transport_congr (ctx o) (localJet o) (transverse_regular o)
    (ModularRegularAt.add (ctx o)
      (ModularRegularAt.mul (ctx o) (first_regular o)
        (Agent27RankReference.second_regular o)) (Agent27RankPhysical.A_regular o)) rfl,
    normalized_transport]
  rfl

theorem graph_ratio_transport :
    transport (ctx o) (localJet o) (Agent27RankReference.ratio_regular o)=
      constantJet (rulingRatio (physicalBase o)) := by
  rw [ratio_transport]
  change constantJet (Agent31GraphRankJet.p o)=_
  rw [← Receiving.Agent35CrossComplement.agent54_graph_ratio o]

theorem direction_regular :
    MatAt (ctx o) (dir base (rulingRatio base)) (dir anchor (rulingRatio anchor)) :=
  matrix_sub (ctx o) (matrix_one (ctx o))
    (matrix_smul (ctx o) (Agent27RankReference.ratio_regular o)
      (Agent27RankReference.x_regular o))

theorem fixed_direction_transport :
    transportMatrix (ctx o) (localJet o) (direction_regular o)=
      dj (dir (physicalBase o) (rulingRatio (physicalBase o))) 0 := by
  change transportMatrix (ctx o) (localJet o)
    (matrix_sub (ctx o) (matrix_one (ctx o))
      (matrix_smul (ctx o) (Agent27RankReference.ratio_regular o)
        (Agent27RankReference.x_regular o)))=_
  rw [transportMatrix_sub,transportMatrix_one,transportMatrix_smul,
    graph_ratio_transport,X_transport]
  change 1-constantJet (rulingRatio (physicalBase o)) •
    dj (Receiving.X (physicalBase o)) 0=_
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;>
    simp [dj,constantJet,dir,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]

/-- Rewrite the original S expression using the original ordered
input; no new transverse parameter or independent root is inserted. -/
theorem ruling_matrix_formula :
    Receiving.S (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0)=
      Receiving.Q base+transverse • dir base (rulingRatio base) := by
  have hp := Agent34PhysicalUnits.ruling_zero_nonzero o
  have h0 : (Agent34PhysicalUnits.orderedInput 0 0).u*
      Receiving.ruling base (gauge base) 0=transverse :=
    div_mul_cancel₀ _ hp
  have h1 : (Agent34PhysicalUnits.orderedInput 0 0).u*
      Receiving.ruling base (gauge base) 1=transverse*rulingRatio base := by
    unfold Agent34PhysicalUnits.orderedInput transverse rulingRatio
    dsimp only
    ring
  simp only [Receiving.S,cache_eq,EtaArchive.actualSource,smul_sub,smul_smul,
    h0,h1,dir]
  simp only [smul_sub,smul_smul]

theorem ruling_matrix_regular :
    MatAt (ctx o)
      (Receiving.S (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0))
      (Receiving.Q anchor) := by
  rw [ruling_matrix_formula o]
  simpa using matrix_add (ctx o) (Agent27RankReference.q_regular o)
    (matrix_smul (ctx o) (transverse_regular o) (direction_regular o))

theorem ruling_matrix_transport :
    transportMatrix (ctx o) (localJet o) (ruling_matrix_regular o)=
      epsS (physicalBase o) (rulingRatio (physicalBase o)) := by
  rw [transportMatrix_congr (ctx o) (localJet o) (ruling_matrix_regular o)
    (matrix_add (ctx o) (Agent27RankReference.q_regular o)
      (matrix_smul (ctx o) (transverse_regular o) (direction_regular o)))
    (ruling_matrix_formula o)]
  rw [transportMatrix_add,transportMatrix_smul,Q_transport,
    transverse_transport,fixed_direction_transport]
  change dj (Receiving.Q (physicalBase o)) 0+
    (⟨0,1⟩ : DualNumber (L o)) •
      dj (dir (physicalBase o) (rulingRatio (physicalBase o))) 0=_
  rw [dj_smul,dj_add]
  simp [epsS]

theorem multiplier_regular :
    MatAt (ctx o)
      (Receiving.L (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0))
      (1 : Matrix (Fin 8) (Fin 8) E) := by
  have hQ : (Receiving.Q anchor).det≠0 := by decide
  have h := matrix_mul (ctx o) (Agent27RankReference.q_regular o)
    (matrix_inv (ctx o) (ruling_matrix_regular o) hQ)
  simpa only [Receiving.L,cache_eq,inv_right _ hQ] using h

/-- Naturality of the original physical multiplier, including its
nilpotent coefficient. The inverse is determined by the same S equation. -/
theorem multiplier_transport :
    transportMatrix (ctx o) (localJet o) (multiplier_regular o)=
      epsL (physicalBase o) (rulingRatio (physicalBase o)) := by
  let C := ctx o
  let f := localJet o
  let S := Receiving.S (EtaArchive.actualSource base) (Agent34PhysicalUnits.orderedInput 0 0)
  have hS : S.det≠0 := regular_nonzero C (matrix_det C (ruling_matrix_regular o))
    (by decide)
  have hg : Receiving.L (EtaArchive.actualSource base)
      (Agent34PhysicalUnits.orderedInput 0 0)*S=Receiving.Q base := by
    simp only [Receiving.L,cache_eq]
    rw [mul_assoc,inv_left _ hS,mul_one]
  have ht := transportMatrix_congr C f
    (matrix_mul C (multiplier_regular o) (ruling_matrix_regular o))
    (Agent27RankReference.q_regular o) hg
  rw [transportMatrix_mul,ruling_matrix_transport,Q_transport] at ht
  let b := physicalBase o
  let p := rulingRatio b
  have hQ : (Receiving.Q b).det≠0 :=
    (Receiving.Agent57GraphAxis.physical_graph_chart o 0 b.A⁻¹).Qunit
  let J := Worker17.inverseJet (Receiving.Q b) (dir b p)
  have hj : epsS b p*J=1 := by
    change dj _ _*Worker17.inverseJet _ _=1
    rw [Worker17.inverseJet_right _ _ hQ]
    exact matrixJet_one
  have he : transportMatrix C f (multiplier_regular o)*epsS b p=
      epsL b p*epsS b p := by
    rw [ht,Receiving.Agent36GraphClosure.epsL_right_binding_rootfree b p hQ]
    rfl
  have hc := congrArg (fun M : Jet8 (L o) => M*J) he
  simpa only [mul_assoc,hj,mul_one] using hc

end
end Brent.Paper2.Nonlinear.MovingReferenceTransport
