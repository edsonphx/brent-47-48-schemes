import Brent.Paper2.Nonlinear.FixedRulingPolarization
import Brent.Paper2.Nonlinear.FiniteBoundaryCubic
import Brent.Paper2.Nonlinear.PhysicalResolventBalance
import Brent.Paper2.Nonlinear.SingularReferenceCubic

/-! Close the pure and mixed cubic coefficients in the actual
receiving chart on the physical unit open. The graph-only
polarization certificate is used through its physical binding;
no assumed trace equality or sampled cubic relation is retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualCubicClosure
open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualDonorCancellation ActualPureCubic ActualMixedCubic
open FixedRulingPolarization CubicHomogeneousPolarization
open PhysicalReference (refR refU rulingRatio)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The cubic coefficient identities use the physical reference balance.
The donor unit is still supplied independently by hδ. -/
theorem actual_cubic_coefficients_of_unit_reference (b : GraphBase K) (v : Input K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hQ : (Q b).det≠0) (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hE : Ec b≠0) (hr : b.r≠0)
    (hW : (fixedPencil b (rulingRatio b)).det≠0)
    (hn : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0)
    (l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (hp : l*m=v.u*ruling b (gauge b) 0-b.A)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hlR : (refR b l).det≠0) (hmR : (refR b m).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0) :
    let s := EtaArchive.actualSource b
    let q := chartCoeff b l m
    q.ccc=0 ∧ q.ddd=0 ∧
      q.ccd*mixRight s l m 0=q.cdd*mixLeft s l m 0 := by
  dsimp only
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let d := mixRight s l m 0
  have hd := donorRefUnit b u.physical hδ
  have hc := ActualRulingRatio.cgDen_ne b u
  have hS : S s v=shift (X b) l*shift (X b) m :=
    S_factor s v l m hs hp
  have hSu : (S s v).det≠0 := S_unit s v l m hS hl hm
  have hratio := actual_boundary_ratio b u hδ hM h0
  obtain ⟨ha,he⟩ := GraphMixingObstruction.actual_mix_units_iff b v l m u hδ hM h0 hs hp hne hn
  have hau : a≠0 := ha.mpr hE
  have hdu : d≠0 := he.mpr hE
  have hbl := reference_direction_balanced b u.physical hd hc hr l hlL
  have hbm := reference_direction_balanced b u.physical hd hc hr m hmL
  have hq := Q_inverse_trace b u.physical hd hQ hc hr l m hne hl hm
    hlR hmR hlL hmL hbl hbm
  have hf := actual_fixed_trace b u (rulingRatio b) hratio hE hW
  have hdir : d • (-refU b l)+(-a) • refU b m=
      (-Ec b) • (L s v*fixedPencil b (rulingRatio b)) :=
    actual_mixed_direction b v u.physical hd l m _ hne hratio hS hl hm hlL hmL
  have hb : balanced ((-Ec b) • (L s v*fixedPencil b (rulingRatio b))) := by
    rw [← hdir]
    exact PhysicalResolventBalance.top_balanced s v l m d (-a)
      u.physical hd hc hr hS hl hm hlL hmL
  have hpol := fixed_trace_to_mixed b v u.physical hd hQ h0 hE hW hSu hf hq hb
  obtain ⟨hleft,hright⟩ := actual_pure_cubic b u.physical hd hc hr l m hlR hlL hmR hmL
  refine ⟨hleft,hright,?_⟩
  apply actual_mixed_of_polarization s l m hau hdu hleft hright
  change homogeneous (block (R b.physical 1) 0)
      (block (d • (-refU b l)+(-a) • refU b m) 0)=
    homogeneous (block (R b.physical 1) 1)
      (block (d • (-refU b l)+(-a) • refU b m) 1)
  rw [hdir]
  exact hpol

/-- The singular physical resolvent has zero cubic coefficients; combining
that case with the reference argument removes both Q and intertwiner units. -/
theorem actual_cubic_coefficients_of_reference (b : GraphBase K) (v : Input K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hE : Ec b≠0) (hr : b.r≠0)
    (hW : (fixedPencil b (rulingRatio b)).det≠0)
    (hn : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0)
    (l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (hp : l*m=v.u*ruling b (gauge b) 0-b.A)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hlR : (refR b l).det≠0) (hmR : (refR b m).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0) :
    let s := EtaArchive.actualSource b
    let q := chartCoeff b l m
    q.ccc=0 ∧ q.ddd=0 ∧
      q.ccd*mixRight s l m 0=q.cdd*mixLeft s l m 0 := by
  by_cases hQ : (Q b).det≠0
  · exact actual_cubic_coefficients_of_unit_reference b v u hδ hQ hM h0 hE hr hW hn
      l m hne hs hp hl hm hlR hmR hlL hmL
  · have hQ0 : (Q b).det=0 := not_ne_iff.mp hQ
    obtain ⟨hccc,hccd,hcdd,hddd⟩ :=
      SingularReferenceCubic.chart_cubic_coefficients_zero b u.physical
        (donorRefUnit b u.physical hδ) (ActualRulingRatio.cgDen_ne b u)
        hr hQ0 l m hlL hmL
    dsimp only
    refine ⟨hccc,hddd,?_⟩
    rw [hccd,hcdd,zero_mul,zero_mul]

/-- Compatibility form of the original coefficient theorem. The intertwiner
premise is no longer used in its proof. -/
theorem actual_cubic_coefficients (b : GraphBase K) (v : Input K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hN : (blockAt (intertwiner b) 0 1).det≠0)
    (hQ : (Q b).det≠0) (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hE : Ec b≠0) (hr : b.r≠0)
    (hW : (fixedPencil b (rulingRatio b)).det≠0)
    (hn : rulingRatio b*cg b.physical+b.A*(rulingRatio b)^2-1≠0)
    (l m : K) (hne : l≠m)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (hp : l*m=v.u*ruling b (gauge b) 0-b.A)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hlR : (refR b l).det≠0) (hmR : (refR b m).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0) :
    let s := EtaArchive.actualSource b
    let q := chartCoeff b l m
    q.ccc=0 ∧ q.ddd=0 ∧
      q.ccd*mixRight s l m 0=q.cdd*mixLeft s l m 0 := by
  exact actual_cubic_coefficients_of_reference b v u hδ hM h0 hE hr hW hn
    l m hne hs hp hl hm hlR hmR hlL hmL

end Brent.Paper2.Nonlinear.Receiving.ActualCubicClosure
