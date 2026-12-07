import Brent.Paper2.Spectral.FormalTargetPlane

/-! Turn the actual five common-quadric coefficients into the
shifted graph data. The units eta and kappa are consequences of
the rational anchor. The construction is valid for the varying
target and both free quadric parameters. -/
namespace Brent.Paper2.Spectral.FormalTargetData
open MvPowerSeries
open FormalQuadricGraph FormalQuadricMark
open ActualGraphAnchor (lift)
open Residual.RationalAnchor (group quadCoeff quad_units)
variable {σ K : Type} [Field K] [CharZero K] [Algebra Rat K] [Fintype σ]

abbrev S := P (σ:=σ) (K:=K)
abbrev M := N (σ:=σ) (K:=K)

theorem exists_target (g : Fin 9) (a b c gamma : M) (q : Fin 5 → S)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hpa : gamma*a=a*gamma) (hpb : gamma*b= -b*gamma)
    (hpc : gamma*c= -c*gamma) (hgg : gamma*gamma=1)
    (hq : a*a+q 0 • a+q 1 • (1 : M)+q 2 • (c*c)+
      q 3 • (b*c)+q 4 • (b*b)=0)
    (ha : a.map constantCoeff=lift (group g).a)
    (hb : b.map constantCoeff=lift (group g).b)
    (hc : c.map constantCoeff=lift (group g).c)
    (hgamma : gamma.map constantCoeff=ActualGraphAnchor.gamma)
    (hm : ∀ i, constantCoeff (q i)=algebraMap Rat K (quadCoeff g i)) :
    ∃ d : Target (σ:=σ) (K:=K), AtMark g d ∧
      d.a=a ∧ d.b=b ∧ d.c=c ∧ d.gamma=gamma ∧
      2*d.alpha=q 0 ∧ d.alpha*d.alpha-d.chi=q 1 ∧
      d.eta=q 2 ∧ 2*d.eta*d.delta=q 3 ∧
      d.eta*d.delta*d.delta-(d.k : S)=q 4 := by
  let half : S := MvPowerSeries.C (1/2 : K)
  have hhalf : (2 : S)*half=1 := by
    change (2 : S)*MvPowerSeries.C (1/2 : K)=1
    rw [← map_ofNat MvPowerSeries.C 2,← map_mul]
    norm_num
  let alpha := half*q 0
  let eta := q 2
  have hEta0 : constantCoeff eta≠0 := by
    change constantCoeff (q 2)≠0
    rw [hm]
    exact (map_ne_zero_iff _ (algebraMap Rat K).injective).mpr (quad_units g).1
  have hden : IsUnit (2*eta) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [map_mul,map_ofNat]
    exact (mul_ne_zero (by norm_num) hEta0).isUnit
  let den := hden.unit
  let delta : S := (↑den⁻¹ : S)*q 3
  have hdelta : 2*eta*delta=q 3 := by
    change (2*eta)*((↑den⁻¹ : S)*q 3)=_
    rw [← hden.unit_spec,← mul_assoc,Units.mul_inv,one_mul]
  let chi := alpha*alpha-q 1
  let kval := eta*delta*delta-q 4
  have halpha : 2*alpha=q 0 := by
    dsimp only [alpha]
    rw [← mul_assoc,hhalf,one_mul]
  have hA : constantCoeff alpha=algebraMap Rat K (quadCoeff g 0/2) := by
    simp [alpha,half,hm,map_div₀,div_eq_mul_inv,mul_comm]
  have hD : constantCoeff delta=algebraMap Rat K (Residual.RationalAnchor.delta g) := by
    have hden' : constantCoeff (den : S)=
        algebraMap Rat K (2*Residual.RationalAnchor.eta g) := by
      change constantCoeff (hden.unit : S)=_
      rw [hden.unit_spec,map_mul,map_ofNat,hm 2,map_mul,map_ofNat]
      rfl
    dsimp only [delta]
    rw [map_mul,FormalSpectralRoots.unit_inverse_mark den _ hden',hm 3]
    simp [Residual.RationalAnchor.delta,map_div₀,div_eq_mul_inv,mul_comm]
  have hE : constantCoeff eta=algebraMap Rat K (Residual.RationalAnchor.eta g) := hm 2
  have hC : constantCoeff chi=algebraMap Rat K (Residual.RationalAnchor.chi g) := by
    dsimp only [chi]
    rw [map_sub,map_mul,hA,hm 1]
    simp [Residual.RationalAnchor.chi,map_div₀,pow_two]
    ring
  have hK : constantCoeff kval=algebraMap Rat K (Residual.RationalAnchor.kappa g) := by
    dsimp only [kval]
    rw [map_sub,map_mul,map_mul,hE,hD,hm 4]
    simp [Residual.RationalAnchor.kappa,pow_two]
  have hku : IsUnit kval := by
    apply isUnit_iff_constantCoeff.mpr
    rw [hK]
    exact ((quad_units g).2.1.isUnit.map (algebraMap Rat K))
  let d : Target (σ:=σ) (K:=K) := {
    a := a
    b := b
    c := c
    gamma := gamma
    alpha := alpha
    delta := delta
    eta := eta
    chi := chi
    k := hku.unit
    ab := hab
    ac := hac
    bc := hbc
    parity_a := hpa
    parity_b := hpb
    parity_c := hpc
    grading_square := hgg
    quadric := by
      rw [halpha,hdelta,hku.unit_spec]
      have h1 : alpha*alpha-chi=q 1 := by dsimp [chi]; ring
      have h4 : eta*delta*delta-kval=q 4 := by dsimp [kval]; ring
      rw [h1,h4]
      exact hq
  }
  refine ⟨d,?_,rfl,rfl,rfl,rfl,halpha,?_,rfl,hdelta,?_⟩
  · exact ⟨ha,hb,hc,hgamma,hA,hD,hE,hC,by
      change constantCoeff (hku.unit : S)=_
      rw [hku.unit_spec,hK]⟩
  · change alpha*alpha-chi=q 1
    dsimp [chi]
    ring
  · change eta*delta*delta-(hku.unit : S)=q 4
    rw [hku.unit_spec]
    dsimp [kval]
    ring

/-- The actual three-row target span and two free coefficients are
sufficient to construct the full shifted formal target data. -/
theorem from_plane (g : Fin 9) (a b c gamma : M) (v : Fin 2 → S)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hpa : gamma*a=a*gamma) (hpb : gamma*b= -b*gamma)
    (hpc : gamma*c= -c*gamma) (hgg : gamma*gamma=1)
    (ha : a.map constantCoeff=lift (group g).a)
    (hb : b.map constantCoeff=lift (group g).b)
    (hc : c.map constantCoeff=lift (group g).c)
    (hgamma : gamma.map constantCoeff=ActualGraphAnchor.gamma)
    (hv : ∀ i, constantCoeff (v i)=
      algebraMap Rat K (QuadricPlane.Anchor.free g i))
    (hu : IsUnit (FormalTargetPlane.pivot g a c).det)
    (hspan : ∃ d : Fin 3 → S, ∃ C : Matrix (Fin 3) (Fin 2) S,
      (FormalTargetPlane.base a c).mulVec d=FormalTargetPlane.rhs a ∧
      FormalTargetPlane.base a c*C=FormalTargetPlane.extra b c) :
    ∃ d : Target (σ:=σ) (K:=K), AtMark g d ∧
      d.a=a ∧ d.b=b ∧ d.c=c ∧ d.gamma=gamma ∧
      2*d.eta*d.delta=v 0 ∧ d.eta*d.delta*d.delta-(d.k : S)=v 1 := by
  let q := FormalTargetPlane.coefficients g a b c v
  obtain ⟨d,hd,ha',hb',hc',hg',h0,h1,h2,h3,h4⟩ :=
    exists_target g a b c gamma q hab hac hbc hpa hpb hpc hgg
      (FormalTargetPlane.quadric g a b c hu hspan v)
      ha hb hc hgamma (FormalTargetPlane.marked_unique g a b c v ha hb hc hv hu hspan)
  obtain ⟨hv0,hv1⟩ := FormalTargetPlane.free g a b c v
  exact ⟨d,hd,ha',hb',hc',hg',h3.trans hv0,h4.trans hv1⟩

end Brent.Paper2.Spectral.FormalTargetData
