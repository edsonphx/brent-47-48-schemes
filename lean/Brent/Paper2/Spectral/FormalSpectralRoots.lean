import Brent.Paper2.Spectral.FormalJointProjectors

/-! The three spectral roots lift simultaneously over the complete
parameter ring. Their inverses are obtained from their nonzero
constant coefficients. All roots are lifted over the same ring. -/
namespace Brent.Paper2.Spectral.FormalSpectralRoots
open MvPowerSeries JointProjectors
variable {σ K : Type} [Fintype σ] [Field K] [CharZero K]
abbrev R := MvPowerSeries σ K

theorem lift_unit (q : R (σ:=σ) (K:=K)) (r : K)
    (hr : r*r=constantCoeff q) (hn : r≠0) :
    ∃ u : (R (σ:=σ) (K:=K))ˣ,
      (u : R (σ:=σ) (K:=K))*(u : R (σ:=σ) (K:=K))=q ∧
      constantCoeff (u : R (σ:=σ) (K:=K))=r := by
  obtain ⟨x,hx,hm⟩ := lift_square_root q r hr hn
  have hu : IsUnit x := isUnit_iff_constantCoeff.mpr (hm ▸ hn.isUnit)
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,by simpa [hu] using hx,by simpa [hu] using hm⟩

theorem unit_inverse_mark (u : (R (σ:=σ) (K:=K))ˣ) (r : K)
    (h : constantCoeff (u : R (σ:=σ) (K:=K))=r) :
    constantCoeff (↑u⁻¹ : R (σ:=σ) (K:=K))=r⁻¹ := by
  have hu := congrArg constantCoeff (Units.mul_inv u)
  rw [map_mul,h,map_one] at hu
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hu)

noncomputable def half : R (σ:=σ) (K:=K) := MvPowerSeries.C (1/2 : K)
theorem half_add : (half : R (σ:=σ) (K:=K))+half=1 := by
  rw [half,← map_add,show (1/2 : K)+1/2=1 by norm_num,map_one]

structure Roots (eta chi : R (σ:=σ) (K:=K)) (k : (R (σ:=σ) (K:=K))ˣ) where
  eps : (R (σ:=σ) (K:=K))ˣ
  lam : (R (σ:=σ) (K:=K))ˣ
  mu : (R (σ:=σ) (K:=K))ˣ
  eps_square : (eps : R (σ:=σ) (K:=K))*(eps : R (σ:=σ) (K:=K))= -eta
  lam_square : (lam : R (σ:=σ) (K:=K))*(lam : R (σ:=σ) (K:=K))=
    -(↑k⁻¹ : R (σ:=σ) (K:=K))*chi
  mu_square : (mu : R (σ:=σ) (K:=K))*(mu : R (σ:=σ) (K:=K))= -(k : R (σ:=σ) (K:=K))

theorem exists_roots (eta chi : R (σ:=σ) (K:=K)) (k : (R (σ:=σ) (K:=K))ˣ)
    (e l m : K)
    (he : e*e= -constantCoeff eta)
    (hl : l*l= -(constantCoeff (k : R (σ:=σ) (K:=K)))⁻¹*constantCoeff chi)
    (hm : m*m= -constantCoeff (k : R (σ:=σ) (K:=K)))
    (he0 : e≠0) (hl0 : l≠0) (hm0 : m≠0) :
    ∃ r : Roots eta chi k,
      constantCoeff (r.eps : R (σ:=σ) (K:=K))=e ∧
      constantCoeff (r.lam : R (σ:=σ) (K:=K))=l ∧
      constantCoeff (r.mu : R (σ:=σ) (K:=K))=m := by
  obtain ⟨u,hu,hu0⟩ := lift_unit (-eta) e (by simpa using he) he0
  obtain ⟨v,hv,hv0⟩ := lift_unit (-(↑k⁻¹ : R (σ:=σ) (K:=K))*chi) l
    (by rw [map_mul,map_neg,unit_inverse_mark k _ rfl]; exact hl) hl0
  obtain ⟨w,hw,hw0⟩ := lift_unit (-(k : R (σ:=σ) (K:=K))) m
    (by simpa using hm) hm0
  exact ⟨⟨u,v,w,hu,hv,hw⟩,hu0,hv0,hw0⟩

end Brent.Paper2.Spectral.FormalSpectralRoots
