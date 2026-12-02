import Brent.Paper2.Graph.RelativeDerivative
import Brent.Paper2.Spectral.AdicRoot

/-! Solve the actual common-modulus graph relation for y over a
formal parameter ring at the relative anchor. The other parameters
may move simultaneously; this is not just the rational tangent line. -/
namespace Brent.Paper2.Graph.RelativeFormalLift
open MvPowerSeries
open Brent.Paper2.Spectral.AdicRoot

variable {R : Type*} [CommRing R]

noncomputable def graphEquation (A T z c : R) : Polynomial R :=
  let q := (A+T)^2
  let K := (A+1)*(A+T^2)
  let F := ((T+1)*z+2*T)*((T+1)*z+2)
  Polynomial.C (c*q*q*z*F)+Polynomial.C ((1-c)*4*T*K*q*z*(z+2))*Polynomial.X-
    Polynomial.C (16*A*T*T*K*(z+2))*Polynomial.X^2

theorem graph_eval (A T z y c : Rat) :
    (graphEquation A T z c).eval y =
      c*ActualGraph.g1 A T z y+ActualGraph.g0 A T z y := by
  simp only [graphEquation,Polynomial.eval_sub,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  simp only [ActualGraph.g1,ActualGraph.g0,ActualGraph.q,
    ActualGraph.κbase,ActualGraph.pencil]
  ring

theorem map_graphEquation {S : Type*} [CommRing S] (f : R →+* S)
    (A T z c : R) :
    (graphEquation A T z c).map f=graphEquation (f A) (f T) (f z) (f c) := by
  simp only [graphEquation,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_ofNat,
    map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]

theorem anchor_zero :
    (graphEquation (3 : Rat) 5 (-6) (-2275/5696)).eval (-5/2)=0 := by
  rw [graph_eval]
  simpa only [ActualGraph.relative_c] using
    ActualGraph.graph_relation (3 : Rat) 5 (-6) (-5/2) ActualGraph.relative_g1_ne

theorem anchor_derivative :
    (graphEquation (3 : Rat) 5 (-6) (-2275/5696)).derivative.eval (-5/2)=
      189288960/89 := by
  simp only [graphEquation,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_C,Polynomial.derivative_X,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_natCast,Polynomial.eval_C,Polynomial.eval_X]
  decide +kernel

theorem lift {σ : Type} [Fintype σ]
    (A T z c : MvPowerSeries σ Rat)
    (hA : constantCoeff A=3) (hT : constantCoeff T=5)
    (hz : constantCoeff z= -6) (hc : constantCoeff c= -2275/5696) :
    ∃ y : MvPowerSeries σ Rat, constantCoeff y= -5/2 ∧
      (graphEquation A T z c).eval y=0 := by
  let p := graphEquation A T z c
  let a : MvPowerSeries σ Rat := MvPowerSeries.C (-5/2)
  have hp : p.map constantCoeff=graphEquation (3 : Rat) 5 (-6) (-2275/5696) := by
    dsimp [p]
    rw [map_graphEquation,hA,hT,hz,hc]
  have h0 : constantCoeff (p.eval a)=0 := by
    rw [← Polynomial.eval_map_apply,hp]
    simpa [a] using anchor_zero
  have hd : IsUnit (constantCoeff (p.derivative.eval a)) := by
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,hp]
    have ha : constantCoeff a= -5/2 := by simp [a]
    rw [ha,anchor_derivative]
    exact (by norm_num : (189288960/89 : Rat)≠0).isUnit
  obtain ⟨y,hy,hm⟩ := lift_simple_root p a h0 hd
  exact ⟨y,by simpa [a] using hm,hy⟩

end Brent.Paper2.Graph.RelativeFormalLift
