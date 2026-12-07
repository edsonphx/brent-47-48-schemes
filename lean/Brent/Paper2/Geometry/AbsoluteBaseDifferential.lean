import Brent.Paper2.Geometry.AbsoluteDivisorBinding
import Brent.Paper2.Residual.RelativeSourceJets

/-! Exact horizontal differential of the actual five raw base
coordinates. The reference z direction is omitted; A,T,s,r,y are
varied. No derivative of an auxiliary graph coordinate is counted. -/
namespace Brent.Paper2.Geometry.AbsoluteBaseDifferential
open MvPowerSeries Brent.Formal Nonlinear Residual
open AbsoluteDivisorBinding
open scoped BigOperators

def retained : Fin 5 → Fin 6 := ![0,1,2,3,5]

def numer {R : Type*} [CommRing R] (b : Fin 6 → R) (i : Core.Base) : R :=
  let A := b 0; let T := b 1; let s := b 2; let r := b 3
  let z := b 4; let y := b 5
  let q := (A+T)^2; let k := (A+1)*(A+T^2)
  ![2*s*(A+T^2),2*A,A*(1+r*s),
    -(4*T*k*q*z*y*(z+2)-16*A*T*T*k*y*y*(z+2)),2*s] i

def denom {R : Type*} [CommRing R] (b : Fin 6 → R) (i : Core.Base) : R :=
  let A := b 0; let T := b 1; let s := b 2; let r := b 3
  let z := b 4; let y := b 5
  let q := (A+T)^2; let k := (A+1)*(A+T^2)
  ![(A+1)*(r+s),A+1,A+1,
    q*q*z*((T+1)*z+2*T)*((T+1)*z+2)-4*T*k*q*z*y*(z+2),
    r*(1+r*s)] i

theorem numer_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : Fin 6 → R) (i : Core.Base) :
    f (numer b i)=numer (f ∘ b) i := by
  fin_cases i <;> simp [numer,Function.comp_apply]

theorem denom_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : Fin 6 → R) (i : Core.Base) :
    f (denom b i)=denom (f ∘ b) i := by
  fin_cases i <;> simp [denom,Function.comp_apply]

theorem denom_mark_ne (i : Core.Base) : denom RelativeTarget.baseMark i≠0 := by
  fin_cases i <;> decide

theorem baseSeries_mark : (constantCoeff ∘ RelativeTarget.baseSeries)=RelativeTarget.baseMark := by
  funext i
  simp [RelativeTarget.baseSeries]

theorem denom_series_ne (i : Core.Base) :
    denom RelativeTarget.baseSeries i≠0 := by
  intro h
  apply denom_mark_ne i
  have he := congrArg constantCoeff h
  rwa [denom_map,baseSeries_mark,map_zero] at he

theorem base_equation (i : Core.Base) :
    bases i * denom RelativeTarget.baseSeries i=numer RelativeTarget.baseSeries i := by
  apply RelativeTarget.ctx.inj
  rw [map_mul,bases_emb,denom_map,numer_map]
  have hn : denom (RelativeTarget.ctx.emb ∘ RelativeTarget.baseSeries) i≠0 := by
    rw [← denom_map]
    exact fun h => denom_series_ne i (RelativeTarget.ctx.inj (by simpa using h))
  have he : OriginalFrames.graphSectionBase RelativeTarget.base.A RelativeTarget.base.T
      RelativeTarget.base.s RelativeTarget.base.r RelativeTarget.base.c i =
      numer (RelativeTarget.ctx.emb ∘ RelativeTarget.baseSeries) i /
        denom (RelativeTarget.ctx.emb ∘ RelativeTarget.baseSeries) i := by
    fin_cases i <;> simp [numer,denom,OriginalFrames.graphSectionBase,
      RelativeTarget.base,Receiving.GraphBase.c,ActualGraph.cgraph,
      ActualGraph.g0,ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,
      ActualGraph.pencil,Function.comp_apply] <;> ring
  rw [he,div_mul_cancel₀ _ hn]

def dualBase (j : Fin 5) (i : Fin 6) : DualNumber Rat :=
  ⟨RelativeTarget.baseMark i,if i=retained j then 1 else 0⟩

theorem baseSeries_jet (j : Fin 5) :
    (jetAt (retained j) ∘ RelativeTarget.baseSeries)=dualBase j := by
  funext i
  rw [Function.comp_apply,RelativeTarget.baseSeries,map_add,jetAt_C,jetAt_X]
  by_cases h : i=retained j <;> simp [dualBase,h] <;> rfl

def jac : Matrix (Fin 5) (Fin 5) Rat := fun i j =>
  ((numer (dualBase j) i).snd*denom RelativeTarget.baseMark i -
    numer RelativeTarget.baseMark i*(denom (dualBase j) i).snd) /
    (denom RelativeTarget.baseMark i)^2

theorem base_value (i : Core.Base) :
    constantCoeff (bases i)=numer RelativeTarget.baseMark i/denom RelativeTarget.baseMark i := by
  have h := congrArg constantCoeff (base_equation i)
  rw [map_mul,denom_map,numer_map,baseSeries_mark] at h
  exact (eq_div_iff (denom_mark_ne i)).mpr h

theorem base_first (i j : Fin 5) :
    (jetAt (retained j) (bases i)).snd=jac i j := by
  have h := congrArg (fun x : RelativeTarget.BaseRing => (jetAt (retained j) x).snd)
    (base_equation i)
  change (jetAt (retained j) (bases i*denom RelativeTarget.baseSeries i)).snd=
    (jetAt (retained j) (numer RelativeTarget.baseSeries i)).snd at h
  rw [map_mul,denom_map,numer_map,baseSeries_jet,DualNumber.snd_mul] at h
  have hd : (denom (dualBase j) i).fst=denom RelativeTarget.baseMark i := by
    change (TrivSqZeroExt.fstHom Rat Rat) (denom (dualBase j) i)=_
    rw [denom_map]
    rfl
  rw [hd,jetAt_fst,base_value] at h
  unfold jac
  apply (eq_div_iff (pow_ne_zero _ (denom_mark_ne i))).mpr
  have hn := denom_mark_ne i
  field_simp [hn] at h
  linear_combination h

/-- This certificate is small and exact over Q. -/
theorem jac_entries : jac =
    !![-2,10/3,14/27,-28/27,0;
       1/8,0,0,0,0;
       19/16,0,9/4,9/2,0;
       -41575/18249984,15335/6083328,0,0,123235/760416;
       0,0,2/1083,-148/1083,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem jac_det : jac.det= -616175/28895808 := by
  rw [jac_entries]
  decide

theorem jac_unit : IsUnit jac.det := by
  rw [jac_det]
  norm_num

end Brent.Paper2.Geometry.AbsoluteBaseDifferential
