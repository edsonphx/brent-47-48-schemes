import Brent.Paper2.RestrictedDimensions.Family25
import Brent.Paper2.RestrictedDimensions.RankInput

/-! A small concrete independence certificate for the exact 25-parameter
family. All four original charts have a u-coordinate with zero constant
coefficient and a nonzero linear coefficient. The u-transport is the
identity in all four charts. This kills the curve coefficient in any
linear relation; the 24 separate nonzero u/v factors kill all remaining
coefficients. No large rational determinant is evaluated. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

def transverseTerm (c : Fin 4) : Fin 12 := ![8,8,0,0] c
def transverseEntry (c : Fin 4) : Entry := ![(0,0),(0,1),(0,0),(0,0)] c

def transverseCoeffs (c : Fin 4) : Coeffs :=
  (chartData c).u (transverseEntry c) (active c (transverseTerm c))

theorem transverse_constant_zero (c : Fin 4) :
    (transverseCoeffs c).getD 0 0 = 0 := by
  fin_cases c <;> decide +kernel

theorem transverse_linear_ne (c : Fin 4) :
    (transverseCoeffs c).getD 1 0 ≠ 0 := by
  fin_cases c <;> decide +kernel

theorem transverse_mark_zero {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    (restrictedPoint (K:=K) i c).u (transverseTerm c) (transverseEntry c) = 0 := by
  have hz : (integralPoint i c).u (transverseTerm c) (transverseEntry c) = 0 := by
    fin_cases i <;> fin_cases c <;> decide +kernel
  have h := integralPoint_u (K:=K) i c (transverseTerm c) (transverseEntry c)
  rw [hz,Int.cast_zero] at h
  have hs : (markScale i : K) ≠ 0 := by fin_cases i <;> norm_num [markScale]
  exact (mul_eq_zero.mp h.symm).resolve_left hs

theorem marked_u_nonzero {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (s : Fin 12) :
    ∃ a : Entry, (restrictedPoint (K:=K) i c).u s a ≠ 0 := by
  have h : ∀ s : Fin 12, ∃ a : Entry, (integralPoint i c).u s a ≠ 0 := by
    fin_cases i <;> fin_cases c <;> decide +kernel
  obtain ⟨a,ha⟩ := h s
  have hz : ((integralPoint i c).u s a : K) ≠ 0 := by exact_mod_cast ha
  rw [integralPoint_u] at hz
  exact ⟨a,fun e => hz (by rw [e,mul_zero])⟩

theorem marked_v_nonzero {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (s : Fin 12) :
    ∃ a : Entry, (restrictedPoint (K:=K) i c).v s a ≠ 0 := by
  have h : ∀ s : Fin 12, ∃ a : Entry, (integralPoint i c).v s a ≠ 0 := by
    fin_cases i <;> fin_cases c <;> decide +kernel
  obtain ⟨a,ha⟩ := h s
  have hz : ((integralPoint i c).v s a : K) ≠ 0 := by exact_mod_cast ha
  rw [integralPoint_v] at hz
  exact ⟨a,fun e => hz (by rw [e,mul_zero])⟩

theorem transport_u_identity {K : Type*} [Field K] (c : Fin 4) (t : K)
    (a b : Entry) : (transportAt c t).u a b = if a=b then 1 else 0 := by
  fin_cases c
  · change (Surface1.uMap.at t a b) = _
    by_cases h : a=b <;> simp [Surface1.uMap,PolyMap.at,eval,h]
  · change (Surface2.uMap.at t a b) = _
    by_cases h : a=b <;> simp [Surface2.uMap,PolyMap.at,eval,h]
  · change (Surface3.uMap.at t a b) = _
    by_cases h : a=b <;> simp [Surface3.uMap,PolyMap.at,eval,h]
  · change (Surface4.uMap.at t a b) = _
    by_cases h : a=b <;> simp [Surface4.uMap,PolyMap.at,eval,h]

section Jets
variable (K : Type) [Field K] [CharZero K]

theorem germJet_fst_residue (j : Fin 25) (x : Germ K 25) :
    (germJet K 25 j x).fst = residue K 25 x := by
  have h : (Jets.forget K).comp (germJet K 25 j) = residue K 25 := by
    apply IsLocalization.ringHom_ext (MvPolynomial.idealOfVars (Fin 25) K).primeCompl
    apply RingHom.ext
    intro q
    simp only [RingHom.comp_apply,germJet_algebraMap,residue_algebraMap]
    exact fst_axisJet K 25 j q
  exact RingHom.congr_fun h x

private theorem eval_zero_coeff (q : Coeffs) :
    eval (0 : K) q = (q.getD 0 0 : K) := by
  cases q <;> simp [eval]

private theorem eval_eps_fst (q : Coeffs) :
    (eval (DualNumber.eps : DualNumber K) q).fst = (q.getD 0 0 : K) := by
  have h := eval_hom (Jets.forget K) (DualNumber.eps : DualNumber K) q
  change (eval (DualNumber.eps : DualNumber K) q).fst = eval (0 : K) q at h
  rw [h,eval_zero_coeff]

private theorem eval_eps_snd (q : Coeffs) :
    (eval (DualNumber.eps : DualNumber K) q).snd = (q.getD 1 0 : K) := by
  cases q with
  | nil => simp [eval]
  | cons z q =>
    rw [eval,TrivSqZeroExt.snd_add,DualNumber.snd_mul,eval_eps_fst]
    have hc : (z : DualNumber K) = Jets.constant K (z : K) := by
      rw [map_intCast]
    rw [hc]
    change 0 + (0 * _ + 1 * (q.getD 0 0 : K)) = _
    simp

private theorem jet_eval_other (j : Fin 25) (hj : j ≠ 0) (q : Coeffs) :
    (germJet K 25 j (eval (param K 25 0) q)).snd = 0 := by
  rw [eval_hom,germJet_param,if_neg (Ne.symm hj)]
  have h := eval_hom (Jets.constant K) (0 : K) q
  rw [map_zero] at h
  rw [← h]
  rfl

private theorem jet_eval_first_fst (q : Coeffs) :
    (germJet K 25 0 (eval (param K 25 0) q)).fst = (q.getD 0 0 : K) := by
  rw [eval_hom,germJet_param,if_pos rfl]
  exact eval_eps_fst K q

private theorem jet_eval_first_snd (q : Coeffs) :
    (germJet K 25 0 (eval (param K 25 0) q)).snd = (q.getD 1 0 : K) := by
  rw [eval_hom,germJet_param,if_pos rfl]
  exact eval_eps_snd K q

private theorem jet_inverse_other (c : Fin 4) (j : Fin 25) (hj : j ≠ 0) :
    (germJet K 25 j (↑(germDen_unit K c).unit⁻¹ : Germ K 25)).snd = 0 := by
  let r := germJet K 25 j
  let hd := germDen_unit K c
  have h : r (↑hd.unit⁻¹ : Germ K 25) * r (eval (param K 25 0) (chartData c).den) = 1 := by
    rw [← hd.unit_spec,← map_mul,Units.inv_mul,map_one]
  have hfst : (r (eval (param K 25 0) (chartData c).den)).fst ≠ 0 :=
    (hd.map ((Jets.forget K).comp r)).ne_zero
  have hs := congrArg TrivSqZeroExt.snd h
  have hs' : (r (↑hd.unit⁻¹ : Germ K 25)).snd *
      (r (eval (param K 25 0) (chartData c).den)).fst = 0 := by
    simpa [DualNumber.snd_mul,r,jet_eval_other K j hj] using hs
  exact (mul_eq_zero.mp hs').resolve_right hfst

theorem curveGerm_u (i : Fin 2) (c : Fin 4) (s : Fin 12) (a : Entry) :
    (curveGerm K i c).u s a =
      (unitPoint (chartData c) (param K 25 0) (germDen_unit K c)).u (active c s) a := by
  change (∑ b : Entry, algebraMap K (Germ K 25)
    ((transportAt c (specialParameter (K:=K) i)).u a b) *
    (unitPoint (chartData c) (param K 25 0) (germDen_unit K c)).u (active c s) b) = _
  rw [Finset.sum_eq_single a]
  · simp [transport_u_identity]
  · intro b _ h
    simp [transport_u_identity,Ne.symm h]
  · simp

theorem curveGerm_fst (i : Fin 2) (c : Fin 4) (j : Fin 25)
    (x : RestrictedVariable) :
    (germJet K 25 j ((curveGerm K i c).coordinates x)).fst =
      (restrictedPoint (K:=K) i c).coordinates x := by
  rw [germJet_fst_residue]
  have h := congrArg (fun q : Decomposition K (Fin 4) (Fin 12) => q.coordinates x)
    (curveGerm_residue K i c)
  rcases x with ⟨s,m,a⟩
  cases m <;> exact h

theorem curveGerm_snd_other (i : Fin 2) (c : Fin 4) (j : Fin 25) (hj : j ≠ 0)
    (x : RestrictedVariable) :
    (germJet K 25 j ((curveGerm K i c).coordinates x)).snd = 0 := by
  rcases x with ⟨s,m,a⟩
  cases m <;>
    simp [curveGerm,liftedCurve,restrict,scalePair,applyMaps,mapLinear,
      Decomposition.coordinates,unitPoint,map_mul,map_sum,TrivSqZeroExt.snd_sum,
      DualNumber.snd_mul,germJet_algebraMap_k,TrivSqZeroExt.algebraMap_eq_inl,
      jet_eval_other K j hj,jet_inverse_other K c j hj]

theorem curveGerm_transverse (i : Fin 2) (c : Fin 4) :
    (germJet K 25 0 ((curveGerm K i c).u (transverseTerm c) (transverseEntry c))).snd ≠ 0 := by
  rw [curveGerm_u]
  change (germJet K 25 0 (eval (param K 25 0) (transverseCoeffs c) *
    (↑(germDen_unit K c).unit⁻¹ : Germ K 25))).snd ≠ 0
  rw [map_mul,DualNumber.snd_mul,jet_eval_first_fst,jet_eval_first_snd,transverse_constant_zero]
  have hn : ((transverseCoeffs c).getD 1 0 : K) ≠ 0 := by
    exact_mod_cast transverse_linear_ne c
  have hd : (germJet K 25 0 (↑(germDen_unit K c).unit⁻¹ : Germ K 25)).fst ≠ 0 :=
    (((germDen_unit K c).unit⁻¹).isUnit.map
      ((Jets.forget K).comp (germJet K 25 0))).ne_zero
  simpa using mul_ne_zero hn hd

theorem scaleIndex_ne_zero (s : Fin 12) (m : Fin 2) : scaleIndex s m ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change 1+2*s.val+m.val = 0 at he
  omega

theorem scaleIndex_cases : ∀ j : Fin 25, j=0 ∨ ∃ s : Fin 12, ∃ m : Fin 2, scaleIndex s m=j := by
  decide +kernel

theorem scaleGerm_fst (s : Fin 12) (m : Fin 2) (j : Fin 25) :
    (germJet K 25 j (↑(scaleGerm K s m) : Germ K 25)).fst = 1 := by
  rw [scaleGerm_val,map_add,map_one,germJet_param]
  split_ifs <;> rfl

theorem scaleGerm_snd (s : Fin 12) (m : Fin 2) (j : Fin 25) :
    (germJet K 25 j (↑(scaleGerm K s m) : Germ K 25)).snd =
      if scaleIndex s m=j then 1 else 0 := by
  rw [scaleGerm_val,map_add,map_one,germJet_param]
  split_ifs <;> rfl

def scaleMode (m : Fin 2) : Mode := ![Mode.u,Mode.v] m

theorem family25_scale_jet (i : Fin 2) (c : Fin 4) (j : Fin 25) (hj : j ≠ 0)
    (s : Fin 12) (m : Fin 2) (a : Entry) :
    restrictedDerivative (family25 K i c) j (s,scaleMode m,a) =
      if scaleIndex s m=j then (restrictedPoint (K:=K) i c).coordinates (s,scaleMode m,a)
      else 0 := by
  fin_cases m
  · change (germJet K 25 j (↑(scaleGerm K s 0) * (curveGerm K i c).u s a)).snd = _
    rw [map_mul,DualNumber.snd_mul,scaleGerm_fst,scaleGerm_snd]
    have hz := curveGerm_snd_other K i c j hj (s,.u,a)
    have hf := curveGerm_fst K i c j (s,.u,a)
    change (germJet K 25 j ((curveGerm K i c).u s a)).snd = 0 at hz
    change (germJet K 25 j ((curveGerm K i c).u s a)).fst =
      (restrictedPoint (K:=K) i c).u s a at hf
    rw [hz,hf]
    by_cases h : scaleIndex s 0=j <;> simp [scaleMode,h,Decomposition.coordinates]
  · change (germJet K 25 j (↑(scaleGerm K s 1) * (curveGerm K i c).v s a)).snd = _
    rw [map_mul,DualNumber.snd_mul,scaleGerm_fst,scaleGerm_snd]
    have hz := curveGerm_snd_other K i c j hj (s,.v,a)
    have hf := curveGerm_fst K i c j (s,.v,a)
    change (germJet K 25 j ((curveGerm K i c).v s a)).snd = 0 at hz
    change (germJet K 25 j ((curveGerm K i c).v s a)).fst =
      (restrictedPoint (K:=K) i c).v s a at hf
    rw [hz,hf]
    by_cases h : scaleIndex s 1=j <;> simp [scaleMode,h,Decomposition.coordinates]

def transverseCoord (c : Fin 4) : RestrictedVariable :=
  (transverseTerm c,.u,transverseEntry c)

theorem family25_first_transverse (i : Fin 2) (c : Fin 4) :
    restrictedDerivative (family25 K i c) 0 (transverseCoord c) ≠ 0 := by
  change (germJet K 25 0 (↑(scaleGerm K (transverseTerm c) 0) *
    (curveGerm K i c).u (transverseTerm c) (transverseEntry c))).snd ≠ 0
  rw [map_mul,DualNumber.snd_mul,scaleGerm_fst,scaleGerm_snd,
    if_neg (scaleIndex_ne_zero _ _),one_mul,zero_mul,add_zero]
  exact curveGerm_transverse K i c

theorem family25_other_transverse (i : Fin 2) (c : Fin 4) (j : Fin 25) (hj : j ≠ 0) :
    restrictedDerivative (family25 K i c) j (transverseCoord c) = 0 := by
  have h := family25_scale_jet K i c j hj (transverseTerm c) 0 (transverseEntry c)
  change restrictedDerivative (family25 K i c) j (transverseCoord c) =
    (if scaleIndex (transverseTerm c) 0=j then
      (restrictedPoint (K:=K) i c).u (transverseTerm c) (transverseEntry c) else 0) at h
  rw [h,transverse_mark_zero]
  split_ifs <;> rfl

theorem scaleCoord_nonzero (i : Fin 2) (c : Fin 4) (s : Fin 12) (m : Fin 2) :
    ∃ a : Entry, (restrictedPoint (K:=K) i c).coordinates (s,scaleMode m,a) ≠ 0 := by
  fin_cases m
  · exact marked_u_nonzero i c s
  · exact marked_v_nonzero i c s

/-- Independence of the actual differential, with a single transverse
coordinate and 24 summand-local coordinate tests. -/
theorem family25_independent (i : Fin 2) (c : Fin 4) :
    LinearIndependent K (restrictedDerivative (family25 K i c)).row := by
  classical
  let D := restrictedDerivative (family25 K i c)
  apply Fintype.linearIndependent_iff.mpr
  intro z hz j
  have h := congrArg (fun v : RestrictedVariable → K => v (transverseCoord c)) hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row] at h
  have h0 : z 0 = 0 := by
    have he : (∑ k : Fin 25, z k * D k (transverseCoord c)) =
        z 0 * D 0 (transverseCoord c) := by
      apply Finset.sum_eq_single 0
      · intro k _ hk
        change z k * restrictedDerivative (family25 K i c) k (transverseCoord c) = 0
        rw [family25_other_transverse K i c k hk,mul_zero]
      · simp
    change (∑ k : Fin 25, z k * D k (transverseCoord c)) = 0 at h
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_right (family25_first_transverse K i c)
  obtain h | ⟨s,m,rfl⟩ := scaleIndex_cases j
  · simpa [h] using h0
  obtain ⟨a,ha⟩ := scaleCoord_nonzero K i c s m
  let x : RestrictedVariable := (s,scaleMode m,a)
  let k0 := scaleIndex s m
  have hh := congrArg (fun v : RestrictedVariable → K => v x) hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row] at hh
  have he : (∑ k : Fin 25, z k * D k x) = z k0 * D k0 x := by
    apply Finset.sum_eq_single k0
    · intro k _ hk
      by_cases hzero : k=0
      · rw [hzero,h0,zero_mul]
      · change z k * restrictedDerivative (family25 K i c) k (s,scaleMode m,a) = 0
        rw [family25_scale_jet K i c k hzero,if_neg (Ne.symm hk),mul_zero]
    · simp
  change (∑ k : Fin 25, z k * D k x) = 0 at hh
  rw [he] at hh
  have hdiag : D k0 x ≠ 0 := by
    change restrictedDerivative (family25 K i c) (scaleIndex s m) (s,scaleMode m,a) ≠ 0
    rw [family25_scale_jet K i c _ (scaleIndex_ne_zero s m),if_pos rfl]
    exact ha
  exact (mul_eq_zero.mp hh).resolve_right hdiag

theorem special_restricted_dimension_lower (i : Fin 2) (c : Fin 4) :
    (25 : WithBot ℕ∞) ≤ ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c)) :=
  special_restricted_dimension_lower_of_independence K i c (family25_independent K i c)

end Jets
end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.transverse_linear_ne
#print axioms Brent.Paper2.RestrictedDimensions.marked_u_nonzero
#print axioms Brent.Paper2.RestrictedDimensions.marked_v_nonzero
#print axioms Brent.Paper2.RestrictedDimensions.family25_independent
#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_dimension_lower
