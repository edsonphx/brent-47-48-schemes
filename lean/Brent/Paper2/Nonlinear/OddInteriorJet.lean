import Brent.Paper2.Nonlinear.OddInteriorPhysical

/-! development contributor: first-jet differentiation of the actual odd interior
operator. The derivative of the operator is kept until the
constant remainder is proved zero. No generic identity is
inferred from a modular first-jet calculation. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open scoped BigOperators

section Jet
variable {R F : Type*} [CommRing R] [CommRing F]

/-- A first jet at a specialization, with its exact product rule.
For a rational graph chart the input ring is the ring of
coefficients regular at that graph point, not its fraction field. -/
structure JetAt (R F : Type*) [CommRing R] [CommRing F] where
  value : R →+* F
  tangent : R →+ F
  product : ∀ x y : R,
    tangent (x*y)=value x*tangent y+tangent x*value y

variable (a : JetAt R F)

def tangentMatrix {I J : Type*} (M : Matrix I J R) : Matrix I J F :=
  fun i j => a.tangent (M i j)

theorem jet_mulVec {I J : Type*} [Fintype J] (M : Matrix I J R)
    (w : J → R) :
    (fun i => a.tangent (M.mulVec w i))=
      (M.map a.value).mulVec (fun j => a.tangent (w j))+
      (tangentMatrix a M).mulVec (fun j => a.value (w j)) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Matrix.map_apply,tangentMatrix,
    map_sum,a.product,Finset.sum_add_distrib,Pi.add_apply]

/-- The complete differentiated equation, valid even before the
constant remainder is eliminated. -/
theorem jet_kernel_full {I J : Type*} [Fintype J] (M : Matrix I J R)
    (w : J → R) (h : M.mulVec w=0) :
    (M.map a.value).mulVec (fun j => a.tangent (w j))+
      (tangentMatrix a M).mulVec (fun j => a.value (w j))=0 := by
  rw [← jet_mulVec a M w,h]
  simp

theorem jet_kernel_constant_zero {I J : Type*} [Fintype J]
    (M : Matrix I J R) (w : J → R) (h : M.mulVec w=0)
    (h0 : (fun j => a.value (w j))=0) :
    (M.map a.value).mulVec (fun j => a.tangent (w j))=0 := by
  simpa [h0,Matrix.mulVec_zero] using jet_kernel_full a M w h

theorem pointMatrix_map (f : R →+* F) (s : OddJetCoefficient.Sample R) :
    (pointMatrix s).map f=pointMatrix (OddJetCoefficient.mapSample f s) := by
  ext i j
  exact OddJetCoefficient.map_pointRow f s i j

/-- development contributor: first-jet equation for precisely the 104 archived rows,
including the derivative-of-operator contribution. -/
theorem graph_point_jet_full (s : OddJetCoefficient.Sample R)
    (w : Fin 448 → R) (h : (pointMatrix s).mulVec w=0) :
    (pointMatrix (OddJetCoefficient.mapSample a.value s)).mulVec
      (fun j => a.tangent (w j))+
      (tangentMatrix a (pointMatrix s)).mulVec (fun j => a.value (w j))=0 := by
  rw [← pointMatrix_map]
  exact jet_kernel_full a _ w h

theorem graph_point_jet (s : OddJetCoefficient.Sample R)
    (w : Fin 448 → R) (h : (pointMatrix s).mulVec w=0)
    (h0 : (fun j => a.value (w j))=0) :
    (pointMatrix (OddJetCoefficient.mapSample a.value s)).mulVec
      (fun j => a.tangent (w j))=0 := by
  rw [← pointMatrix_map]
  exact jet_kernel_constant_zero a _ w h h0

theorem generic_graph_point_jet (data : CrossPolynomialOperator.Data R)
    (c d : R) (w : Fin 448 → R)
    (h : (pointMatrix (genericSample data c d)).mulVec w=0)
    (h0 : (fun j => a.value (w j))=0) :
    (pointMatrix (genericSample (data.map a.value) (a.value c) (a.value d))).mulVec
      (fun j => a.tangent (w j))=0 := by
  have he := graph_point_jet a (genericSample data c d) w h h0
  rwa [genericSample_map] at he

/-- Polynomial divisibility version. Here R and F may themselves be
polynomial rings in the two receiving chart variables. The last
term is the derivative of the moving cubic times the constant
quotient; it cannot be dropped before the constant term is known. -/
theorem jet_divisibility_full {J : Type*} [Fintype J]
    (C : R) (P w : J → R) (h : C ∣ ∑ j,w j*P j) :
    ∃ Q : R,
      a.value C*a.value Q=∑ j,a.value (w j)*a.value (P j) ∧
      (∑ j,a.tangent (w j)*a.value (P j)+
        a.value (w j)*a.tangent (P j))=
          a.value C*a.tangent Q+a.tangent C*a.value Q := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,?_,?_⟩
  · have e := congrArg a.value hQ
    simpa only [map_sum,map_mul] using e.symm
  · have e := congrArg a.tangent hQ
    simp only [map_sum,a.product] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro j _
    exact add_comm _ _

/-- development contributor/31: if the constant coefficient vector is zero and the
specialized cubic is nonzero in a domain, then the constant
quotient is zero as well. Both derivative terms involving a
constant remainder or quotient disappear for proved reasons. -/
theorem jet_divisibility_constant_zero [IsDomain F] {J : Type*} [Fintype J]
    (C : R) (P w : J → R) (h : C ∣ ∑ j,w j*P j)
    (hC : a.value C≠0) (h0 : ∀ j,a.value (w j)=0) :
    a.value C ∣ ∑ j,a.tangent (w j)*a.value (P j) := by
  obtain ⟨Q,hQ0,hQ1⟩ := jet_divisibility_full a C P w h
  have hprod : a.value C*a.value Q=0 := by
    rw [hQ0]
    simp [h0]
  have hQ : a.value Q=0 := (mul_eq_zero.mp hprod).resolve_left hC
  refine ⟨a.tangent Q,?_⟩
  simpa [h0,hQ] using hQ1

end Jet

section RegularSource
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction ActualCrossQuotient
variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [DecidableEq K]

/-- Descend actual identities to any explicitly supplied regular
coefficient ring. This is the source interface for graph jets;
injectivity of the inclusion, not modular vanishing, is used. -/
theorem regular_source_rows (j : R →+* K) (hj : Function.Injective j)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (PhysicalSource.R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (data : CrossPolynomialOperator.Data R) (c d : R) (w : Fin 448 → R)
    (hd : data.map j=CrossPolynomialOperator.physicalData b l m)
    (hw : ∀ k,j (w k)=actualVector b v l m k)
    (hz : CubicReduction.eval
      (CubicReduction.mapCoeff (RingHom.id K) (chartCoeff b l m)) (j c) (j d)=0)
    (hcL : ∀ h : Fin 2,leftMatrix b v l m h=0)
    (hcM : ∀ h : Fin 2,rightMatrix b v l m h=0) :
    (pointMatrix (genericSample data c d)).mulVec w=0 := by
  have h := actual_point_rows (RingHom.id K) o hp hR hO (j c) (j d) hz
    (fun k => by simp [hcL k,liftFive]) (fun k => by simp [hcM k,liftFive])
  have hs : (CrossPolynomialOperator.physicalData b l m).map (RingHom.id K)=
      CrossPolynomialOperator.physicalData b l m := by
    cases CrossPolynomialOperator.physicalData b l m
    simp [CrossPolynomialOperator.Data.map,CrossPolynomialOperator.Ref.map]
  simp only [physicalSample,hs,RingHom.id_apply] at h
  funext i
  apply hj
  rw [map_zero]
  have he := congrFun h i
  change j (∑ k : Fin 448,OddJetCoefficient.pointRow (genericSample data c d) i k*w k)=0
  simp only [map_sum,map_mul,OddJetCoefficient.map_pointRow,genericSample_map,hd,hw]
  exact he

end RegularSource
end Brent.Paper2.Nonlinear.Receiving.OddInterior
