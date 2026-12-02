import Brent.Paper2.Nonlinear.Agent93CubicObstructionEndpointBinding

/-! Cubic graph-root compatibility from the actual moved donor.
The only unresolved conditions in this route are nonvanishing of
explicit endpoint denominators and donor reference determinants,
and their transfer to the independent generic physical source.
No cubic, quadratic, odd or cross compatibility is a hypothesis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualDonorCancellation ActualDonorDivision ActualOddRulingDegree
open SourceAlternating CubicBalance
open PhysicalReference (weightedZ)
open DonorCompatibility (commute_smul commute_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem graph_Q_factor (b : GraphBase K) (x m : K)
    (hs : x+m= -cg b.physical) (hp : x*m= -b.A) :
    (X b+x • (1:M8))*(X b+m • (1:M8))=Q b := by
  calc
    _ = X b*X b+(x+m) • X b+(x*m) • (1:M8) := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_smul,add_smul]
      module
    _ = _ := by rw [hs,hp,Q,cache_eq]; simp [sub_eq_add_neg,neg_smul]

theorem endpoint_reference_factor (b : GraphBase K) (m : K)
    (hd : (D b.physical 1).det≠0) :
    endpointReference b m=(X b+m • (1:M8))*D b.physical 1 := by
  have hx : X b*D b.physical 1=D b.physical 0 := by
    rw [X,cache_eq,mul_assoc,inv_left _ hd,mul_one]
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,hx]
  rfl

theorem endpoint_reference_unit (b : GraphBase K) (x m : K)
    (hs : x+m= -cg b.physical) (hp : x*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) :
    (endpointReference b m).det≠0 := by
  have hh := congrArg Matrix.det (graph_Q_factor b x m hs hp)
  rw [Matrix.det_mul] at hh
  have hm : (X b+m • (1:M8)).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hh
    exact hQ hh.symm
  rw [endpoint_reference_factor b m hd,Matrix.det_mul]
  exact mul_ne_zero hm hd

theorem graph_Z_factor (b : GraphBase K) (u : UnitOpen b.physical)
    (x m : K) (hs : x+m= -cg b.physical) (hp : x*m= -b.A)
    (hd : (D b.physical 1).det≠0) :
    weightedZ b=(Lrow b 0+x • Lrow b 1)*endpointReference b m := by
  have hl : Lrow b 0+x • Lrow b 1=Lrow b 1*(X b+x • (1:M8)) := by
    rw [Lrow_X b u hd,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
  rw [weightedZ,cache_eq,hl,endpoint_reference_factor b m hd,
    ← graph_Q_factor b x m hs hp]
  change Lrow b 1*((X b+x • (1:M8))*(X b+m • (1:M8)))*D b.physical 1=_
  noncomm_ring

/-- Actual scalar adjugate relation at the graph root. No inverse
of the moving receiving reference or even transition is needed. -/
theorem endpoint_padj_reference (b : GraphBase K) (u : UnitOpen b.physical)
    (x m : K) (hs : x+m= -cg b.physical) (hp : x*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) :
    padj (weightedZ b)*(Lrow b 0+x • Lrow b 1)=
      pfZ b • inv (endpointReference b m) := by
  let L := Lrow b 0+x • Lrow b 1
  let U := endpointReference b m
  have hU := endpoint_reference_unit b x m hs hp hd hQ
  have hZ := graph_Z_factor b u x m hs hp hd
  calc
    _ = (padj (weightedZ b)*L)*U*inv U := by
      rw [mul_assoc,inv_right _ hU,mul_one]
    _ = (padj (weightedZ b)*weightedZ b)*inv U := by
      rw [mul_assoc (padj (weightedZ b)) L U,← hZ]
    _ = _ := by rw [padj_weightedZ b u hd hc hr,Matrix.smul_mul,one_mul]

private theorem inverse_det_ne (M : M8 (K:=K)) (hM : M.det≠0) :
    (inv M).det≠0 := by
  have h := congrArg Matrix.det (inv_right M hM)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

/-- Change the genuine physical donor reference inside its
commuting normalized algebra. All denominators are explicit. -/
theorem endpoint_boundary_word (b : GraphBase K) (u : GraphOpen b)
    (x m : K) (hs : x+m= -cg b.physical) (hp : x*m= -b.A)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (hl : endpointLg b m≠0)
    (hg : GraphOpen (endpointBase b m))
    (hδ : DonorAlgebra.delta (endpointBase b m).physical≠0) :
    Agent57GraphAxis.boundaryNumerator b m 0*inv (endpointReference b m)*
        Agent57GraphAxis.boundaryNumerator b m 1=
      Agent57GraphAxis.boundaryNumerator b m 1*inv (endpointReference b m)*
        Agent57GraphAxis.boundaryNumerator b m 0 := by
  have hm : m*m+cg b.physical*m=b.A := by linear_combination m*hs-hp
  let P := (endpointBase b m).physical
  let M := D P 1
  let I := inv M
  let N := fun j : Fin 4 => D P j*I
  let U := endpointReference b m
  let B := Agent57GraphAxis.boundaryNumerator b m
  let H := inv ((gauge b).Vo*(gauge b).J)*endpointOddS b m
  have hM : M.det≠0 := by
    have h := congrArg Matrix.det (DonorAlgebra.reference_right P hg.physical hδ)
    rw [Matrix.det_mul,Matrix.det_one] at h
    intro hz
    change (D P 1).det=0 at hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  have hU : U.det≠0 := endpoint_reference_unit b x m hs hp hd hQ
  have hc (i j : Fin 4) : Commute (N i) (N j) :=
    DonorAlgebra.physical_commutes P hg.physical hδ i j
  have hBn (i : Fin 2) :
      B i*I=endpointEll b m • mix2 H N (ActualNumerators.oddIndex i) := by
    change Agent57GraphAxis.boundaryNumerator b m i*I=_
    rw [endpoint_boundary_as_donor b u m hm hL hu ht hl hg i,
      Matrix.smul_mul,mix2_right_mul]
  have hUn :
      U*I=(endpointScale b m*m)⁻¹ • mix2 (endpointY b m) N 1 := by
    change endpointReference b m*I=_
    rw [endpoint_reference_as_donor b u m hm hL hu ht hg,
      Matrix.smul_mul,mix2_right_mul]
  have hB (i : Fin 2) (j : Fin 4) : Commute (B i*I) (N j) := by
    rw [hBn]
    apply Commute.symm
    exact commute_smul _ _ _ (commute_mix2 H N (N j) (hc j) _)
  have hBB : Commute (B 0*I) (B 1*I) := by
    rw [hBn 1]
    exact commute_smul _ _ _ (commute_mix2 H N (B 0*I) (hB 0) _)
  have hBU (i : Fin 2) : Commute (B i*I) (U*I) := by
    rw [hUn]
    exact commute_smul _ _ _ (commute_mix2 (endpointY b m) N (B i*I) (hB i) 1)
  have hUI : (U*I).det≠0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hU (inverse_det_ne M hM)
  have hI (i : Fin 2) : Commute (B i*I) (inv (U*I)) :=
    commute_inverse _ _ hUI (hBU i)
  have hMi : M*inv U=inv (U*I) := by
    have hh : (M*inv U)*(U*I)=1 := by
      calc
        _ = M*(inv U*U)*I := by noncomm_ring
        _ = _ := by rw [inv_left _ hU,mul_one,inv_right _ hM]
    exact (inv_of_left _ _ hh).symm
  have hBi (i : Fin 2) : B i=(B i*I)*M := by
    rw [mul_assoc,inv_left _ hM,mul_one]
  have hprod (i j : Fin 2) :
      B i*inv U*B j=(B i*I)*inv (U*I)*(B j*I)*M := by
    calc
      _ = ((B i*I)*M)*inv U*((B j*I)*M) := by
        rw [← hBi i,← hBi j]
      _ = (B i*I)*(M*inv U)*(B j*I)*M := by noncomm_ring
      _ = _ := by rw [hMi]
  change B 0*inv U*B 1=B 1*inv U*B 0
  rw [hprod 0 1,hprod 1 0]
  exact CommutatorIdentities.donor_infinity _ _ _ _ hBB (hI 0) (hI 1)

/-- The actual cubic vanishes at a graph root, under explicitly
listed endpoint unit conditions. The physical compatibility
has been replaced entirely by scalar nonvanishing. -/
theorem K3_at_graph_endpoint (b : GraphBase K) (u : GraphOpen b)
    (p x m : K) (hs : x+m= -cg b.physical) (hp : x*m= -b.A)
    (hRatio : Ea b+p*Ec b=0)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (hr : b.r≠0)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (hl : endpointLg b m≠0)
    (hg : GraphOpen (endpointBase b m))
    (hδ : DonorAlgebra.delta (endpointBase b m).physical≠0) :
    K3 b p x=0 := by
  let L := Lrow b 0+x • Lrow b 1
  let B := Agent57GraphAxis.boundaryNumerator b m
  let U := endpointReference b m
  have hJ : padj (weightedZ b)*L=pfZ b • inv U :=
    endpoint_padj_reference b u.physical x m hs hp hd hQ
      (ActualRulingRatio.cgDen_ne b u) hr
  have hw := endpoint_boundary_word b u x m hs hp hd hQ hL hu ht hl hg hδ
  have hprod (i j : Fin 2) :
      rulingF b p x i*padj (weightedZ b)*rulingF b p x j=
        ((rulingD p x)^2*pfZ b) • (L*(B i*inv U*B j)) := by
    rw [Agent82OddCubicGraph.rulingF_at_graph b p x m hs hp hRatio i,
      Agent82OddCubicGraph.rulingF_at_graph b p x m hs hp hRatio j]
    change (rulingD p x • (L*B i))*padj (weightedZ b)*
      (rulingD p x • (L*B j))=_
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_assoc (L*B i) (padj (weightedZ b)),
      ← mul_assoc (padj (weightedZ b)) L,hJ,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul]
    simp only [pow_two,mul_assoc]
  rw [K3,hprod 0 1,hprod 1 0,hw,sub_self]

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
