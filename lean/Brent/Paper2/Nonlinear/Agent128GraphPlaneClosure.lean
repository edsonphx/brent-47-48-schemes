import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateCompatibility
import Brent.Paper2.Nonlinear.ActualCrossReduction

/-! The C161 transport uses a moved donor reference, whereas the
coefficient operators use a receiving pencil.  Change the reference
exactly, retaining its actual affine inverse numerator.  Also transfer
the donor block determinant equality to the physical graph plane.
No commutator or determinant balance of the receiver is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
open PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualNumerators ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- An affine inverse numerator can be used without dividing by its
scalar. The original common donor normalization need not equal H. -/
theorem sandwich_of_common_reference (P H J A B : M8 (K:=K)) (q : K)
    (hP : P.det≠0) (hH : H.det≠0)
    (hHJ : H*J=q • (1 : M8))
    (hHA : Commute (H*inv P) (A*inv P))
    (hHB : Commute (H*inv P) (B*inv P))
    (hAB : Commute (A*inv P) (B*inv P)) :
    A*J*B=B*J*A := by
  let U := inv P
  let W := H*U
  let V := P*inv H
  let C := P*J
  let X := A*U
  let Y := B*U
  have hUP : U*P=1 := inv_left _ hP
  have hVW : V*W=1 := by
    calc
      _ = P*(inv H*H)*U := by dsimp [V,W]; noncomm_ring
      _ = _ := by rw [inv_left _ hH, mul_one]; exact inv_right _ hP
  have hWC : W*C=q • (1 : M8) := by
    calc
      _ = H*(U*P)*J := by dsimp [W,C]; noncomm_ring
      _ = _ := by rw [hUP,mul_one,hHJ]
  have hcentral (T : M8) (hT : Commute W T) : Commute C T := by
    show C*T=T*C
    calc
      _ = V*(W*(C*T)) := by rw [← mul_assoc V W (C*T),hVW,one_mul]
      _ = V*((q • (1 : M8))*T) := by rw [← mul_assoc W C T,hWC]
      _ = V*(T*(q • (1 : M8))) := by
        simp [Matrix.smul_mul,Matrix.mul_smul]
      _ = V*(W*(T*C)) := by rw [← mul_assoc W T C,hT.eq,mul_assoc,hWC]
      _ = _ := by rw [← mul_assoc V W (T*C),hVW,one_mul]
  have hx : Commute C X := hcentral X hHA
  have hy : Commute C Y := hcentral Y hHB
  have hz : X*C*Y=Y*C*X := by
    calc
      _ = C*(X*Y) := by rw [← hx.eq]; noncomm_ring
      _ = C*(Y*X) := by rw [hAB.eq]
      _ = (C*Y)*X := by noncomm_ring
      _ = _ := by rw [hy.eq]
  have hbind (E F : M8) :
      (E*U)*C*(F*U)=(E*J*F)*U := by
    calc
      _ = E*(U*P)*J*F*U := by dsimp [C]; noncomm_ring
      _ = _ := by rw [hUP,mul_one]
  change (A*U)*C*(B*U)=(B*U)*C*(A*U) at hz
  rw [hbind,hbind] at hz
  have hh := congrArg (fun M : M8 => M*P) hz
  simpa only [mul_assoc,hUP,mul_one] using hh

theorem transitionS_pair (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    transitionS b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=transitionS b a t h := by
  fin_cases h <;> fin_cases j <;> rfl

/-- The receiving reference itself is an actual pencil of the two
even moved donor slices, rather than merely a matrix with matching
determinants at a sample. -/
theorem receiving_one_as_moved_pencil (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) :
    let M := inv (fixedFrame b 1)*transitionS b a t 1
    receiving (EtaArchive.actualSource b) (planeInput b a t) 1=
      M 1 0 • D (movedBase b a t).physical 0+
      M 1 1 • D (movedBase b a t).physical 1 := by
  dsimp only
  rw [receiving_as_transport b u a t hQ hu ht hl hp hg]
  unfold transported
  calc
    _ = mix2 (inv (fixedFrame b 1))
      (fun j => mix2 (transitionS b a t 1) (D (movedBase b a t).physical) j) 1 := by
      apply mix2_congr_pair
      intro j
      rw [transitionS_pair]
    _ = mix2 (inv (fixedFrame b 1)*transitionS b a t 1)
      (D (movedBase b a t).physical) 1 :=
      ActualDonorCompatibility.mix2_comp _ _ _ _
    _ = _ := by simp [mix2,Fin.sum_univ_two,Fin.ofNat]

/-- Transfer the exact source determinant balance to the graph
receiver, and then to its original cubic equation. -/
theorem graph_plane_cubic (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0) (hδ : DonorAlgebra.delta b.physical≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) :
    cubic (EtaArchive.actualSource b) (planeInput b a t)=0 := by
  let s := EtaArchive.actualSource b
  let v := planeInput b a t
  have hS : S s v=Q b := by simp [S,s,v,planeInput,cache_eq,EtaArchive.actualSource]
  have hb : CubicBalance.balanced (receiving s v 1) := by
    rw [receiving_one_as_moved_pencil b u a t hQ hu ht hl hp hg]
    exact CubicBalance.balanced_donor_pencil _ hg.physical _ _
  change cubic s v=0
  have hSu : (S s v).det≠0 := by rw [hS]; exact hQ
  rw [ActualCubic.cubic_binding s v u.physical hδ hN hSu,
    ActualCubic.detDiff_zero _ hb,mul_zero]

/-- Actual normalized receiving cross and odd numerator evaluations
on the C161 plane.  No CrossZeros premise is used.  The affine
inverse scalar is only required to certify that the chosen reference
pencil is a unit; the resulting identity is denominator-cleared. -/
theorem graph_plane_numerators (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (hq : AffineReferenceInverse.q (refS b l) (refB b l)
      ((planeInput b a t).a+(planeInput b a t).b*l)≠0) :
    let v := planeInput b a t
    let c := v.a+v.b*l
    let d := v.a+v.b*m
    let J := refJ0 b l+c • refJ1 b l
    (∀ h : Fin 2, CommutatorIdentities.cross (refR b m+d • refU b m) J
      (affine (oddAffine (EtaArchive.actualSource b) v l m h) c d)=0) ∧
    CommutatorIdentities.odd
      (affine (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
      (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d) J=0 := by
  dsimp only
  let v := planeInput b a t
  let s := EtaArchive.actualSource b
  let c := v.a+v.b*l
  let d := v.a+v.b*m
  let V := receiving s v
  let P := D (movedBase b a t).physical 1
  let H := refR b l+c • refU b l
  let J := refJ0 b l+c • refJ1 b l
  let W := refR b m+d • refU b m
  let q := AffineReferenceInverse.q (refS b l) (refB b l) c
  have hD := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hP : P.det≠0 := CubicBalance.donorRefUnit _ hg.physical hd
  obtain ⟨hL,hM⟩ := PhysicalReference.receiving_pencils s v l m
    o.graph.physical o.distinct o.sum o.prod hD o.shiftL o.shiftR o.gramL o.gramR
  change V 0+l • V 1=H at hL
  change V 0+m • V 1=W at hM
  have hHJ : H*J=q • (1 : M8) :=
    (ActualAffineInverse.actual_products_of_reference_unit b o.graph.physical l c hD
      (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL).1
  have hH : H.det≠0 := by
    intro hz
    have e := congrArg Matrix.det hHJ
    rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,hz,zero_mul,mul_one] at e
    exact (pow_ne_zero _ hq) e.symm
  have hc (i j : Fin 4) : Commute (V i*inv P) (V j*inv P) :=
    graph_plane_compatible b o.graph a t o.Qunit hu ht hl hp hg hd i j
  have hpencil (x : K) (j : Fin 4) :
      Commute ((V 0+x • V 1)*inv P) (V j*inv P) := by
    rw [Matrix.add_mul,Matrix.smul_mul]
    exact ((hc j 0).add_right
      (DonorCompatibility.commute_smul _ _ x (hc j 1))).symm
  have hHV (j : Fin 4) : Commute (H*inv P) (V j*inv P) := by
    rw [← hL]
    exact hpencil l j
  have hWV (j : Fin 4) : Commute (W*inv P) (V j*inv P) := by
    rw [← hM]
    exact hpencil m j
  have hHW : Commute (H*inv P) (W*inv P) := by
    rw [← hM,Matrix.add_mul,Matrix.smul_mul]
    exact (hHV 0).add_right (DonorCompatibility.commute_smul _ _ m (hHV 1))
  have hqo : qo s v≠0 := by
    rw [graph_plane_qo b o.graph]
    exact div_ne_zero hl (DonorDivisionBoundary.lv_ne b o.graph)
  have hodd (h : Fin 2) : affine (oddAffine s v l m h) c d=
      qo s v • V (oddIndex h) :=
    (odd_binding s v l m o.distinct o.sum o.prod hqo h).symm
  constructor
  · intro h
    change CommutatorIdentities.cross W J (affine (oddAffine s v l m h) c d)=0
    rw [hodd]
    unfold CommutatorIdentities.cross
    have he := sandwich_of_common_reference P H J W (V (oddIndex h)) q
      hP hH hHJ hHW (hHV _) (hWV _)
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,he,sub_self,smul_zero]
  · change CommutatorIdentities.odd (affine (oddAffine s v l m 0) c d)
      (affine (oddAffine s v l m 1) c d) J=0
    rw [hodd,hodd]
    unfold CommutatorIdentities.odd
    have he := sandwich_of_common_reference P H J (V (oddIndex 0)) (V (oddIndex 1)) q
      hP hH hHJ (hHV _) (hHV _) (hc _ _)
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,← smul_sub,he,sub_self,smul_zero]

/-- Exact vanishing of the original reduced five-term cross
polynomial evaluated at the transported graph-plane point. -/
theorem graph_plane_left_remainder (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (hq : AffineReferenceInverse.q (refS b l) (refB b l)
      ((planeInput b a t).a+(planeInput b a t).b*l)≠0)
    (hccd : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (h : Fin 2) :
    let v := planeInput b a t
    evalFive (leftMatrix b v l m h) (v.a+v.b*l) (v.a+v.b*m)=0 := by
  dsimp only
  let v := planeInput b a t
  let s := EtaArchive.actualSource b
  have hO := SourceAffineBinding.omega_full_unit b.physical o.graph.physical o.r
  have hcu := graph_plane_cubic b o.graph a t o.Qunit o.donor o.intertwiner
    hu ht hl hp hg
  have hz := ActualCubic.actual_on_chart s v l m o.graph.physical o.donor
    o.intertwiner o.distinct o.sum o.prod o.shiftL o.shiftR o.gramL o.gramR hcu
  rw [← left_eval o hccd hR hO h _ _ hz]
  exact (graph_plane_numerators b a t l m o hu ht hl hp hg hd hq).1 h

end
end Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
