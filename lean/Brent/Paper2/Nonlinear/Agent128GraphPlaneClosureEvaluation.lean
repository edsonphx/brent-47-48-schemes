import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosureCleared

/-! Apply the pole-safe numerator transport to the actual chart and
its original cubic reduction. In particular, the finite scalar-zero
boundary need not be excluded by a nonzero odd scalar. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
open PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualNumerators ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem scaledS_pair (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    scaledS b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=scaledS b a t h := by
  fin_cases h <;> fin_cases j <;> rfl

theorem receiving_one_as_moved_pencil_cleared (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) :
    let M := inv (fixedFrame b 1)*scaledS b a t 1
    receiving (EtaArchive.actualSource b) (planeInput b a t) 1=
      M 1 0 • D (movedBase b a t).physical 0+
      M 1 1 • D (movedBase b a t).physical 1 := by
  dsimp only
  rw [← cleared_even_binding b u a t hQ 1 (by decide),
    cleared_as_transport b u a t hu ht hp hg]
  unfold clearedTransport
  calc
    _ = mix2 (inv (fixedFrame b 1))
      (fun j => mix2 (scaledS b a t 1) (D (movedBase b a t).physical) j) 1 := by
      apply mix2_congr_pair
      intro j
      rw [scaledS_pair]
    _ = mix2 (inv (fixedFrame b 1)*scaledS b a t 1)
      (D (movedBase b a t).physical) 1 :=
      ActualDonorCompatibility.mix2_comp _ _ _ _
    _ = _ := by simp [mix2,Fin.sum_univ_two,Fin.ofNat]

/-- Transfer the exact source determinant balance to the graph
receiver, and then to its original cubic equation. -/
theorem graph_plane_cubic_cleared (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0) (hδ : DonorAlgebra.delta b.physical≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) :
    cubic (EtaArchive.actualSource b) (planeInput b a t)=0 := by
  let s := EtaArchive.actualSource b
  let v := planeInput b a t
  have hS : S s v=Q b := by simp [S,s,v,planeInput,cache_eq,EtaArchive.actualSource]
  have hb : CubicBalance.balanced (receiving s v 1) := by
    rw [receiving_one_as_moved_pencil_cleared b u a t hQ hu ht hp hg]
    exact CubicBalance.balanced_donor_pencil _ hg.physical _ _
  change cubic s v=0
  have hSu : (S s v).det≠0 := by rw [hS]; exact hQ
  rw [ActualCubic.cubic_binding s v u.physical hδ hN hSu,
    ActualCubic.detDiff_zero _ hb,mul_zero]

theorem graph_plane_numerators_cleared (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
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
  let V := planeNumerator b a t
  let P := D (movedBase b a t).physical 1
  let H := refR b l+c • refU b l
  let J := refJ0 b l+c • refJ1 b l
  let W := refR b m+d • refU b m
  let q := AffineReferenceInverse.q (refS b l) (refB b l) c
  have hD := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hP : P.det≠0 := CubicBalance.donorRefUnit _ hg.physical hd
  obtain ⟨hL,hM⟩ := PhysicalReference.receiving_pencils s v l m
    o.graph.physical o.distinct o.sum o.prod hD o.shiftL o.shiftR o.gramL o.gramR
  rw [← cleared_even_binding b o.graph a t o.Qunit 0 (by decide),
    ← cleared_even_binding b o.graph a t o.Qunit 1 (by decide)] at hL hM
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
    cleared_graph_plane_compatible b o.graph a t hu ht hp hg hd i j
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
  have hodd (h : Fin 2) : affine (oddAffine s v l m h) c d=V (oddIndex h) :=
    cleared_odd_binding b a t l m o h
  constructor
  · intro h
    change CommutatorIdentities.cross W J (affine (oddAffine s v l m h) c d)=0
    rw [hodd]
    exact sub_eq_zero.mpr (sandwich_of_common_reference P H J W (V (oddIndex h)) q
      hP hH hHJ hHW (hHV _) (hWV _))
  · change CommutatorIdentities.odd (affine (oddAffine s v l m 0) c d)
      (affine (oddAffine s v l m 1) c d) J=0
    rw [hodd,hodd]
    exact sub_eq_zero.mpr (sandwich_of_common_reference P H J (V (oddIndex 0)) (V (oddIndex 1)) q
      hP hH hHJ (hHV _) (hHV _) (hc _ _))

theorem graph_plane_left_remainder_cleared (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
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
  have hcu := graph_plane_cubic_cleared b o.graph a t o.Qunit o.donor o.intertwiner
    hu ht hp hg
  have hz := ActualCubic.actual_on_chart s v l m o.graph.physical o.donor
    o.intertwiner o.distinct o.sum o.prod o.shiftL o.shiftR o.gramL o.gramR hcu
  rw [← left_eval o hccd hR hO h _ _ hz]
  exact (graph_plane_numerators_cleared b a t l m o hu ht hp hg hd hq).1 h

end
end Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
