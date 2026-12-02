import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateCompatibility
import Brent.Paper2.Nonlinear.Agent39GraphZerosChart
import Brent.Paper2.Nonlinear.Agent103TwoCrossGraphSymmetry

/-! Agent 101 / prefix 137: transport original C161/C192
graph-plane compatibility to the exact physical cross numerator.
The donor reference at the moved point and the receiver reference
at the original point must not be identified. No modular zero test
is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
open PhysicalSource GraphReflection CubicBalance
open DonorDivisionBoundary (B01_ne lv_ne)
open Agent70GraphAxisCertificate ActualCrossReduction ActualNumerators
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open DonorCompatibility (commute_smul commute_inverse)
open FirstJetPath (diagonalInput)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Rebase a commuting triple from an arbitrary common right
reference D to the physical affine receiver H. The scalar q need
not be nonzero. -/
theorem cross_of_common_reference (D H G N J : M8 (K:=K)) (q : K)
    (hD : D.det ≠ 0) (hH : H.det ≠ 0)
    (hJ : H*J=q • (1 : M8))
    (hHG : Commute (H*inv D) (G*inv D))
    (hHN : Commute (H*inv D) (N*inv D))
    (hGN : Commute (G*inv D) (N*inv D)) :
    CommutatorIdentities.cross G J N=0 := by
  let A := H*inv D
  let B := G*inv D
  let C := N*inv D
  let W := D*J
  have ha : A*D=H := by
    dsimp [A]
    rw [mul_assoc,inv_left _ hD,mul_one]
  have hb : B*D=G := by
    dsimp [B]
    rw [mul_assoc,inv_left _ hD,mul_one]
  have hc : C*D=N := by
    dsimp [C]
    rw [mul_assoc,inv_left _ hD,mul_one]
  have haUnit : A.det≠0 := by
    intro hz
    apply hH
    rw [← ha,Matrix.det_mul,hz,zero_mul]
  have hw : A*W=q • (1 : M8) := by
    dsimp [W]
    rw [← mul_assoc,ha,hJ]
  have hW : W=q • inv A := by
    calc
      W = inv A*(A*W) := by rw [← mul_assoc,inv_left _ haUnit,one_mul]
      _ = q • inv A := by rw [hw,Matrix.mul_smul,mul_one]
  have hBW : Commute B W := by
    rw [hW]
    exact commute_smul B _ q (commute_inverse B A haUnit hHG.symm)
  have hCW : Commute C W := by
    rw [hW]
    exact commute_smul C _ q (commute_inverse C A haUnit hHN.symm)
  have hBC : Commute B C := hGN
  unfold CommutatorIdentities.cross
  rw [← hb,← hc,sub_eq_zero]
  calc
    B*D*J*(C*D) = B*W*C*D := by dsimp [W]; noncomm_ring
    _ = W*(B*C)*D := by
      rw [hBW.eq] <;> noncomm_ring
    _ = W*(C*B)*D := by rw [hBC.eq]
    _ = C*W*B*D := by
      rw [← mul_assoc W C B,← hCW.eq] <;> noncomm_ring
    _ = C*D*J*(B*D) := by dsimp [W]; noncomm_ring

/-- The graph coordinates are uniquely recoverable from the actual
boundary input coordinates. -/
theorem planeInput_injective (b : GraphBase K) (u : GraphOpen b)
    {a t a' t' : K}
    (h : planeInput b a t=planeInput b a' t') : a=a' ∧ t=t' := by
  have hAe : planeAe b a t=planeAe b a' t' := by
    rw [planeAe_basis b u a t,planeAe_basis b u a' t',h]
  have hDelta : planeDelta b a t=planeDelta b a' t' := by
    rw [← planeAe_frame b u a t,← planeAe_frame b u a' t',hAe]
  have ht := congrArg (fun M : M2 (K:=K) => M 0 1) hDelta
  simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul] at ht
  have ht' : t=t' := by
    have hz : (t-t')*(gauge b).B 0 1=0 := by linear_combination ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (B01_ne b u))
  have ha := congrArg (fun M : M2 (K:=K) => M 0 0) hDelta
  simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,ht'] at ha
  exact ⟨by linear_combination ha,ht'⟩

/-- The odd affine coefficients are constant along the graph plane
(u=0), although the odd denominator and receiving slices move. -/
theorem graph_oddAffine_independent (b : GraphBase K) (x y x' y' l m : K)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    oddAffine (EtaArchive.actualSource b) ⟨0,x,y⟩ l m h =
      oddAffine (EtaArchive.actualSource b) ⟨0,x',y'⟩ l m h := by
  have hL := boundary_L (EtaArchive.actualSource b) x y hQ
  have hL' := boundary_L (EtaArchive.actualSource b) x' y' hQ
  simp only [oddAffine,oddCoefficient,hL,hL']

/-- Actual raw cross vanishes at every regular point of the original
graph cubic, not merely at the diagonal point. The two root chart
coordinates are the true affine coordinates of planeInput. -/
theorem graph_plane_raw_cross {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hl : planeLg b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (hH : (refR b l+((planeInput b a t).a+(planeInput b a t).b*l) • refU b l).det≠0)
    (h : Fin 2) :
    let v := planeInput b a t
    let c := v.a+v.b*l
    let d := v.a+v.b*m
    CommutatorIdentities.cross (refR b m+d • refU b m)
      (refJ0 b l+c • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m h) c d)=0 := by
  dsimp only
  let v := planeInput b a t
  let s := EtaArchive.actualSource b
  let c := v.a+v.b*l
  let d := v.a+v.b*m
  let Dm := D (movedBase b a t).physical 1
  let f := fun k : Fin 4 => receiving s v k
  have hs : l+m= -cg b.physical := by simpa [diagonalInput] using o.sum
  have hp' : l*m= -b.A := by simpa [diagonalInput] using o.prod
  have hd0 := donorRefUnit b o.graph.physical o.donor
  have hDm : Dm.det≠0 := donorRefUnit (movedBase b a t) hg.physical hd
  have hv : v = ⟨0,v.a,v.b⟩ := rfl
  have hq : qo s v≠0 := by
    change qo (EtaArchive.actualSource b) (planeInput b a t)≠0
    rw [graph_plane_qo b o.graph a t]
    exact div_ne_zero hl (lv_ne b o.graph)
  have hEl : f 0+l • f 1=refR b l+c • refU b l := by
    rw [Agent36GraphClosure.graph_U b o.graph.physical hd0 l m hs hp' o.gramL]
    simpa only [f,c,← hv] using
      Agent36GraphClosure.graph_even_pencil s v.a v.b l m o.Qunit hs hp'
  have hEm : f 0+m • f 1=refR b m+d • refU b m := by
    rw [Agent36GraphClosure.graph_U b o.graph.physical hd0 m l
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp') o.gramR]
    simpa only [f,d,← hv] using
      Agent36GraphClosure.graph_even_pencil s v.a v.b m l o.Qunit
        (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp')
  have hN : affine (oddAffine s (diagonalInput b) l m h) c d =
      qo s v • f (oddIndex h) := by
    have hA : oddAffine s (diagonalInput b) l m h=oddAffine s v l m h := by
      rw [hv]
      exact graph_oddAffine_independent b 0 b.A⁻¹ v.a v.b l m o.Qunit h
    rw [hA]
    symm
    apply odd_binding s v l m o.distinct _ _ hq h
    · simpa [v,planeInput] using hs
    · simpa [v,planeInput] using hp'
  have hF (i j : Fin 4) : Commute (f i*inv Dm) (f j*inv Dm) :=
    graph_plane_compatible b o.graph a t o.Qunit hu ht hl hp hg hd i j
  have hP (i : Fin 4) (x : K) :
      Commute (f i*inv Dm) ((f 0+x • f 1)*inv Dm) := by
    rw [Matrix.add_mul,Matrix.smul_mul]
    exact (hF i 0).add_right (commute_smul _ _ x (hF i 1))
  have hPP : Commute ((f 0+l • f 1)*inv Dm) ((f 0+m • f 1)*inv Dm) := by
    apply Commute.symm
    simpa only [Matrix.add_mul,Matrix.smul_mul] using
      (hP 0 m).symm.add_right (commute_smul _ _ l (hP 1 m).symm)
  have hPN (x : K) : Commute ((f 0+x • f 1)*inv Dm)
      ((qo s v • f (oddIndex h))*inv Dm) := by
    rw [Matrix.smul_mul]
    exact commute_smul _ _ _ (hP (oddIndex h) x).symm
  change CommutatorIdentities.cross (refR b m+d • refU b m)
    (refJ0 b l+c • refJ1 b l) (affine (oddAffine s (diagonalInput b) l m h) c d)=0
  rw [← hEm,hN]
  apply cross_of_common_reference Dm (f 0+l • f 1) _ _ _
    (AffineReferenceInverse.q (refS b l) (refB b l) c) hDm
  · rw [hEl]
    exact hH
  · rw [hEl]
    exact ActualAffineInverse.actual_left b o.graph.physical l c hd0
      (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL
  · exact hPP
  · exact hPN l
  · exact hPN m

/-- The exact graph-plane transport also identifies the even receiver
slice with a homogeneous pencil of the moved physical donor.
This gives the receiving cubic equation independently of cross
compatibility, so it is not an extra hypothesis in the next theorem. -/
theorem graph_plane_receiver1 {b : GraphBase K} (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hl : planeLg b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t)) :
    let P := inv (fixedFrame b 1)*transitionS b a t 1
    receiving (EtaArchive.actualSource b) (planeInput b a t) 1 =
      P 1 0 • D (movedBase b a t).physical 0+
      P 1 1 • D (movedBase b a t).physical 1 := by
  dsimp only
  rw [receiving_as_transport b u a t hQ hu ht hl hp hg 1]
  let F := inv (fixedFrame b 1)
  let S := transitionS b a t 1
  let f := D (movedBase b a t).physical
  change mix2 F (transported b a t) 1 =
    (F*S) 1 0 • f 0+(F*S) 1 1 • f 1
  have hm : mix2 F (transported b a t) 1 =
      mix2 F (fun j => mix2 S f j) 1 := by
    apply mix2_congr_pair
    intro j
    fin_cases j <;> rfl
  rw [hm,ActualDonorCompatibility.mix2_comp]
  simp [mix2,Fin.sum_univ_two,Fin.ofNat]

/-- Exact implication from the original graph cubic to the physical
two-root receiving cubic, with the same moving coordinates used
in graph_plane_raw_cross. No receiving-cubic equation is assumed. -/
theorem graph_plane_chart_cubic {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hl : planeLg b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t)) :
    let v := planeInput b a t
    CubicReduction.eval (ActualCubic.chartCoeff b l m)
      (v.a+v.b*l) (v.a+v.b*m)=0 := by
  dsimp only
  let v := planeInput b a t
  let s := EtaArchive.actualSource b
  let c := v.a+v.b*l
  let d := v.a+v.b*m
  let f := receiving s v
  have hs : l+m= -cg b.physical := by simpa [diagonalInput] using o.sum
  have hp' : l*m= -b.A := by simpa [diagonalInput] using o.prod
  have hd0 := donorRefUnit b o.graph.physical o.donor
  have hv : v = ⟨0,v.a,v.b⟩ := rfl
  have hEl : f 0+l • f 1=refR b l+c • refU b l := by
    rw [Agent36GraphClosure.graph_U b o.graph.physical hd0 l m hs hp' o.gramL]
    simpa only [f,c,← hv] using
      Agent36GraphClosure.graph_even_pencil s v.a v.b l m o.Qunit hs hp'
  have hEm : f 0+m • f 1=refR b m+d • refU b m := by
    rw [Agent36GraphClosure.graph_U b o.graph.physical hd0 m l
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp') o.gramR]
    simpa only [f,d,← hv] using
      Agent36GraphClosure.graph_even_pencil s v.a v.b m l o.Qunit
        (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp')
  have hchart : ActualCubic.chart b l m c d=(m-l) • f 1 := by
    unfold ActualCubic.chart ActualCubic.chartConstant
    calc
      _ = (refR b m+d • refU b m)-(refR b l+c • refU b l) := by
        rw [smul_neg]; abel
      _ = (f 0+m • f 1)-(f 0+l • f 1) := by rw [hEm,hEl]
      _ = _ := by rw [sub_smul]; abel
  let P := inv (fixedFrame b 1)*transitionS b a t 1
  have hf : f 1=P 1 0 • D (movedBase b a t).physical 0+
      P 1 1 • D (movedBase b a t).physical 1 :=
    graph_plane_receiver1 o.graph a t o.Qunit hu ht hl hp hg
  change CubicReduction.eval (ActualCubic.chartCoeff b l m) c d=0
  rw [← ActualCubic.chart_expansion s (diagonalInput b) l m c d
    o.graph.physical o.donor o.intertwiner
    (S_factor _ _ _ _ o.sum o.prod) o.shiftL o.shiftR o.gramL o.gramR]
  rw [hchart,hf,smul_add,smul_smul,smul_smul]
  exact ActualCubic.detDiff_zero _
    (balanced_donor_pencil (movedBase b a t).physical hg.physical
      ((m-l)*P 1 0) ((m-l)*P 1 1))

/-- The five-coefficient physical cross remainder vanishes along the
actual regular graph curve. Both the determinant-balance equation
and the raw cross are derived from the same C161 transport. -/
theorem graph_plane_reduced_cross {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hl : planeLg b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (hH : (refR b l+((planeInput b a t).a+(planeInput b a t).b*l) • refU b l).det≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) :
    let v := planeInput b a t
    evalFive (leftMatrix b (diagonalInput b) l m h)
      (v.a+v.b*l) (v.a+v.b*m)=0 := by
  dsimp only
  rw [← left_eval o hq hR hO h _ _
    (graph_plane_chart_cubic o a t hu ht hl hp hg)]
  exact graph_plane_raw_cross o a t hu ht hl hp hg hd hH h

end
end Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
