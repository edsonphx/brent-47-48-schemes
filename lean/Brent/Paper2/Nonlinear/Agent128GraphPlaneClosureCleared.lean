import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosure

/-! The scalar-zero graph boundary is excluded by graph_plane_compatible.
Keep the actual odd numerator instead. The odd transition is multiplied
by the same scalar as the physical odd slices, BEFORE specializing.
Thus there is no division by planeLg or qo in the transport identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
open PhysicalSource GraphReflection Agent70GraphAxisCertificate DonorDivisionBoundary
open ActualNumerators ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def planeWeight (b : GraphBase K) (a t : K) (h : Fin 4) : K :=
  if h.val<2 then 1 else qo (EtaArchive.actualSource b) (planeInput b a t)
def planeCorrection (b : GraphBase K) (a t : K) (h : Fin 4) : M2 :=
  if h.val<2 then planeAe b a t else planeAo b a t
def planeNumerator (b : GraphBase K) (a t : K) (h : Fin 4) : M8 :=
  planeWeight b a t h • R b.physical h+
    mix2 (planeCorrection b a t h) (D b.physical) h
def scaledS (b : GraphBase K) (a t : K) (h : Fin 4) : M2 :=
  if h.val<2 then evenS b a t else (gauge b).lv⁻¹ • adj (graphN b a t)

theorem weight_pair (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    planeWeight b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=planeWeight b a t h := by
  fin_cases h <;> fin_cases j <;> rfl
theorem correction_pair_cleared (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    planeCorrection b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=planeCorrection b a t h := by
  fin_cases h <;> fin_cases j <;> rfl

theorem mix2_smul_matrix (q : K) (M : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (h : Fin 4) : mix2 (q • M) f h=q • mix2 M f h := by
  simp [mix2,Matrix.smul_apply,smul_eq_mul,smul_smul,Fin.sum_univ_two,smul_add]

theorem mix2_smul_family (q : K) (M : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (h : Fin 4) : mix2 M (fun j => q • f j) h=q • mix2 M f h := by
  simp [mix2,smul_smul,Fin.sum_univ_two,smul_add,mul_comm]

theorem scaledS_complement (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (h : Fin 4) :
    scaledS b a t h*(1-transitionW b a t h)=planeWeight b a t h • (1 : M2) := by
  by_cases he : h.val<2
  · simpa [scaledS,transitionW,planeWeight,he] using evenS_inverse b a t hu
  · simp only [scaledS,transitionW,planeWeight,he,if_false]
    rw [oddW_complement b a t ht,Matrix.smul_mul,Matrix.mul_smul,
      adj_right_two,odd_transition_on_cubic b u a t hp,smul_smul,smul_smul,
      graph_plane_qo b u]
    congr 1
    field_simp [ht,lv_ne b u] <;> ring

theorem scaledS_frame (b : GraphBase K) (u : GraphOpen b) (a t : K) (h : Fin 4) :
    planeWeight b a t h • ActualDonorCompatibility.Vpair b h+
      fixedFrame b h*planeCorrection b a t h=scaledS b a t h := by
  by_cases he : h.val<2
  · simpa [planeWeight,ActualDonorCompatibility.Vpair,fixedFrame,
      planeCorrection,scaledS,he] using plane_even_frame b u a t
  · simp only [planeWeight,ActualDonorCompatibility.Vpair,fixedFrame,
      planeCorrection,scaledS,he,if_false]
    rw [planeAo_frame b u a t]
    have hq : qo (EtaArchive.actualSource b) (planeInput b a t)=1+planeEll b a t := by
      rw [qo,graph_plane_slots b u]
      rfl
    rw [hq,add_smul,one_smul]
    calc
      _ = (gauge b).Vo+(gauge b).lv⁻¹ • adj (deltaN b a t) := by abel
      _ = _ := by rw [Vo_formula,← smul_add,← adj_add_two,← graphN_add]

/-- The odd transport holds on the scalar-zero line, not only on
its complement. Both sides are the original cleared numerator. -/
theorem cleared_receiving_in_frame (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    mix2 (fixedFrame b h) (planeNumerator b a t) h=
      mix2 (scaledS b a t h) (D (movedBase b a t).physical) h := by
  let F := fixedFrame b h
  let V := ActualDonorCompatibility.Vpair b h
  let C := planeCorrection b a t h
  let T := scaledS b a t h
  let W := transitionW b a t h
  let q := planeWeight b a t h
  have hleft : mix2 F (planeNumerator b a t) h=
      mix2 F (fun j => q • R b.physical j+mix2 C (D b.physical) j) h := by
    apply mix2_congr_pair
    intro j
    simp only [planeNumerator,weight_pair,correction_pair_cleared,q,C]
  have hright : mix2 T (D (movedBase b a t).physical) h=
      mix2 T (fun j => OriginalTotal.upper b.physical j-
        mix2 W (OriginalTotal.shiftFromPhysical b.physical) j) h := by
    apply mix2_congr_pair
    intro j
    rw [moved_donor b u a t hu ht hp hg,transitionW_pair]
  have hTW : T*W=T-q • (1 : M2) := by
    have hh : T*(1-W)=q • (1 : M2) := scaledS_complement b u a t hu ht hp h
    rw [Matrix.mul_sub,Matrix.mul_one] at hh
    calc
      _ = T-(T-T*W) := by abel
      _ = _ := by rw [hh]
  have hFC : q • V+F*C=T := scaledS_frame b u a t h
  change mix2 F (planeNumerator b a t) h=mix2 T (D (movedBase b a t).physical) h
  rw [hleft,mix2_add_family,mix2_smul_family,ActualDonorCompatibility.mix2_comp,
    frame_base b u,hright,mix2_sub_family,ActualDonorCompatibility.mix2_comp,hTW]
  change q • (OriginalTotal.upper b.physical h+mix2 (V-1) (D b.physical) h)+
      mix2 (F*C) (D b.physical) h=
    mix2 T (OriginalTotal.upper b.physical) h-
      mix2 (T-q • (1 : M2)) (OriginalTotal.shiftFromPhysical b.physical) h
  have hd : ∀ j, OriginalTotal.shiftFromPhysical b.physical j=
      OriginalTotal.upper b.physical j-D b.physical j := by
    intro j
    rw [donor_upper_shift]
    abel
  have hsum : q • (V-1)+F*C=T-q • (1 : M2) := by
    rw [← hFC,smul_sub]
    abel
  simp_rw [hd]
  rw [mix2_sub_family,mix2_sub_matrix (T) (q • (1 : M2)),
    mix2_smul_matrix,ActualDonorCompatibility.mix2_one]
  rw [smul_add,← mix2_smul_matrix,add_assoc,← mix2_add_matrix,hsum]
  abel

def clearedTransport (b : GraphBase K) (a t : K) (h : Fin 4) : M8 :=
  mix2 (scaledS b a t h) (D (movedBase b a t).physical) h

theorem cleared_as_transport (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    planeNumerator b a t h=mix2 (inv (fixedFrame b h)) (clearedTransport b a t) h := by
  let F := fixedFrame b h
  let f := planeNumerator b a t
  calc
    _ = mix2 (inv F*F) f h := by
      rw [inv_left _ (fixedFrame_unit b u h),ActualDonorCompatibility.mix2_one]
    _ = mix2 (inv F) (fun j => mix2 F f j) h :=
      (ActualDonorCompatibility.mix2_comp _ _ _ _).symm
    _ = _ := by
      apply mix2_congr_pair
      intro j
      unfold clearedTransport
      rw [← cleared_receiving_in_frame b u a t hu ht hp hg,fixedFrame_pair]

theorem clearedTransport_compatible (b : GraphBase K) (a t : K)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0) (h k : Fin 4) :
    Commute (clearedTransport b a t h*inv (D (movedBase b a t).physical 1))
      (clearedTransport b a t k*inv (D (movedBase b a t).physical 1)) := by
  unfold clearedTransport
  rw [mix2_right_mul,mix2_right_mul]
  apply commute_mix2
  intro j
  apply Commute.symm
  apply commute_mix2
  intro i
  exact DonorAlgebra.physical_commutes _ hg.physical hd j i

/-- The actual cleared numerator family commutes even at qo=0,
provided the moved graph source is regular. No cross hypothesis. -/
theorem cleared_graph_plane_compatible (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0) (h k : Fin 4) :
    Commute (planeNumerator b a t h*inv (D (movedBase b a t).physical 1))
      (planeNumerator b a t k*inv (D (movedBase b a t).physical 1)) := by
  rw [cleared_as_transport b u a t hu ht hp hg h,
    cleared_as_transport b u a t hu ht hp hg k,mix2_right_mul,mix2_right_mul]
  apply commute_mix2
  intro j
  apply Commute.symm
  apply commute_mix2
  intro i
  exact clearedTransport_compatible b a t hg hd j i

/-- No inverse of qo is introduced when forming the original odd
affine numerator. This identity is valid even at the pole. -/
theorem affine_odd_raw (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A) (h : Fin 2) :
    affine (oddAffine s v l m h) (v.a+v.b*l) (v.a+v.b*m)=
      qo s v • R s.base.physical (oddIndex h)+L s v*
      (if h=0 then oddMix s v 1 • D s.base.physical 2+oddMix s v 2 • D s.base.physical 3
       else oddMix s v 3 • D s.base.physical 2-oddMix s v 1 • D s.base.physical 3) := by
  have h0 : qo s v=1+(v.a+v.b*l)*mixLeft s l m 0+
      (v.a+v.b*m)*mixRight s l m 0 := by
    rw [qo,mixing_root_binding s v l m hne hs hp 0]
    ring
  fin_cases h <;>
    simp only [affine,oddAffine,oddCoefficient,oddIndex,Fin.isValue,
      if_true,if_false,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals
    rw [h0]
    simp_rw [mixing_root_binding s v l m hne hs hp]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      add_smul,sub_smul,smul_add,smul_sub,smul_smul,one_smul]
    module

theorem cleared_even_binding (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0) (h : Fin 4) (he : h.val<2) :
    planeNumerator b a t h=receiving (EtaArchive.actualSource b) (planeInput b a t) h := by
  rw [graph_plane_receiving b u a t hQ]
  simp [planeNumerator,planeWeight,planeCorrection,receiverCorrection,he]

theorem cleared_odd_binding (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m) (h : Fin 2) :
    let v := planeInput b a t
    affine (oddAffine (EtaArchive.actualSource b) v l m h) (v.a+v.b*l) (v.a+v.b*m)=
      planeNumerator b a t (oddIndex h) := by
  dsimp only
  rw [affine_odd_raw _ _ l m o.distinct o.sum o.prod h]
  have hL := boundary_L (EtaArchive.actualSource b)
    (planeInput b a t).a (planeInput b a t).b o.Qunit
  change L (EtaArchive.actualSource b) (planeInput b a t)=1 at hL
  have htrace : planeAo b a t 1 1= -planeAo b a t 0 0 := by
    have ht := planeAo_trace b o.graph a t
    unfold tr at ht
    linear_combination ht
  fin_cases h <;>
    simp [hL,planeNumerator,planeWeight,planeCorrection,oddIndex,
      graph_plane_slots b o.graph,mix2,Fin.sum_univ_two,Fin.ofNat,htrace,
      sub_eq_add_neg,neg_smul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent128GraphPlaneClosure
