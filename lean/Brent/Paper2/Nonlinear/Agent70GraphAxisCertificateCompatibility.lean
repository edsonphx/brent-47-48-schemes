import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateReceiver

/-! C161/C192 actual compatibility on the graph plane. The receiving
slices are identified with an invertible slice transport of a genuine
second physical donor. The commutation conclusion is not assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
open PhysicalSource
open GraphReflection
open DonorDivisionBoundary
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem mix2_congr_pair (M : M2 (K:=K)) (f g : Fin 4 → M8 (K:=K))
    (h : Fin 4)
    (hf : ∀ j : Fin 2, f (Fin.ofNat 4 (2*(h.val/2)+j.val))=
      g (Fin.ofNat 4 (2*(h.val/2)+j.val))) :
    mix2 M f h=mix2 M g h := by
  unfold mix2
  apply Finset.sum_congr rfl
  intro j _
  rw [hf j]

theorem mix2_add_family (M : M2 (K:=K)) (f g : Fin 4 → M8 (K:=K))
    (h : Fin 4) :
    mix2 M (fun j => f j+g j) h=mix2 M f h+mix2 M g h := by
  simp [mix2,smul_add,Fin.sum_univ_two] <;> abel

theorem mix2_sub_family (M : M2 (K:=K)) (f g : Fin 4 → M8 (K:=K))
    (h : Fin 4) :
    mix2 M (fun j => f j-g j) h=mix2 M f h-mix2 M g h := by
  simp [mix2,smul_sub,Fin.sum_univ_two] <;> abel

theorem mix2_add_matrix (M N : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (h : Fin 4) :
    mix2 (M+N) f h=mix2 M f h+mix2 N f h := by
  simp [mix2,Matrix.add_apply,add_smul,Fin.sum_univ_two] <;> abel

theorem mix2_sub_matrix (M N : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (h : Fin 4) :
    mix2 (M-N) f h=mix2 M f h-mix2 N f h := by
  simp [mix2,Matrix.sub_apply,sub_smul,Fin.sum_univ_two] <;> abel

theorem transitionW_pair (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    transitionW b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=transitionW b a t h := by
  fin_cases h <;> fin_cases j <;> rfl

theorem correction_pair (b : GraphBase K) (a t : K) (h : Fin 4) (j : Fin 2) :
    receiverCorrection b a t (Fin.ofNat 4 (2*(h.val/2)+j.val))=
      receiverCorrection b a t h := by
  fin_cases h <;> fin_cases j <;> rfl

def fixedFrame (b : GraphBase K) (h : Fin 4) : M2 :=
  ActualDonorCompatibility.Vpair b h*(gauge b).J

theorem fixedFrame_pair (b : GraphBase K) (h : Fin 4) (j : Fin 2) :
    fixedFrame b (Fin.ofNat 4 (2*(h.val/2)+j.val))=fixedFrame b h := by
  fin_cases h <;> fin_cases j <;> rfl

theorem fixedFrame_unit (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    (fixedFrame b h).det≠0 := by
  by_cases he : h.val<2
  · simpa [fixedFrame,ActualDonorCompatibility.Vpair,he] using u.evenFrame
  · simpa [fixedFrame,ActualDonorCompatibility.Vpair,he] using u.oddFrame

theorem transition_inverse (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (h : Fin 4) :
    transitionS b a t h*(1-transitionW b a t h)=1 := by
  by_cases he : h.val<2
  · simpa [transitionS,transitionW,he] using evenS_inverse b a t hu
  · simpa [transitionS,transitionW,he] using oddS_inverse b u a t hp ht hl

theorem transported_formula (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    transported b a t h=OriginalTotal.upper b.physical h+
      mix2 (transitionS b a t h-1) (D b.physical) h := by
  let S := transitionS b a t h
  let W := transitionW b a t h
  have hh : transported b a t h=
      mix2 S (fun j => OriginalTotal.upper b.physical j-
        mix2 W (OriginalTotal.shiftFromPhysical b.physical) j) h := by
    unfold transported
    apply mix2_congr_pair
    intro j
    rw [moved_donor b u a t hu ht hp hg,transitionW_pair]
  have hi : S*(1-W)=1 := transition_inverse b u a t hu ht hl hp h
  rw [Matrix.mul_sub,Matrix.mul_one] at hi
  have hw : S*W=S-1 := by
    calc
      _ = S-(S-S*W) := by abel
      _ = _ := by rw [hi]
  rw [hh,mix2_sub_family,ActualDonorCompatibility.mix2_comp,hw]
  change _=OriginalTotal.upper b.physical h+mix2 (S-1) (D b.physical) h
  simp_rw [donor_upper_shift,mix2_sub_family,mix2_sub_matrix,
    ActualDonorCompatibility.mix2_one]
  abel

theorem extra_mix (b : GraphBase K) (h : Fin 4) :
    ActualDonorCompatibility.extra b h=mix2 (-Jinv b) (D b.physical) h := by
  fin_cases h <;>
    simp [ActualDonorCompatibility.extra,mix2,Jinv,Matrix.neg_apply,
      Fin.sum_univ_two,Fin.ofNat,neg_smul]

theorem frame_extra (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    mix2 (fixedFrame b h) (ActualDonorCompatibility.extra b) h=
      -mix2 (ActualDonorCompatibility.Vpair b h) (D b.physical) h := by
  simp_rw [extra_mix]
  rw [ActualDonorCompatibility.mix2_comp]
  unfold fixedFrame
  rw [Matrix.mul_neg,mul_assoc,J_right b u.physical.A,mul_one]
  simp [mix2,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem frame_base (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    mix2 (fixedFrame b h) (R b.physical) h=
      OriginalTotal.upper b.physical h+
        mix2 (ActualDonorCompatibility.Vpair b h-1) (D b.physical) h := by
  have hv := ActualDonorCompatibility.vertex_binding b u h
  change mix2 (fixedFrame b h) (fun k => R b.physical k+
    ActualDonorCompatibility.extra b k) h=OriginalTotal.shiftFromPhysical b.physical h at hv
  rw [mix2_add_family,frame_extra b u] at hv
  have he : OriginalTotal.shiftFromPhysical b.physical h=
      OriginalTotal.upper b.physical h-D b.physical h := by
    rw [donor_upper_shift]; abel
  calc
    _ = OriginalTotal.shiftFromPhysical b.physical h+
        mix2 (ActualDonorCompatibility.Vpair b h) (D b.physical) h := by
      rw [← hv]; abel
    _ = _ := by
      rw [he,mix2_sub_matrix,ActualDonorCompatibility.mix2_one]
      abel

/-- Exact identity between the physical receiving family and the
C161 transported compatible donor, in the fixed original frame. -/
theorem receiving_in_frame (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    mix2 (fixedFrame b h)
      (receiving (EtaArchive.actualSource b) (planeInput b a t)) h=transported b a t h := by
  let F := fixedFrame b h
  let V := ActualDonorCompatibility.Vpair b h
  let C := receiverCorrection b a t h
  have hh : mix2 F (receiving (EtaArchive.actualSource b) (planeInput b a t)) h=
      mix2 F (fun j => R b.physical j+mix2 C (D b.physical) j) h := by
    apply mix2_congr_pair
    intro j
    rw [graph_plane_receiving b u a t hQ,correction_pair]
  have hC : V+F*C=transitionS b a t h := receiverCorrection_frame b u a t hl h
  rw [hh,mix2_add_family,ActualDonorCompatibility.mix2_comp,frame_base b u,
    transported_formula b u a t hu ht hl hp hg]
  change OriginalTotal.upper b.physical h+mix2 (V-1) (D b.physical) h+
    mix2 (F*C) (D b.physical) h=_
  have hsum : (V-1)+F*C=transitionS b a t h-1 := by rw [← hC]; abel
  rw [← add_assoc,← mix2_add_matrix,hsum]

theorem receiving_as_transport (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    receiving (EtaArchive.actualSource b) (planeInput b a t) h=
      mix2 (inv (fixedFrame b h)) (transported b a t) h := by
  let F := fixedFrame b h
  let f := receiving (EtaArchive.actualSource b) (planeInput b a t)
  change f h=mix2 (inv F) (transported b a t) h
  calc
    _ = mix2 (inv F*F) f h := by
      rw [inv_left _ (fixedFrame_unit b u h),ActualDonorCompatibility.mix2_one]
    _ = mix2 (inv F) (fun j => mix2 F f j) h :=
      (ActualDonorCompatibility.mix2_comp _ _ _ _).symm
    _ = _ := by
      apply mix2_congr_pair
      intro j
      rw [← receiving_in_frame b u a t hQ hu ht hl hp hg,
        fixedFrame_pair]
      rfl

/-- Actual graph-plane compatibility in characteristic zero, normalized
at the genuine second donor reference. The only conditions are
the graph cubic and explicit source/reference opens. -/
theorem graph_plane_compatible (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (h k : Fin 4) :
    Commute
      (receiving (EtaArchive.actualSource b) (planeInput b a t) h*
        inv (D (movedBase b a t).physical 1))
      (receiving (EtaArchive.actualSource b) (planeInput b a t) k*
        inv (D (movedBase b a t).physical 1)) := by
  rw [receiving_as_transport b u a t hQ hu ht hl hp hg h,
    receiving_as_transport b u a t hQ hu ht hl hp hg k,
    mix2_right_mul,mix2_right_mul]
  apply commute_mix2
  intro j
  apply Commute.symm
  apply commute_mix2
  intro i
  exact transported_compatible b a t hg hd j i

end
end Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
