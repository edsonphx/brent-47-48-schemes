import Brent.Paper2.Residual.ActualAlternateTargets
import Brent.Paper2.Nonlinear.ActualDonorCompatibility

/-! The fourth nonmoving target is the exact reflected receiving
pencil. Its quadratic words are inherited by simultaneous
transpose-conjugacy from the same physical donor algebra. -/
namespace Brent.Paper2.Residual.ActualReflectedTarget
open scoped BigOperators
open Nonlinear RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (Marked referenceBase reference_marked ne_of_regular)
open RelativeFrame RelativeTransport
open ActualTargetBinding
open ActualGroupReferences (M)
open ActualGroupFrames
open RelativeMovingFrames (undoLower lowerChange undo_lower_mul)
open ActualDonorWordSpan
open ActualTargetWordAlgebra
open Receiving.GraphReflection
open Receiving.ActualDonorCompatibility (shift_difference J_difference)
open RationalAnchor (I)
noncomputable section
local notation "β" => referenceBase
local notation "β₀" => Receiving.anchorBase

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | decide))

theorem graphOpen (b : Receiving.GraphBase K) (hb : Marked b) :
    GraphOpen b := by
  have hA := hb.A
  have hT := hb.T
  have hz := hb.z
  have hw := RelativeGraphSource.w_regular b hb
  have hY : MatAt ctx (Receiving.graphY b.A b.T b.z b.y b.c)
      (Receiving.graphY β₀.A β₀.T β₀.z β₀.y β₀.c) :=
    matrix_add ctx (matrix_smul ctx hb.z (RelativeFrameAt.rawP_regular b hb))
      (matrix_smul ctx hb.y (RelativeFrameAt.rawQ_regular b hb))
  have hYo : MatAt ctx (had b.physical (Receiving.graphY b.A b.T b.z b.y b.c))
      (had β₀.physical (Receiving.graphY β₀.A β₀.T β₀.z β₀.y β₀.c)) :=
    fun i j => RegularAt.mul ctx (hY i j) (RelativeFrameAt.had_regular b hb i j)
  have hF : At ctx (F b.physical) (F β₀.physical) := by
    simp [F,dn,hn,BN,Receiving.tr,Receiving.det,PhysicalSource.L]
    reg
  have hL : At ctx (lvN b.physical) (lvN β₀.physical) := by
    simp [lvN,F,dn,hn,BN,Receiving.tr,Receiving.det,PhysicalSource.L]
    reg
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := RelativeFrameAt.gauge_regular b hb
  exact ⟨unitOpen b hb,
    ne_of_regular (RegularAt.add ctx hA hT) (by decide),
    ne_of_regular (RegularAt.sub ctx hA hT) (by decide),
    ne_of_regular (RegularAt.add ctx hT (one ctx)) (by decide),
    RelativeGraphSource.graphDen_nonzero b hb,
    ((Matrix.isUnit_iff_isUnit_det _).mp (RelativeSpectralCoordinates.det_unit_of_regular ctx hY (by decide))).ne_zero,
    ((Matrix.isUnit_iff_isUnit_det _).mp (RelativeSpectralCoordinates.det_unit_of_regular ctx hYo (by decide))).ne_zero,
    ne_of_regular hF (by decide),ne_of_regular hL (by decide),
    ((Matrix.isUnit_iff_isUnit_det _).mp (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (matrix_mul ctx hV hJ) (by decide))).ne_zero,
    ((Matrix.isUnit_iff_isUnit_det _).mp (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (matrix_mul ctx hVo hJ) (by decide))).ne_zero⟩

theorem raw_total_flat :
    full physicalTotal=change (stack
      (flatten (PhysicalSource.D β.physical))
      (flatten (Receiving.shiftInPhysical β (Receiving.gauge β)))) := by
  unfold physicalTotal
  rw [← slice_change,← stack_halves (Receiving.total RelativeTargetBinding.referenceSource)]
  rfl

theorem reflected_contract :
    flatten (fieldY 4)=flatten (PhysicalSource.D β.physical)+
      reflectedVertex β*flatten (Receiving.shiftInPhysical β (Receiving.gauge β)) := by
  let U := flatten (PhysicalSource.D β.physical)
  let V := flatten (Receiving.shiftInPhysical β (Receiving.gauge β))
  have hw : (sourceW 4).map ctx.emb=
      fun i j => if j.val<4 then (1 : Matrix (Fin 4) (Fin 4) K) i (Fin.ofNat 4 j.val)
      else (reflectedVertex β*undoLower K) i (Fin.ofNat 4 j.val) := by
    have hU : (undoLower RelativeSourceSubstitution.Source).map ctx.emb=undoLower K := by
      ext i j; simp [undoLower,apply_ite]
    have hR : (liftMat reflected_regular*undoLower RelativeSourceSubstitution.Source).map ctx.emb=
        reflectedVertex β*undoLower K := by
      rw [Matrix.map_mul,liftMat_emb,hU]
    ext i j
    change ctx.emb (reflectedFrame i j)=_
    unfold reflectedFrame join
    split
    · simp [Matrix.one_apply,apply_ite]
    · exact congrFun (congrFun hR i) _
  have h : flatten (fieldY 4)=(sourceW 4).map ctx.emb*full physicalTotal := by
    ext k j
    simp [flatten,fieldY,RationalAnchor.mode,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,full]
  rw [h,hw,raw_total_flat]
  change _*change (stack U V)=U+reflectedVertex β*V
  have he :
      (fun i j => if j.val<4 then (1 : Matrix (Fin 4) (Fin 4) K) i (Fin.ofNat 4 j.val)
        else (reflectedVertex β*undoLower K) i (Fin.ofNat 4 j.val))*
      change (stack U V)=U+(reflectedVertex β*undoLower K)*(lowerChange K*V) := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Fin.sum_univ_succ,
        change_entry,stack,lowerChange] <;> ring
  rw [he]
  congr 1
  calc
    _ = reflectedVertex β*((undoLower K*lowerChange K)*V) := by noncomm_ring
    _ = _ := by rw [undo_lower_mul,Matrix.one_mul]

theorem reflected_pencil (k : Fin 4) :
    fieldY 4 k=(if k.val%2=0 then -β.A else 1) •
      PhysicalSource.R β.physical (PhysicalSource.pair k) := by
  let b := β
  let u := graphOpen b reference_marked
  have hc := reflected_contract
  rw [reflectedVertex,← RelativeFrame.flatten_block_mix] at hc
  have hs (h : Fin 4) : Receiving.shiftInPhysical b (Receiving.gauge b) h=
      PhysicalSource.R b.physical h+Receiving.ActualDonorCompatibility.extra b h := by
    have hh := shift_difference b u h
    exact sub_eq_iff_eq_add.mp hh
  ext i j
  have h := congrFun (congrFun hc k) (RelativeFrameAt.entryIndex i j)
  simp only [flatten,Matrix.add_apply,RelativeFrameAt.entryIndex_left,
    RelativeFrameAt.entryIndex_right] at h
  rw [h]
  have hJ := congrFun (congrFun (J_difference b u.physical.A k) i) j
  have hm : Receiving.mix2 (Receiving.gauge b).J
      (Receiving.shiftInPhysical b (Receiving.gauge b)) k=
      OriginalTotal.shiftFromPhysical b.physical k-
        Receiving.ActualDonorCompatibility.reflectedShift b.physical k := by
    rw [show Receiving.shiftInPhysical b (Receiving.gauge b)=
      (fun h => PhysicalSource.R b.physical h+Receiving.ActualDonorCompatibility.extra b h)
      from funext hs]
    exact J_difference b u.physical.A k
  simp only [if_t_t,hm,Matrix.sub_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.D,PhysicalSource.R,PhysicalSource.graded,
      PhysicalSource.donor,PhysicalSource.receiver,PhysicalSource.diag,
      PhysicalSource.pair,OriginalTotal.shiftFromPhysical,
      Receiving.ActualDonorCompatibility.reflectedShift,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.ofNat,
      b, u.physical.A] <;>
    field_simp [u.physical.A] <;> ring

theorem omega_unit (b : Receiving.GraphBase K) (h : Marked b) :
    IsUnit (PhysicalSource.Om b.physical) := by
  let p := b.physical
  have u := unitOpen b h
  have hr := ne_of_regular h.r (by decide)
  have hp := PhysicalSource.omega_unit p u hr
  have hq := PhysicalSource.omega_unit (PhysicalSource.flip p) u.flip
    (neg_ne_zero.mpr hr)
  let L := Receiving.inv (PhysicalSource.omega p)
  let R := Receiving.inv (PhysicalSource.omega (PhysicalSource.flip p))
  have hl := Receiving.inv_left (PhysicalSource.omega p) hp
  have hh := Receiving.inv_left (PhysicalSource.omega (PhysicalSource.flip p)) hq
  let Z : M K := fun i j =>
    if i.val/4=j.val/4 then
      (if i.val<4 then L else R) (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else 0
  have hz : Z*PhysicalSource.Om p=1 := by
    ext i j
    have h₀ := congrFun (congrFun hl (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
    have h₁ := congrFun (congrFun hh (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
    fin_cases i <;> fin_cases j <;>
      norm_num [Z,PhysicalSource.Om,PhysicalSource.graded,Matrix.mul_apply,
        Matrix.one_apply,Fin.sum_univ_succ,Fin.ofNat] at h₀ h₁ ⊢ <;>
      first | exact h₀ | exact h₁ | rfl
  exact isUnit_of_mul_isUnit_right (show IsUnit (Z*PhysicalSource.Om p) by rw [hz]; exact isUnit_one)

end
end Brent.Paper2.Residual.ActualReflectedTarget
