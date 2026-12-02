import Brent.Paper2.Nonlinear.PhysicalGraphShiftData
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! Exact generic normalization of the original physical graph shift. -/
namespace Brent.Paper2.Nonlinear.OriginalTotal
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K]

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private def shiftRow (A T c z y : K) (h i : Fin 4) : K :=
  ∑ q : Fin 2,
    (if h.val<2 then graphEven A T c z y else graphOdd A T c z y)
      (Fin.ofNat 2 h.val) q *
    lowerRow A T c (Fin.ofNat 4 (2*(h.val/2)+q.val)) i

private theorem graphShift_entry (A T c z y : K) (h : Fin 4) (i j : Fin 8) :
    graphShift A T c z y h i j=
      if j.val=(i.val+4*(h.val/2))%8 then
        shiftRow A T c z y h (Fin.ofNat 4 i.val) else 0 := by
  fin_cases h <;>
    norm_num [graphShift,mix,graph,lower,shiftRow,Fin.ofNat,Fin.mk.injEq,Fin.sum_univ_four,
      Fin.sum_univ_two,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] <;>
    split_ifs <;> (try simp_all only [mul_zero,zero_mul,add_zero,zero_add]) <;> rfl

private theorem physicalShift_entry (b : Base K) (h : Fin 4) (i j : Fin 8) :
    shiftFromPhysical b h i j=
      if j.val=(i.val+4*(h.val/2))%8 then E b h (Fin.ofNat 4 i.val) else 0 := by
  have hs : ((i.val/4+j.val/4)%2=h.val/2 ∧ i.val%4=j.val%4) ↔
      j.val=(i.val+4*(h.val/2))%8 := by omega
  have hf : E (if i.val<4 then b else flip b) h (Fin.ofNat 4 i.val)=
      E b h (Fin.ofNat 4 i.val) := by split <;> rfl
  unfold shiftFromPhysical graded diag
  simp only [hf,Fin.ext_iff,Fin.val_ofNat]
  by_cases hp : (i.val/4+j.val/4)%2=h.val/2
  · by_cases hi : i.val%4=j.val%4
    · have hj := hs.mp ⟨hp,hi⟩
      rw [if_pos hp,if_pos hi,if_pos hj]
    · have hj : j.val≠(i.val+4*(h.val/2))%8 := fun hh => hi (hs.mpr hh).2
      rw [if_pos hp,if_neg hi,if_neg hj]
  · have hj : j.val≠(i.val+4*(h.val/2))%8 := fun hh => hp (hs.mpr hh).1
    rw [if_neg hp,if_neg hj]

/-- Convert the graph parameter once, before checking any matrix entry.
The four physical coefficients remain independent in this identity. -/
private theorem graph_scalar_physical [CharZero K] (p : Base K) (y : K)
    (hy : y=(p.w+p.z)*(p.A+p.T)^2/(4*p.A*p.T))
    (ha : p.A≠0) (ht : p.T≠0) (hplus : p.A+p.T≠0)
    (hz : p.z≠0) (hG : G p≠0) :
    ActualGraph.cgraph p.A p.T p.z y=
      -p.w*(p.A+1)*k p*(p.w+p.z)*(p.z+2)/(p.z*G p) := by
  have h1 : ActualGraph.g1 p.A p.T p.z y=
      -(p.A+p.T)^4*p.z*G p/p.A := by
    rw [hy]
    simp [ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,G,G0,k]
    field_simp [ha,ht] <;> ring
  have h0 : ActualGraph.g0 p.A p.T p.z y=
      -(p.A+p.T)^4*(p.A+1)*k p*p.w*(p.w+p.z)*(p.z+2)/p.A := by
    rw [hy]
    simp [ActualGraph.g0,ActualGraph.q,ActualGraph.κbase,k]
    field_simp [ha,ht] <;> ring
  rw [ActualGraph.cgraph,h0,h1]
  field_simp [ha,hplus,hz,hG] <;> ring

/-- The sixteen nonzero scalar rows of the graph shift, expressed in
the original physical variables. The parity support is handled separately. -/
private theorem graph_row_physical [CharZero K] (p : Base K) (c y : K)
    (hy : y=(p.w+p.z)*(p.A+p.T)^2/(4*p.A*p.T))
    (hc : c= -p.w*(p.A+1)*k p*(p.w+p.z)*(p.z+2)/(p.z*G p))
    (ha : p.A≠0) (ht : p.T≠0) (ha1 : p.A+1≠0)
    (hminus : p.A-p.T≠0) (hplus : p.A+p.T≠0) (htp : p.T+1≠0)
    (hk : p.A+p.T^2≠0) (hz : p.z≠0) (hz1 : p.z+1≠0) (hz2 : p.z+2≠0)
    (hw : p.w≠0) (hwz : p.w+p.z≠0) (hG : G p≠0) (h i : Fin 4) :
    shiftRow p.A p.T c p.z y h i=E p h i := by
  have hkp : k p≠0 := hk
  rw [hy,hc]
  fin_cases h <;> fin_cases i <;>
    simp [shiftRow,graphEven,graphOdd,lowerRow,Fin.ofNat,MarkedGraph.rawP,MarkedGraph.rawQ,
      MarkedGraph.had,ActualGraph.q,E,Eraw,columnSign,
      Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [ha,ht,ha1,hminus,hplus,htp,hk,hkp,hz,hz1,hz2,hw,hwz,hG] <;>
    (try simp only [G,G0,k,f,W,L]) <;> ring

/-- Generic graph-shift identity. This is checked entrywise as a
rational identity, retaining all six independent base parameters.
The nonzero assumptions are precisely the generic denominator open. -/
theorem graph_shift_binding [CharZero K] (A T s r z y : K)
    (hA : A≠0) (hT : T≠0) (hA1 : A+1≠0)
    (hAT : A-T≠0) (hATp : A+T≠0) (hTp : T+1≠0)
    (hk : A+T^2≠0) (hz : z≠0) (hz1 : z+1≠0) (hz2 : z+2≠0)
    (hy : y≠0) (hw : (physicalBase A T s r z y).w≠0)
    (hwz : (physicalBase A T s r z y).w+z≠0)
    (hG : G (physicalBase A T s r z y)≠0)
    (hc : ActualGraph.cgraph A T z y≠0) (hg : ActualGraph.g1 A T z y≠0)
    (h : Fin 4) :
    graphShift A T (ActualGraph.cgraph A T z y) z y h=
      shiftFromPhysical (physicalBase A T s r z y) h := by
  let p := physicalBase A T s r z y
  have hy' : y=(p.w+p.z)*(p.A+p.T)^2/(4*p.A*p.T) := by
    dsimp [p,physicalBase]
    field_simp [hA,hT,hATp] <;> ring
  have hc' := graph_scalar_physical p y hy' hA hT hATp hz hG
  change graphShift p.A p.T (ActualGraph.cgraph p.A p.T p.z y) p.z y h=
    shiftFromPhysical p h
  ext i j
  rw [graphShift_entry,physicalShift_entry]
  split_ifs
  · exact graph_row_physical p _ y hy' hc' hA hT hA1 hAT hATp hTp hk
      hz hz1 hz2 hw hwz hG h (Fin.ofNat 4 i.val)
  · rfl

end Brent.Paper2.Nonlinear.OriginalTotal
