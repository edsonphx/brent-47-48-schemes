import Brent.Paper2.JetCertificate.OriginalGauge
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block00
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block01
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block02
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block03
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block04
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block05
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block06
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block07
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block08
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block09
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block10
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block11
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block12
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block13
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block14
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block15
import Brent.Paper2.JetCertificate.OriginalPivot.Checks.Block16

namespace Brent.Paper2.JetCertificate.OriginalPivot
open Brent
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

open scoped BigOperators

theorem checked : ∀ i : PIdx, checkRow 3 source witness i = true := by
  apply RightInverse.all_of_blocks8 _ 270 (by decide)
  intro b r
  have hb := b.isLt
  by_cases h : b.val < 256
  · let g : Fin 16 := ⟨b.val/16, by omega⟩
    let j : Fin 16 := ⟨b.val%16, by omega⟩
    have hgroup : ∀ (g j : Fin 16),
        checkRow 3 source witness
          (Fin.ofNat 2153 (128*g.val+8*j.val+r.val)) = true := by
      intro g j
      fin_cases g
      · exact checkedBlock0 j r
      · exact checkedBlock1 j r
      · exact checkedBlock2 j r
      · exact checkedBlock3 j r
      · exact checkedBlock4 j r
      · exact checkedBlock5 j r
      · exact checkedBlock6 j r
      · exact checkedBlock7 j r
      · exact checkedBlock8 j r
      · exact checkedBlock9 j r
      · exact checkedBlock10 j r
      · exact checkedBlock11 j r
      · exact checkedBlock12 j r
      · exact checkedBlock13 j r
      · exact checkedBlock14 j r
      · exact checkedBlock15 j r
    have he : 8*b.val+r.val = 128*g.val+8*j.val+r.val := by
      change 8*b.val+r.val = 128*(b.val/16)+8*(b.val%16)+r.val
      omega
    rw [he]
    exact hgroup g j
  · let j : Fin 14 := ⟨b.val-256, by omega⟩
    have he : 8*b.val+r.val = 2048+8*j.val+r.val := by
      change 8*b.val+r.val = 2048+8*(b.val-256)+r.val
      omega
    rw [he]
    exact checkedBlock16 j r

def A : Matrix PIdx PIdx (ZMod 3) :=
  fun i j => (JInt (eqAt j) (colAt i) : ZMod 3)

def B : Matrix PIdx PIdx (ZMod 3) :=
  fun j k => value 3 (normalize 3 (witness.raw j)) k.val

theorem inverse_product : A * B = 1 := by
  ext i k
  have he : applySparse 3 (fun j => normalize 3 (witness.raw j))
      (source i) = singleton 3 i.val 1 :=
    of_decide_eq_true (checked i)
  have hv := congrArg (fun a : Row => value 3 a k.val) he
  change value 3 (applySparse 3 (fun j => normalize 3 (witness.raw j))
    (source i)) k.val = value 3 (singleton 3 i.val 1) k.val at hv
  rw [applySparse_value (by decide : (3 : Nat) = 2 ∨ 3 = 3) _
      (fun j => normalize_valid 3 (witness.raw j)),
    value_singleton (by decide : (3 : Nat) = 2 ∨ 3 = 3)] at hv
  simpa [A,B,Matrix.mul_apply,Matrix.one_apply,source_entry,Fin.val_inj] using hv

theorem modular_det_ne_zero :
    ((integralPivot eqAt colAt).map (Int.castRingHom (ZMod 3))).det ≠ 0 := by
  intro h
  have hA : A = ((integralPivot eqAt colAt).map
      (Int.castRingHom (ZMod 3))).transpose := rfl
  have hz : A.det = 0 := by rw [hA,Matrix.det_transpose,h]
  have hp := congrArg Matrix.det inverse_product
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at hp
  exact zero_ne_one hp

theorem rational_det_ne_zero : (rationalPivot eqAt colAt).det ≠ 0 :=
  Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ modular_det_ne_zero)

theorem complement_covered (x : V) (hx : x ∉ Set.range colAt) :
    ∃ j : Fin 151, OriginalGauge.freeCoordinate j = x := by
  rcases colNum_or_free (variableNumber 48 x) with ⟨i,hi⟩ | ⟨j,hj⟩
  · exfalso
    apply hx
    refine ⟨i,?_⟩
    simp [colAt,hi]
  · refine ⟨j,?_⟩
    simp [OriginalGauge.freeCoordinate,hj]

/-- Exact reconstruction from strictly lower-degree values with the
original historical selection and zero gauge; no assumed minor or
assumed normalization occurs among the premises. -/
theorem original_degree_regenerated (z : Transverse → Int)
    (d : Degree) (hd : 2 ≤ d.val) :
    regenerate eqAt colAt (factorValue archivedRows z) d 0 =
      fun x => (factorValue archivedRows z d x : Rat) :=
  OriginalGauge.regenerated_of_pivot_complement eqAt colAt
    colAt_injective rational_det_ne_zero complement_covered z d hd

end Brent.Paper2.JetCertificate.OriginalPivot

#print axioms Brent.Paper2.JetCertificate.OriginalPivot.inverse_product
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.modular_det_ne_zero
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.original_degree_regenerated
