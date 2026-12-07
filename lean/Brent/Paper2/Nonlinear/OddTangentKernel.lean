import Brent.Paper2.Nonlinear.OddRankAlternative

/-! The original selected odd rows determine the one coordinate used
by the tangent functional. Reuse the supplied inverse of the original
coordinate-augmented minor; only one packed inverse entry is evaluated. -/
namespace Brent.Paper2.Nonlinear.OddTangentKernel

open scoped BigOperators
open OddRuling
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide +kernel⟩

theorem inverse_entry :
    AlternativeWitness.leftInverse (16 : Fin 448) 447=(586 : F) := by
  decide +kernel

/-- The first 447 original selected rows leave exactly the last
inverse column, normalized by the unchanged coordinate row. -/
theorem selected_sixteen (v : Fin 448 → F)
    (hrows : ∀ i : Fin 448,i.val<447 → minor.mulVec v i=0) :
    v 16=586*v 0 := by
  let M := OddRankAlternative.minor
  let B := AlternativeWitness.leftInverse
  have hBM : B*M=1 := by
    dsimp only [B,M]
    rw [OddRankAlternative.minor_eq_alternative,
      AlternativeWitness.minor_eq_table]
    exact AlternativeWitness.left_inverse_mul
  have himage (i : Fin 448) :
      M.mulVec v i=if i=447 then v 0 else 0 := by
    by_cases hi : i.val<447
    · have hne : i≠447 := by
        intro he
        subst i
        norm_num at hi
      rw [if_neg hne]
      change (∑ j : Fin 448,OddRankAlternative.minor i j*v j)=0
      simpa only [OddRankAlternative.minor,OddRankWitness.cache_eq,
        hi,if_true] using hrows i hi
    · have he : i=447 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [if_pos rfl]
      change (∑ j : Fin 448,OddRankAlternative.minor 447 j*v j)=v 0
      simp only [OddRankAlternative.minor,OddRankWitness.cache_eq,
        show ¬(447 : Fin 448).val<447 by decide,if_false]
      rw [Finset.sum_eq_single (0 : Fin 448)]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
  have hrecover : B.mulVec (M.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,hBM,Matrix.one_mulVec]
  have hentry : B.mulVec (M.mulVec v) 16=B 16 447*v 0 := by
    change (∑ j : Fin 448,B 16 j*(M.mulVec v j))=_
    rw [Finset.sum_eq_single (447 : Fin 448)]
    · rw [himage]
      simp
    · intro j _ hj
      rw [himage,if_neg hj,mul_zero]
    · simp
  calc
    v 16 = B.mulVec (M.mulVec v) 16 := (congrFun hrecover 16).symm
    _ = B 16 447*v 0 := hentry
    _ = 586*v 0 := by rw [show B 16 447=586 from inverse_entry]

/-- The original tangent functional eliminates the remaining selected
kernel direction. No complete retained-row/null-vector replay is used. -/
theorem selected_tangent_kernel (v : Fin 448 → F)
    (hrows : ∀ i : Fin 448,i.val<447 → minor.mulVec v i=0)
    (ht : (257 : F)*v 0-906*v 16=0) : v=0 := by
  have h16 := selected_sixteen v hrows
  have hn : (257 : F)-906*586≠0 := by decide +kernel
  have hz : ((257 : F)-906*586)*v 0=0 := by
    calc
      _ = 257*v 0-906*v 16 := by rw [h16]; ring
      _ = 0 := ht
  have h0 : v 0=0 := (mul_eq_zero.mp hz).resolve_left hn
  apply Closure.mulVec_zero_of_unit_det OddRankAlternative.minor
    (Ne.isUnit OddRankAlternative.minor_nonzero) v
  funext i
  change (∑ j : Fin 448,OddRankAlternative.minor i j*v j)=0
  by_cases hi : i.val<447
  · simpa only [OddRankAlternative.minor,OddRankWitness.cache_eq,
      hi,if_true] using hrows i hi
  · simp only [OddRankAlternative.minor,OddRankWitness.cache_eq,hi,if_false]
    rw [Finset.sum_eq_single (0 : Fin 448)]
    · simp [h0]
    · intro j _ hj
      simp [hj]
    · simp

end
end Brent.Paper2.Nonlinear.OddTangentKernel
