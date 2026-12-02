import Brent.Paper2.Nonlinear.RegularAt
import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regularity of the original physical coefficient formulas.
The two polynomial matrices are checked once at arbitrary regular
coordinates. Parity changes and reflected entries reuse these proofs,
instead of expanding the same formulas at every moving matrix entry. -/
namespace Brent.Paper2.Nonlinear.PhysicalCoefficientRegularity
open PhysicalSource RegularAt

variable {R F : Type*} [CommRing R] [Field F]
variable (C : Context R F)

/-- The six original physical coordinates have the stated residues. -/
structure BaseAt (b : Base F) (b₀ : Base Rat) : Prop where
  A : At C b.A b₀.A
  T : At C b.T b₀.T
  s : At C b.s b₀.s
  r : At C b.r b₀.r
  z : At C b.z b₀.z
  w : At C b.w b₀.w

variable {C} {b : Base F} {b₀ : Base Rat}

theorem BaseAt.flip (hb : BaseAt C b b₀) :
    BaseAt C (PhysicalSource.flip b) (PhysicalSource.flip b₀) :=
  ⟨hb.A,hb.T,RegularAt.neg C hb.s,RegularAt.neg C hb.r,hb.z,hb.w⟩

theorem BaseAt.flipT (hb : BaseAt C b b₀) :
    BaseAt C (PhysicalSource.flipT b) (PhysicalSource.flipT b₀) :=
  ⟨hb.A,RegularAt.neg C hb.T,hb.s,hb.r,hb.z,hb.w⟩

local macro "regular_coefficient" : tactic =>
  `(tactic| ((repeat' first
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
    | apply RegularAt.div
    | apply RegularAt.inv
    | apply mul_ne_zero
    | apply pow_ne_zero
    | apply neg_ne_zero.mpr); all_goals try norm_num))

theorem sourceDen_regular (hb : BaseAt C b b₀) :
    At C (sourceDen b) (sourceDen b₀) := by
  obtain ⟨hA,hT,hs,hr,hz,hw⟩ := hb
  unfold sourceDen k
  regular_coefficient

theorem H0_regular (hb : BaseAt C b b₀) : MatAt C (H0 b) (H0 b₀) := by
  obtain ⟨hA,hT,hs,hr,hz,hw⟩ := hb
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [H0,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.head_cons,Matrix.head_fin_const,Fin.reduceFinMk] <;>
    regular_coefficient

theorem H1_regular (hb : BaseAt C b b₀) : MatAt C (H1 b) (H1 b₀) := by
  obtain ⟨hA,hT,hs,hr,hz,hw⟩ := hb
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [H1,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.head_cons,Matrix.head_fin_const,Fin.reduceFinMk] <;>
    regular_coefficient

theorem oddSign_regular (i j : Fin 4) :
    At C (oddSign (K:=F) i j) (oddSign (K:=Rat) i j) := by
  by_cases hi : i.val<3 <;> by_cases hj : j=3 <;>
    simp only [oddSign,hi,hj,if_true,if_false] <;> regular_coefficient

theorem columnSign_regular (j : Fin 4) :
    At C (columnSign (K:=F) j) (columnSign (K:=Rat) j) := by
  by_cases hj : j.val<2 <;>
    simp only [columnSign,hj,if_true,if_false] <;> regular_coefficient

theorem Hpoly_regular (hb : BaseAt C b b₀) (h : Fin 4) :
    MatAt C (Hpoly b h) (Hpoly b₀ h) := by
  intro i j
  by_cases hzero : h=0
  · simpa only [Hpoly,hzero,if_true] using H0_regular hb i j
  by_cases hone : h=1
  · simpa only [Hpoly,hzero,hone,if_false,if_true] using H1_regular hb i j
  have hs := RegularAt.mul C (oddSign_regular (C:=C) i j)
    (columnSign_regular (C:=C) j)
  by_cases htwo : h=2
  · simpa only [Hpoly,hzero,hone,htwo,if_false,if_true] using
      RegularAt.mul C hs (H0_regular hb.flipT i j)
  · simpa only [Hpoly,hzero,hone,htwo,if_false] using
      RegularAt.mul C hs (H1_regular hb.flipT i j)

theorem H_regular (hb : BaseAt C b b₀) (u : UnitOpen b₀) (h : Fin 4) :
    MatAt C (H b h) (H b₀ h) :=
  fun i j => RegularAt.div C (Hpoly_regular hb h i j)
    (sourceDen_regular hb) (sourceDen_ne_zero b₀ u)

theorem Eraw_regular (hb : BaseAt C b b₀) (u : UnitOpen b₀) :
    MatAt C (Eraw b) (Eraw b₀) := by
  obtain ⟨hA,hT,hs,hr,hz,hw⟩ := hb
  obtain ⟨hA₀,hT₀,hA1₀,hk₀,hsr₀,hsr1₀,hz₀,hz1₀,hz2₀,hw₀,hwz₀,hG₀⟩ := u
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Eraw,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.head_cons,Matrix.head_fin_const,Fin.reduceFinMk] <;>
    regular_coefficient

theorem E_regular (hb : BaseAt C b b₀) (u : UnitOpen b₀) (h j : Fin 4) :
    At C (E b h j) (E b₀ h j) := by
  have he := Eraw_regular hb u h j
  by_cases hh : h.val<2
  · simpa only [E,hh,if_true] using RegularAt.mul C he (RegularAt.one C)
  · simpa only [E,hh,if_false] using
      RegularAt.mul C he (columnSign_regular (C:=C) j)

theorem reflectScale_regular (hb : BaseAt C b b₀) (u : UnitOpen b₀) (j : Fin 4) :
    At C (reflectScale b j) (reflectScale b₀ j) := by
  obtain ⟨hA,hT,hs,hr,hz,hw⟩ := hb
  obtain ⟨hA₀,hT₀,hA1₀,hk₀,hsr₀,hsr1₀,hz₀,hz1₀,hz2₀,hw₀,hwz₀,hG₀⟩ := u
  fin_cases j <;>
    simp only [reflectScale,k,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.head_cons,Matrix.head_fin_const,Fin.reduceFinMk] <;>
    regular_coefficient

theorem Eprime_regular (hb : BaseAt C b b₀) (u : UnitOpen b₀) (h j : Fin 4) :
    At C (Eprime b h j) (Eprime b₀ h j) := by
  have hz := RegularAt.div C (RegularAt.add C hb.z (RegularAt.nat C 2)) hb.z u.z
  have hs := reflectScale_regular hb u j
  have he := Eraw_regular hb u (pair h) (pair j)
  have hm : At C
      (if h.val%2=0 then -b.A*Eraw b (pair h) (pair j) else Eraw b (pair h) (pair j))
      (if h.val%2=0 then -b₀.A*Eraw b₀ (pair h) (pair j) else Eraw b₀ (pair h) (pair j)) := by
    by_cases hh : h.val%2=0
    · simpa only [hh,if_true] using RegularAt.mul C (RegularAt.neg C hb.A) he
    · simpa only [hh,if_false] using he
  have hsign : At C (if h.val<2 then (1 : F) else -1)
      (if h.val<2 then (1 : Rat) else -1) := by
    by_cases hh : h.val<2 <;> simp only [hh,if_true,if_false] <;> regular_coefficient
  exact RegularAt.mul C (RegularAt.mul C (RegularAt.mul C hz hs) hm) hsign

end Brent.Paper2.Nonlinear.PhysicalCoefficientRegularity
