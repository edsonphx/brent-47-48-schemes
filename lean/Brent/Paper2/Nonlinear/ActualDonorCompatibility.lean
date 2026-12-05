import Brent.Paper2.Nonlinear.GraphReflection
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.DonorCompatibility

/-! The undeformed eight-slice baseline is not an additional source
hypothesis. The graph reflection shows that its four lower slices are
exactly the two donor pairs acted on by minus the inverse vertex J.
Consequently the entire complementary nonlinear donor is commutative. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualDonorCompatibility
open PhysicalSource
open GraphReflection (GraphOpen Epair EprimePair)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def extra (b : GraphBase K) : Fin 4 → M8 (K:=K) :=
  ![-D b.physical 1,b.A⁻¹ • D b.physical 0,
    -D b.physical 3,b.A⁻¹ • D b.physical 2]

def reflectedShift (p : Base K) (h : Fin 4) : M8 (K:=K) :=
  graded p h (fun x k => diag (Eprime x k))

theorem mix2_comp (a c : M2 (K:=K)) (t : Fin 4 → M8) (h : Fin 4) :
    mix2 a (fun j => mix2 c t j) h=mix2 (a*c) t h := by
  ext i j
  fin_cases h <;>
    simp [mix2,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,
      Fin.sum_univ_two,smul_eq_mul,Fin.ofNat] <;> ring

theorem mix2_one (t : Fin 4 → M8) (h : Fin 4) :
    mix2 (1 : M2) t h=t h := by
  ext i j
  fin_cases h <;>
    simp [mix2,Matrix.one_apply,Matrix.sum_apply,Matrix.smul_apply,
      Fin.sum_univ_two,smul_eq_mul,Fin.ofNat]

theorem J_eq (b : GraphBase K) :
    (gauge b).J=!![0,-b.A;1,0] := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Before the graph reflection, the vertex J cancels the upper
polynomial source H. Only the difference of the two graph rows remains. -/
theorem J_difference (b : GraphBase K) (ha : b.A≠0) (h : Fin 4) :
    mix2 (gauge b).J (fun k => R b.physical k+extra b k) h=
      OriginalTotal.shiftFromPhysical b.physical h-reflectedShift b.physical h := by
  rw [J_eq]
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [mix2,extra,R,D,graded,receiver,donor,diag,pair,PhysicalSource.flip,
      OriginalTotal.shiftFromPhysical,reflectedShift,Matrix.sum_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_two,Fin.ofNat] <;>
    field_simp [ha] <;> ring

theorem E_flip (p : Base K) (h j : Fin 4) : E (flip p) h j=E p h j := rfl
theorem Eprime_flip (p : Base K) (h j : Fin 4) :
    Eprime (flip p) h j=Eprime p h j := rfl

def Vpair (b : GraphBase K) (h : Fin 4) : M2 (K:=K) :=
  if h.val<2 then (gauge b).V else (gauge b).Vo

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The exact physical lift of all sixteen reflected graph equations. -/
theorem reflected_shift (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    mix2 (Vpair b h)
      (fun k => OriginalTotal.shiftFromPhysical b.physical k-
        reflectedShift b.physical k) h=
      OriginalTotal.shiftFromPhysical b.physical h := by
  ext i j
  have he0 := congrArg (fun M : Matrix (Fin 2) (Fin 4) K =>
    M 0 (Fin.ofNat 4 i.val)) (GraphReflection.actual_reflection b u 0)
  have he1 := congrArg (fun M : Matrix (Fin 2) (Fin 4) K =>
    M 1 (Fin.ofNat 4 i.val)) (GraphReflection.actual_reflection b u 0)
  have ho0 := congrArg (fun M : Matrix (Fin 2) (Fin 4) K =>
    M 0 (Fin.ofNat 4 i.val)) (GraphReflection.actual_reflection b u 1)
  have ho1 := congrArg (fun M : Matrix (Fin 2) (Fin 4) K =>
    M 1 (Fin.ofNat 4 i.val)) (GraphReflection.actual_reflection b u 1)
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [mix2,Vpair,OriginalTotal.shiftFromPhysical,reflectedShift,
      Epair,EprimePair,graded,diag,E_flip,Eprime_flip,Matrix.mul_apply,
      Matrix.sum_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.sum_univ_two,Fin.ofNat] at he0 he1 ho0 ho1 ⊢ <;>
    first | exact he0 | exact he1 | exact ho0 | exact ho1 | ring

theorem vertex_binding (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    mix2 (Vpair b h*(gauge b).J) (fun k => R b.physical k+extra b k) h=
      OriginalTotal.shiftFromPhysical b.physical h := by
  rw [← mix2_comp]
  simp_rw [J_difference b u.physical.A]
  exact reflected_shift b u h

/-- Actual graph-shift differences: no source identity is a hypothesis. -/
theorem shift_difference (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    shiftInPhysical b (gauge b) h-R b.physical h=extra b h := by
  let a := Vpair b h*(gauge b).J
  have ha : a.det≠0 := by
    dsimp [a,Vpair]
    split
    · exact u.evenFrame
    · exact u.oddFrame
  have hmix : mix2 (inv a) (OriginalTotal.shiftFromPhysical b.physical) h=
      R b.physical h+extra b h := by
    have hv : ∀ k : Fin 4, k.val/2=h.val/2 →
        mix2 a (fun l => R b.physical l+extra b l) k=
          OriginalTotal.shiftFromPhysical b.physical k := by
      intro k hk
      have hsame : Vpair b k=Vpair b h := by
        unfold Vpair
        have hk2 : (k.val<2)=(h.val<2) := by
          apply propext
          omega
        rw [hk2]
      rw [← vertex_binding b u k,hsame]
    calc
      _ = mix2 (inv a) (fun k => mix2 a
        (fun l => R b.physical l+extra b l) k) h := by
          change (∑ j : Fin 2, (inv a) (Fin.ofNat 2 h.val) j •
              OriginalTotal.shiftFromPhysical b.physical
                (Fin.ofNat 4 (2*(h.val/2)+j.val))) =
            ∑ j : Fin 2, (inv a) (Fin.ofNat 2 h.val) j •
              mix2 a (fun l => R b.physical l+extra b l)
                (Fin.ofNat 4 (2*(h.val/2)+j.val))
          apply Finset.sum_congr rfl
          intro j _
          have hidx : (Fin.ofNat 4 (2*(h.val/2)+j.val)).val/2=h.val/2 := by
            fin_cases h <;> fin_cases j <;> decide
          rw [hv _ hidx]
      _ = mix2 (inv a*a) (fun l => R b.physical l+extra b l) h :=
        mix2_comp _ _ _ _
      _ = _ := by rw [inv_left a ha,mix2_one]
  have hshift : shiftInPhysical b (gauge b) h=
      mix2 (inv a) (OriginalTotal.shiftFromPhysical b.physical) h := by
    unfold shiftInPhysical
    rw [cache_eq]
    dsimp [a,Vpair]
    split <;> rfl
  rw [hshift,hmix]
  abel

/-- The four additional normalized baseline matrices are explicitly
scalar multiples of the four already certified donor matrices. -/
theorem normShift_eq (s : Source K) (u : GraphOpen s.base) (h : Fin 4) :
    DonorCompatibility.normShift s h=
      extra s.base h*inv (D s.base.physical 1) := by
  unfold DonorCompatibility.normShift
  rw [shift_difference s.base u]

def baselineIndex (h : Fin 8) : Fin 4 := ![0,1,2,3,1,0,3,2] h
def baselineScale (b : GraphBase K) (h : Fin 8) : K :=
  ![1,1,1,1,-1,b.A⁻¹,-1,b.A⁻¹] h

theorem baseline_eq (s : Source K) (u : GraphOpen s.base) (h : Fin 8) :
    DonorCompatibility.baseline s h=
      baselineScale s.base h • DonorCompatibility.normD s (baselineIndex h) := by
  fin_cases h <;>
    simp [DonorCompatibility.baseline,baselineScale,baselineIndex,
      normShift_eq s u,extra,DonorCompatibility.normD,Matrix.neg_mul,
      Matrix.smul_mul,Fin.ofNat,neg_one_smul]

theorem actual_baseline_commutes (s : Source K) (u : GraphOpen s.base)
    (hδ : DonorAlgebra.delta s.base.physical≠0) (i j : Fin 8) :
    Commute (DonorCompatibility.baseline s i) (DonorCompatibility.baseline s j) := by
  rw [baseline_eq s u i,baseline_eq s u j]
  have hd := DonorAlgebra.physical_commutes s.base.physical u.physical hδ
    (baselineIndex i) (baselineIndex j)
  exact DonorCompatibility.commute_smul _ _ _
    (DonorCompatibility.commute_smul _ _ _ hd.symm).symm

/-- Complementary donor compatibility on the actual nonlinear domain.
Neither the undeformed baseline commutators nor a graph source identity
are assumed. Only explicit nonzero denominators are required. -/
theorem complementary_commute (s : Source K) (v : Input K)
    (u : GraphOpen s.base) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hS : (S s v).det≠0) (i j : Fin 8) :
    Commute (aggregate s v 1 i*inv (D s.base.physical 1))
      (aggregate s v 1 j*inv (D s.base.physical 1)) :=
  DonorCompatibility.complementary_commute s v hS
    (actual_baseline_commutes s u hδ) i j

end Brent.Paper2.Nonlinear.Receiving.ActualDonorCompatibility
