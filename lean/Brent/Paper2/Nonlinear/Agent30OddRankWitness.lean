import Brent.Paper2.Nonlinear.Agent30OddRankPolynomial

/-! All 1504 archived rows are evaluations of the 296 polynomial
row templates. Boundary rows use their own quadratic relation, and
constant rows use the auxiliary relation c=0 solely to fit the
common polynomial-kernel transfer interface. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankWitness
open scoped BigOperators
open MvPolynomial Agent30OddRankPolynomial
open CrossPolynomialOperator (Ref M H J q block kron)
open Receiving.Agent29FinalBoundary
open Receiving.Agent29FinalBoundaryTransfer (line0 line1 witness_line)
open OddRuling (F)
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def ofWitness (a : OddRuling.Ref) : Ref F :=
  ⟨a.r,a.u,a.j0,a.j1,a.s,a.b⟩

def witness : Data F :=
  ⟨ofWitness OddRuling.leftRef,ofWitness OddRuling.rightRef,
    OddRuling.Om,OddRuling.p,OddRuling.ell,OddRuling.mu,
    OddRuling.el,OddRuling.em,line0 OddRuling.em,line1 OddRuling.el OddRuling.em,
    q1 witnessValue/q2 witnessValue,q0 witnessValue/q2 witnessValue⟩

theorem cache_eq {n : Nat} (A : OddRuling.M n) : OddRuling.cache A=A := by
  ext i j
  simp [OddRuling.cache,Array.getD,Fin.isLt]

theorem sample_binding (i : Fin 12) :
    sample witness (OddRuling.points i).1 (OddRuling.points i).2 =
      (OddRulingCoefficient.witness).sample i := by
  simp [sample,witness,ofWitness,OddRulingCoefficient.witness,
    OddRulingCoefficient.witnessSample,OddRuling.sample,cache_eq,
    H,J,q,comm,OddRuling.comm,block,OddRuling.block,kron,OddRuling.kron]

theorem cubic_binding (c d : F) :
    CrossPolynomialOperator.cubic (⟨witness.left,witness.right,0,0⟩ :
      CrossPolynomialOperator.Data F) c d=RankWitnessCubic.Odd.cubic c d := rfl

theorem ruling_binding (b : Bool) (i : Fin 32) (j : Fin 448) :
    rulingRow witness b i j=OddRulingCoefficient.rulingRow
      OddRulingCoefficient.witness b i j := by
  have hg : i.val/16<2 := by omega
  simp [rulingRow,OddRulingCoefficient.rulingRow,rulingM,witness,
    OddRulingCoefficient.witness,ofWitness,block,OddRuling.block,
    Fin.val_ofNat,Nat.mod_eq_of_lt hg,Matrix.smul_apply,smul_eq_mul]

def rowIndex (i : Fin 1504) : Fin 296 :=
  if i.val<1248 then Fin.ofNat 296 (i.val%104)
  else if i.val<1376 then Fin.ofNat 296 (104+(i.val-1248)%64)
  else if i.val<1440 then Fin.ofNat 296 (168+i.val-1376)
  else if i.val<1472 then Fin.ofNat 296 (232+i.val-1440)
  else Fin.ofNat 296 (264+i.val-1472)

def coordinates (i : Fin 1504) : F × F :=
  if i.val<1248 then OddRuling.points (Fin.ofNat 12 (i.val/104))
  else if i.val<1376 then OddRuling.boundaryPoints (Fin.ofNat 2 ((i.val-1248)/64))
  else (0,0)

def point (i : Fin 1504) : Fin 2 → F :=
  ![(coordinates i).1,(coordinates i).2]

theorem boundary_coordinate (t : Fin 2) :
    witness.d0+witness.d1*(OddRuling.boundaryPoints t).1=
      (OddRuling.boundaryPoints t).2 := witness_line t

theorem boundary_equation (t : Fin 2) :
    (OddRuling.boundaryPoints t).1^2+witness.bs*(OddRuling.boundaryPoints t).1+
      witness.bt=0 := by
  fin_cases t <;> decide

theorem witness_row (i : Fin 1504) (j : Fin 448) :
    row witness (coordinates i).1 (coordinates i).2 (rowIndex i) j=
      OddRulingCoefficient.operator OddRulingCoefficient.witness i j := by
  have hi := i.isLt
  unfold rowIndex coordinates
  by_cases h : i.val<1248
  · rw [if_pos h,if_pos h]
    have hm : i.val%104<104 := Nat.mod_lt _ (by decide)
    have he : i.val%104<296 := by omega
    simp only [row,OddRulingCoefficient.operator,h,if_true,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hm]
    rw [sample_binding]
    congr 1
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_mod]
  · rw [if_neg h,if_neg h]
    by_cases hb : i.val<1376
    · rw [if_pos hb,if_pos hb]
      have hm : (i.val-1248)%64<64 := Nat.mod_lt _ (by decide)
      have he : 104+(i.val-1248)%64<296 := by omega
      have h0 : ¬104+(i.val-1248)%64<104 := by omega
      have h1 : 104+(i.val-1248)%64<168 := by omega
      simp only [row,OddRulingCoefficient.operator,h,hb,if_false,if_true,
        Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1]
      rw [boundary_coordinate]
      have hidx : 104+(i.val-1248)%64-104=(i.val-1248)%64 := by omega
      rw [hidx]
      congr 1
      apply Fin.ext
      simp [Fin.val_ofNat,Nat.mod_mod]
    · rw [if_neg hb,if_neg hb]
      by_cases hn : i.val<1440
      · rw [if_pos hn]
        have he : 168+i.val-1376<296 := by omega
        have h0 : ¬168+i.val-1376<104 := by omega
        have h1 : ¬168+i.val-1376<168 := by omega
        have h2 : 168+i.val-1376<232 := by omega
        simp only [row,OddRulingCoefficient.operator,h,hb,hn,if_false,if_true,
          Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2]
        have hidx : 168+i.val-1376-168=i.val-1376 := by omega
        rw [hidx]
        rfl
      · rw [if_neg hn]
        by_cases hr : i.val<1472
        · rw [if_pos hr]
          have he : 232+i.val-1440<296 := by omega
          have h0 : ¬232+i.val-1440<104 := by omega
          have h1 : ¬232+i.val-1440<168 := by omega
          have h2 : ¬232+i.val-1440<232 := by omega
          have h3 : 232+i.val-1440<264 := by omega
          simp only [row,OddRulingCoefficient.operator,h,hb,hn,hr,
            if_false,if_true,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2,h3]
          have hidx : 232+i.val-1440-232=i.val-1440 := by omega
          rw [hidx,ruling_binding]
        · rw [if_neg hr]
          have he : 264+i.val-1472<296 := by omega
          have h0 : ¬264+i.val-1472<104 := by omega
          have h1 : ¬264+i.val-1472<168 := by omega
          have h2 : ¬264+i.val-1472<232 := by omega
          have h3 : ¬264+i.val-1472<264 := by omega
          simp only [row,OddRulingCoefficient.operator,h,hb,hn,hr,
            if_false,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2,h3]
          have hidx : 264+i.val-1472-264=i.val-1472 := by omega
          rw [hidx,ruling_binding]

theorem witness_equation (i : Fin 1504) :
    equation witness (coordinates i).1 (coordinates i).2 (rowIndex i)=0 := by
  have hi := i.isLt
  unfold rowIndex coordinates
  by_cases h : i.val<1248
  · rw [if_pos h,if_pos h]
    have hm : i.val%104<104 := Nat.mod_lt _ (by decide)
    have he : i.val%104<296 := by omega
    simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,hm,if_true,cubic_binding]
    exact (RankWitnessCubic.Odd.all_points (Fin.ofNat 12 (i.val/104))).1
  · rw [if_neg h,if_neg h]
    by_cases hb : i.val<1376
    · rw [if_pos hb,if_pos hb]
      have hm : (i.val-1248)%64<64 := Nat.mod_lt _ (by decide)
      have he : 104+(i.val-1248)%64<296 := by omega
      have h0 : ¬104+(i.val-1248)%64<104 := by omega
      have h1 : 104+(i.val-1248)%64<168 := by omega
      simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,if_false,if_true]
      exact boundary_equation (Fin.ofNat 2 ((i.val-1248)/64))
    · rw [if_neg hb,if_neg hb]
      by_cases hn : i.val<1440
      · rw [if_pos hn]
        have he : 168+i.val-1376<296 := by omega
        have h0 : ¬168+i.val-1376<104 := by omega
        have h1 : ¬168+i.val-1376<168 := by omega
        simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,if_false]
      · rw [if_neg hn]
        by_cases hr : i.val<1472
        · rw [if_pos hr]
          have he : 232+i.val-1440<296 := by omega
          have h0 : ¬232+i.val-1440<104 := by omega
          have h1 : ¬232+i.val-1440<168 := by omega
          simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,if_false]
        · rw [if_neg hr]
          have he : 264+i.val-1472<296 := by omega
          have h0 : ¬264+i.val-1472<104 := by omega
          have h1 : ¬264+i.val-1472<168 := by omega
          simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,if_false]

theorem cubic_nonzero : RankWitnessCubic.Odd.cubic 1 0=906 := by decide
theorem boundary_constant : witness.bt=733 := by decide

theorem equation_nonzero {R : Type*} [CommRing R] (f : R →+* F)
    (a : Data R) (ha : a.map f=witness) (i : Fin 296) :
    MvPolynomial.map f (polyEquation a i)≠0 := by
  intro hz
  by_cases h : i.val<104
  · have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_equation,ha,map_zero] at he
    have hbad : (906 : F)=0 := by
      simpa [equation,h,cubic_binding,cubic_nonzero] using he
    exact (by decide : (906 : F)≠0) hbad
  · by_cases hb : i.val<168
    · have he := congrArg (eval (![0,0] : Fin 2 → F)) hz
      rw [eval_equation,ha,map_zero] at he
      have hbad : (733 : F)=0 := by
        simpa [equation,h,hb,boundary_constant] using he
      exact (by decide : (733 : F)≠0) hbad
    · have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
      rw [eval_equation,ha,map_zero] at he
      simp [equation,h,hb] at he

/-- The residue evaluations imply full coefficient rank, without
lifting any individual cubic or boundary point to characteristic zero. -/
theorem kernel {R K : Type*} [CommRing R] [Field K]
    (f : R →+* F) (e : R →+* K) (he : Function.Injective e)
    (a : Data R) (ha : a.map f=witness) (v : Fin 448 → K)
    (hv : ∀ i, MvPolynomial.map e (polyEquation a i) ∣
      ∑ j : Fin 448,v j • MvPolynomial.map e (polyRow a i j)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations f e he (polyRow a)
    (polyEquation a) (equation_nonzero f a ha) rowIndex point _ _ v hv
  · intro i
    change eval ![(coordinates i).1,(coordinates i).2]
      (MvPolynomial.map f (polyEquation a (rowIndex i)))=0
    rw [eval_equation,ha,witness_equation]
  · intro w hw
    apply OddRuling.kernel_zero w
    funext i
    have h := hw i
    change (∑ j : Fin 448,eval ![(coordinates i).1,(coordinates i).2]
      (MvPolynomial.map f (polyRow a (rowIndex i) j))*w j)=0 at h
    simp only [eval_row,ha,witness_row,OddRulingCoefficient.witness_operator] at h
    exact h

end
end Brent.Paper2.Nonlinear.Agent30OddRankWitness
