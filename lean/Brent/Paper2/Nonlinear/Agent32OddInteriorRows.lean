import Brent.Paper2.Nonlinear.Agent32OddInteriorAlgebra

/-! Agent32: exact contraction of the 104 point rows with the
448 coefficient columns. This uses the archived pointRow itself. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent32OddInterior
open CrossPolynomialOperator (block kron)
open CrossProjectorBinding (vec Even8)
open scoped BigOperators
variable {A : Type*} [CommRing A]

def pointMatrix (s : OddJetCoefficient.Sample A) :
    Matrix (Fin 104) (Fin 448) A := OddJetCoefficient.pointRow s

def rowWeight (s : OddJetCoefficient.Sample A) (i : Fin 104)
    (g ch : Fin 2) (e : Fin 16) : A :=
  if i.val<96 then
    let gr := i.val/48
    let ty := i.val/16%3
    let t := Fin.ofNat 16 i.val
    if g.val≠gr then 0
    else if ty=0 then
      if ch=0 then if t=e then s.qm else 0 else -(s.K g t e)
    else if ty=1 then
      if ch=0 then s.T g t e else 0
    else if ch=1 then s.Ts g t e else 0
  else
    let chart := (i.val-96)/4
    let power := Fin.ofNat 4 (i.val-96)
    if ch.val≠chart then 0
    else s.traceRows (Fin.ofNat 2 chart) power
      (Fin.ofNat 8 (4*g.val+e.val/4)) (Fin.ofNat 8 (4*g.val+e.val%4))

theorem point_column (s : OddJetCoefficient.Sample A) (i : Fin 104)
    (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    OddJetCoefficient.pointRow s i (column g ch k e)=
      rowWeight s i g ch e*OddJetCoefficient.mon s.c s.d ch.val k := by
  have hc : (column g ch k e).val/112%2=ch.val := by
    simpa [chartIndex,Fin.val_ofNat] using congrArg Fin.val (chart_column g ch k e)
  have hg : Fin.ofNat 2 ((column g ch k e).val/224)=g := grade_column g ch k e
  have hk : Fin.ofNat 7 ((column g ch k e).val/16)=k := mon_column g ch k e
  have he : Fin.ofNat 16 (column g ch k e).val=e := entry_column g ch k e
  simp only [OddJetCoefficient.pointRow,hc,hg,hk,he,rowWeight]
  split_ifs <;> simp_all <;> ring

def evalEntries (s : OddJetCoefficient.Sample A) (w : Fin 448 → A)
    (g ch : Fin 2) (e : Fin 16) : A :=
  ∑ k : Fin 7, OddJetCoefficient.mon s.c s.d ch.val k*w (column g ch k e)

theorem point_contraction (s : OddJetCoefficient.Sample A) (w : Fin 448 → A)
    (i : Fin 104) :
    (pointMatrix s).mulVec w i =
      ∑ g : Fin 2,∑ ch : Fin 2,∑ e : Fin 16,rowWeight s i g ch e*evalEntries s w g ch e := by
  change (∑ j : Fin 448,OddJetCoefficient.pointRow s i j*w j)=_
  calc
    _ = ∑ x : Fin 2 × Fin 2 × Fin 7 × Fin 16,
          OddJetCoefficient.pointRow s i (columnEquiv x)*w (columnEquiv x) :=
        (Equiv.sum_comp columnEquiv (fun j => OddJetCoefficient.pointRow s i j*w j)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ g : Fin 2,∑ ch : Fin 2,∑ k : Fin 7,∑ e : Fin 16,
        OddJetCoefficient.pointRow s i (column g ch k e)*w (column g ch k e))=_
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro ch _
      simp_rw [point_column]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [evalEntries,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

def evalSeven (s : OddJetCoefficient.Sample A)
    (B : Fin 2 → Fin 7 → B8 (A:=A)) (ch : Fin 2) : B8 (A:=A) :=
  ∑ k : Fin 7,OddJetCoefficient.mon s.c s.d ch.val k • B ch k

theorem eval_pack (s : OddJetCoefficient.Sample A) (B : Fin 2 → Fin 7 → B8 (A:=A))
    (g ch : Fin 2) (e : Fin 16) :
    evalEntries s (pack B) g ch e=vec (block (evalSeven s B ch) g) e := by
  simp [evalEntries,pack,evalSeven,vec,block,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem eval_pack_even (s : OddJetCoefficient.Sample A)
    (B : Fin 2 → Fin 7 → B8 (A:=A)) (h : ∀ ch k, Even8 (B ch k)) (ch : Fin 2) :
    Even8 (evalSeven s B ch) := by
  intro i j hij
  simp [evalSeven,Matrix.sum_apply,Matrix.smul_apply,h _ _ i j hij]

def action (s : OddJetCoefficient.Sample A) (P : Fin 2 → B8 (A:=A)) (i : Fin 104) : A :=
  ∑ g : Fin 2,∑ ch : Fin 2,∑ e : Fin 16,rowWeight s i g ch e*vec (block (P ch) g) e

theorem point_pack_action (s : OddJetCoefficient.Sample A)
    (B : Fin 2 → Fin 7 → B8 (A:=A)) (i : Fin 104) :
    (pointMatrix s).mulVec (pack B) i=action s (evalSeven s B) i := by
  rw [point_contraction]
  simp only [eval_pack,action]

def interiorIndex (g : Fin 2) (ty : Fin 3) (t : Fin 16) : Fin 104 :=
  ⟨48*g.val+16*ty.val+t.val,by
    have hg := g.isLt
    have ht := ty.isLt
    have he := t.isLt
    omega⟩

def traceIndex (ch : Fin 2) (p : Fin 4) : Fin 104 :=
  ⟨96+4*ch.val+p.val,by
    have hc := ch.isLt
    have hp := p.isLt
    omega⟩

set_option maxHeartbeats 0 in
theorem swap_action (s : OddJetCoefficient.Sample A) (P : Fin 2 → B8 (A:=A))
    (g : Fin 2) (t : Fin 16) :
    action s P (interiorIndex g 0 t)=
      (s.qm • vec (block (P 0) g)-(s.K g).mulVec (vec (block (P 1) g))) t := by
  fin_cases g <;> fin_cases t <;>
    simp [action,rowWeight,interiorIndex,Fin.sum_univ_succ,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 0 in
theorem central_action_left (s : OddJetCoefficient.Sample A) (P : Fin 2 → B8 (A:=A))
    (g : Fin 2) (t : Fin 16) :
    action s P (interiorIndex g 1 t)=
      ((s.T g).mulVec (vec (block (P 0) g))) t := by
  fin_cases g <;> fin_cases t <;>
    simp [action,rowWeight,interiorIndex,Fin.sum_univ_succ,Matrix.mulVec,dotProduct]

set_option maxHeartbeats 0 in
theorem central_action_right (s : OddJetCoefficient.Sample A) (P : Fin 2 → B8 (A:=A))
    (g : Fin 2) (t : Fin 16) :
    action s P (interiorIndex g 2 t)=
      ((s.Ts g).mulVec (vec (block (P 1) g))) t := by
  fin_cases g <;> fin_cases t <;>
    simp [action,rowWeight,interiorIndex,Fin.sum_univ_succ,Matrix.mulVec,dotProduct]

set_option maxHeartbeats 0 in
theorem trace_action (s : OddJetCoefficient.Sample A) (P : Fin 2 → B8 (A:=A))
    (ch : Fin 2) (p : Fin 4) :
    action s P (traceIndex ch p)=
      ∑ g : Fin 2,∑ e : Fin 16,
        vec (block (s.traceRows ch p) g) e*vec (block (P ch) g) e := by
  fin_cases ch <;> fin_cases p <;>
    simp [action,rowWeight,traceIndex,Fin.sum_univ_succ,vec,block]

/-- All 104 rows, with no finite-point evaluation used to infer
generic vanishing. -/
theorem all_point_rows (s : OddJetCoefficient.Sample A)
    (B : Fin 2 → Fin 7 → B8 (A:=A))
    (hSwap : ∀ g : Fin 2, s.qm • vec (block (evalSeven s B 0) g)-
      (s.K g).mulVec (vec (block (evalSeven s B 1) g))=0)
    (hL : ∀ g : Fin 2, (s.T g).mulVec (vec (block (evalSeven s B 0) g))=0)
    (hR : ∀ g : Fin 2, (s.Ts g).mulVec (vec (block (evalSeven s B 1) g))=0)
    (hTr : ∀ ch : Fin 2,∀ p : Fin 4,
      ∑ g : Fin 2,∑ e : Fin 16,
        vec (block (s.traceRows ch p) g) e*vec (block (evalSeven s B ch) g) e=0) :
    (pointMatrix s).mulVec (pack B)=0 := by
  funext i
  rw [point_pack_action]
  by_cases hi : i.val<96
  · let g : Fin 2 := Fin.ofNat 2 (i.val/48)
    let ty : Fin 3 := Fin.ofNat 3 (i.val/16)
    let t : Fin 16 := Fin.ofNat 16 i.val
    have he : interiorIndex g ty t=i := by
      apply Fin.ext
      simp [interiorIndex,g,ty,t,Fin.val_ofNat]
      omega
    have hty : ty=0 ∨ ty=1 ∨ ty=2 := by
      fin_cases ty <;> simp
    have hrow : action s (evalSeven s B) (interiorIndex g ty t)=0 := by
      rcases hty with h | h | h
      · rw [h,swap_action]
        exact congrFun (hSwap g) t
      · rw [h,central_action_left]
        exact congrFun (hL g) t
      · rw [h,central_action_right]
        exact congrFun (hR g) t
    change action s (evalSeven s B) i=0
    exact (congrArg (action s (evalSeven s B)) he.symm).trans hrow
  · let ch : Fin 2 := Fin.ofNat 2 ((i.val-96)/4)
    let p : Fin 4 := Fin.ofNat 4 (i.val-96)
    have he : traceIndex ch p=i := by
      apply Fin.ext
      have hlt := i.isLt
      simp [traceIndex,ch,p,Fin.val_ofNat]
      omega
    have hrow : action s (evalSeven s B) (traceIndex ch p)=0 :=
      (trace_action s (evalSeven s B) ch p).trans (hTr ch p)
    change action s (evalSeven s B) i=0
    exact (congrArg (action s (evalSeven s B)) he.symm).trans hrow

/-- Ruling and first-jet interior rows are literally the same
polynomial operator; their different terminal rows are external
to this module. -/
theorem ruling_point_eq (s : OddJetCoefficient.Sample A) (i : Fin 104) (j : Fin 448) :
    OddRulingCoefficient.pointRow (asRulingSample s) i j =
      OddJetCoefficient.pointRow s i j := by
  have hpow : Fin.ofNat 4 ((i.val-96)%4)=Fin.ofNat 4 (i.val-96) := by
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_mod]
  have hg : (Fin.ofNat 2 (j.val/224) : Fin 2).val=j.val/224 := by
    have hj := j.isLt
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show j.val/224<2 by omega)]
  have he (e : Fin 16) : Fin.ofNat 8 (4*(Fin.ofNat 2 (j.val/224)).val+e.val/4)=
      Fin.ofNat 8 (4*(j.val/224)+e.val/4) := by rw [hg]
  have he' (e : Fin 16) : Fin.ofNat 8 (4*(Fin.ofNat 2 (j.val/224)).val+e.val%4)=
      Fin.ofNat 8 (4*(j.val/224)+e.val%4) := by rw [hg]
  simp only [OddRulingCoefficient.pointRow,OddJetCoefficient.pointRow,asRulingSample,hpow,hg]

end Brent.Paper2.Nonlinear.Receiving.Agent32OddInterior
