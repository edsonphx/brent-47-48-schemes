import Brent.Paper2.Nonlinear.Agent31GraphRankBoundary
import Brent.Paper2.Nonlinear.Agent30OddRankPolynomial

/-! Graph-only odd derivative coefficient operator: 328 polynomial
row templates, evaluated at the 1536 archived rows. The last 64
rows are the physical diagonal condition, NOT the final generic
quadratic-axis relation of the separate 1013 certificate. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankOddOperator
open scoped BigOperators
open MvPolynomial
open CrossPolynomialOperator (Ref M H J q block kron)
open Agent30OddRankPolynomial (comm)
open CrossRuling (F)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

structure Data (R : Type*) where
  source : Agent30OddRankPolynomial.Data R
  diagonalC : R
  diagonalD : R

def Data.map (f : R →+* S) (a : Data R) : Data S :=
  ⟨a.source.map f,f a.diagonalC,f a.diagonalD⟩

theorem map_map (f : R →+* S) (h : S →+* T) (a : Data R) :
    (a.map f).map h=a.map (h.comp f) := by
  cases a
  rfl

def sample (a : Data R) (c d : R) : OddJetCoefficient.Sample R :=
  let j := J a.source.left c
  let js := J a.source.right d
  let A := H a.source.right d*j
  let B := H a.source.left c*js
  ⟨fun g => kron (block A g) 1,
    fun g => comm (block A g)*kron 1 (block j g).transpose,
    fun g => comm (block B g)*kron 1 (block js g).transpose,
    fun ch n => (if ch=0 then j*A^n.val else js*B^n.val).transpose,
    q a.source.right d,c,d⟩

def row (a : Data R) (c d : R) (i : Fin 328) (j : Fin 448) : R :=
  if i.val<104 then
    OddJetCoefficient.pointRow (sample a c d) (Fin.ofNat 104 i.val) j
  else if i.val<168 then
    OddJetCoefficient.evalRow c (a.source.d0+a.source.d1*c)
      (Fin.ofNat 64 (i.val-104)) j false
  else if i.val<232 then
    OddJetCoefficient.evalRow a.source.em (-a.source.el)
      (Fin.ofNat 64 (i.val-168)) j true
  else if i.val<264 then
    Agent30OddRankPolynomial.rulingRow a.source false (Fin.ofNat 32 (i.val-232)) j
  else OddJetCoefficient.evalRow a.diagonalC a.diagonalD
    (Fin.ofNat 64 (i.val-264)) j false

def equation (a : Data R) (c d : R) (i : Fin 328) : R :=
  if i.val<104 then
    CrossPolynomialOperator.cubic (⟨a.source.left,a.source.right,0,0⟩ :
      CrossPolynomialOperator.Data R) c d
  else if i.val<168 then c^2+a.source.bs*c+a.source.bt
  else c

private theorem matrix_one_map (f : R →+* S) {n : Nat} :
    (1 : M R n).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]

theorem sample_map (f : R →+* S) (a : Data R) (c d : R) :
    OddJetCoefficient.mapSample f (sample a c d)=sample (a.map f) (f c) (f d) := by
  simp [OddJetCoefficient.mapSample,sample,Data.map,Agent30OddRankPolynomial.Data.map,
    Matrix.map_mul,Matrix.map_pow,Matrix.map_transpose,matrix_one_map,apply_ite]

theorem row_map (f : R →+* S) (a : Data R) (c d : R) (i : Fin 328) (j : Fin 448) :
    f (row a c d i j)=row (a.map f) (f c) (f d) i j := by
  simp [row,apply_ite,OddJetCoefficient.map_pointRow,sample_map,
    OddJetCoefficient.map_evalRow,Agent30OddRankPolynomial.rulingRow_map,
    Data.map,Agent30OddRankPolynomial.Data.map]

theorem equation_map (f : R →+* S) (a : Data R) (c d : R) (i : Fin 328) :
    f (equation a c d i)=equation (a.map f) (f c) (f d) i := by
  simp [equation,apply_ite,CrossPolynomialOperator.cubic_map,
    CrossPolynomialOperator.Data.map,Data.map,Agent30OddRankPolynomial.Data.map]

def polyRow (a : Data R) (i : Fin 328) (j : Fin 448) : MvPolynomial (Fin 2) R :=
  row (a.map C) (X 0) (X 1) i j

def polyEquation (a : Data R) (i : Fin 328) : MvPolynomial (Fin 2) R :=
  equation (a.map C) (X 0) (X 1) i

theorem eval_row (f : R →+* S) (a : Data R) (c d : S)
    (i : Fin 328) (j : Fin 448) :
    eval ![c,d] (MvPolynomial.map f (polyRow a i j))=row (a.map f) c d i j := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyRow a i j)=_
  rw [polyRow,row_map,map_map]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

theorem eval_equation (f : R →+* S) (a : Data R) (c d : S) (i : Fin 328) :
    eval ![c,d] (MvPolynomial.map f (polyEquation a i))=equation (a.map f) c d i := by
  rw [eval_map]
  change eval₂Hom f ![c,d] (polyEquation a i)=_
  rw [polyEquation,equation_map,map_map]
  have hf : (eval₂Hom f (![c,d] : Fin 2 → S)).comp C=f := by
    ext x
    exact eval₂Hom_C f _ x
  rw [hf]
  simp

theorem map_polyRow (f : R →+* S) (a : Data R) (i : Fin 328) (j : Fin 448) :
    MvPolynomial.map f (polyRow a i j)=polyRow (a.map f) i j := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyRow,row_map,map_map,hf,←map_map]
  simp [polyRow]

theorem map_polyEquation (f : R →+* S) (a : Data R) (i : Fin 328) :
    MvPolynomial.map f (polyEquation a i)=polyEquation (a.map f) i := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyEquation,equation_map,map_map,hf,←map_map]
  simp [polyEquation]

open Agent31GraphRankBoundary (witnessBs witnessBt)

def witness (o : Fin 2) : Data F :=
  let a := CrossPolynomialOperator.witness o
  ⟨⟨a.left,a.right,CrossRuling.Om,CrossRuling.p,CrossRuling.ell o,
    CrossRuling.mu o,OddJet.el o,OddJet.em o,-1/OddJet.em o,
    -OddJet.el o/OddJet.em o,witnessBs o,witnessBt o⟩,
    a.diagonalC,a.diagonalD⟩

theorem sample_binding (o : Fin 2) (i : Fin 12) :
    sample (witness o)
      (CrossRuling.points o (Fin.castLE (by decide : 12≤20) i)).1
      (CrossRuling.points o (Fin.castLE (by decide : 12≤20) i)).2 =
      OddJetCoefficient.witnessSample (OddJet.sample o i) := by
  simp [sample,witness,CrossPolynomialOperator.witness,
    CrossPolynomialOperator.ofWitness,OddJetCoefficient.witnessSample,
    OddJet.sample,CrossPolynomialOperator.cache_eq,H,J,q,comm,
    OddJet.comm,block,CrossRuling.block,kron,CrossRuling.kron]

theorem ruling_binding (o : Fin 2) (i : Fin 32) (j : Fin 448) :
    Agent30OddRankPolynomial.rulingRow (witness o).source false i j=
      OddJet.rulingRow o i j := by
  have hg : i.val/16<2 := by omega
  simp [Agent30OddRankPolynomial.rulingRow,Agent30OddRankPolynomial.rulingM,
    OddJet.rulingRow,witness,CrossPolynomialOperator.witness,
    CrossPolynomialOperator.ofWitness,block,CrossRuling.block,
    Fin.val_ofNat,Nat.mod_eq_of_lt hg,Matrix.smul_apply,smul_eq_mul]

def rowIndex (i : Fin 1536) : Fin 328 :=
  if i.val<1248 then Fin.ofNat 328 (i.val%104)
  else if i.val<1376 then Fin.ofNat 328 (104+(i.val-1248)%64)
  else if i.val<1440 then Fin.ofNat 328 (168+i.val-1376)
  else if i.val<1472 then Fin.ofNat 328 (232+i.val-1440)
  else Fin.ofNat 328 (264+i.val-1472)

def coordinates (o : Fin 2) (i : Fin 1536) : F × F :=
  if i.val<1248 then
    CrossRuling.points o (Fin.castLE (by decide : 12≤20)
      (Fin.ofNat 12 (i.val/104)))
  else if i.val<1376 then OddJet.boundaryPoints o (Fin.ofNat 2 ((i.val-1248)/64))
  else (0,0)

def point (o : Fin 2) (i : Fin 1536) : Fin 2 → F :=
  ![(coordinates o i).1,(coordinates o i).2]

theorem witness_row (o : Fin 2) (i : Fin 1536) (j : Fin 448) :
    row (witness o) (coordinates o i).1 (coordinates o i).2 (rowIndex i) j=
      OddJetCoefficient.operator (OddJetCoefficient.witness o) i j := by
  have hi := i.isLt
  unfold rowIndex coordinates
  by_cases h : i.val<1248
  · rw [if_pos h,if_pos h]
    have hm : i.val%104<104 := Nat.mod_lt _ (by decide)
    have he : i.val%104<328 := by omega
    have hn : i.val/104<12 := by omega
    simp only [row,OddJetCoefficient.operator,h,if_true,Fin.val_ofNat,
      Nat.mod_eq_of_lt he,hm]
    rw [sample_binding]
    have hh : (OddJetCoefficient.witness o).sampleAt (i.val/104)=
        OddJetCoefficient.witnessSample (OddJet.sample o (Fin.ofNat 12 (i.val/104))) := by
      simp [OddJetCoefficient.witness,Array.getD,hn,Fin.ofNat,Nat.mod_eq_of_lt hn]
    rw [hh]
    congr 1
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_mod]
  · rw [if_neg h,if_neg h]
    by_cases hb : i.val<1376
    · rw [if_pos hb,if_pos hb]
      have hm : (i.val-1248)%64<64 := Nat.mod_lt _ (by decide)
      have he : 104+(i.val-1248)%64<328 := by omega
      have h0 : ¬104+(i.val-1248)%64<104 := by omega
      have h1 : 104+(i.val-1248)%64<168 := by omega
      simp only [row,OddJetCoefficient.operator,h,hb,if_false,if_true,
        Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1]
      change OddJetCoefficient.evalRow _ (_+_*_) _ j false=
        OddJetCoefficient.evalRow _ _ _ j false
      rw [show (witness o).source.d0+
          (witness o).source.d1*(OddJet.boundaryPoints o
            (Fin.ofNat 2 ((i.val-1248)/64))).1=
          (OddJet.boundaryPoints o (Fin.ofNat 2 ((i.val-1248)/64))).2
        from Agent31GraphRankBoundary.boundary_residue_line o _]
      have hidx : 104+(i.val-1248)%64-104=(i.val-1248)%64 := by omega
      rw [hidx]
      congr 1
      apply Fin.ext
      simp [Fin.val_ofNat,Nat.mod_mod]
    · rw [if_neg hb,if_neg hb]
      by_cases hn : i.val<1440
      · have he : 168+i.val-1376<328 := by omega
        have h0 : ¬168+i.val-1376<104 := by omega
        have h1 : ¬168+i.val-1376<168 := by omega
        have h2 : 168+i.val-1376<232 := by omega
        simp only [row,OddJetCoefficient.operator,h,hb,hn,if_false,if_true,
          Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2]
        have hidx : 168+i.val-1376-168=i.val-1376 := by omega
        rw [hidx]
        rfl
      · by_cases hr : i.val<1472
        · have he : 232+i.val-1440<328 := by omega
          have h0 : ¬232+i.val-1440<104 := by omega
          have h1 : ¬232+i.val-1440<168 := by omega
          have h2 : ¬232+i.val-1440<232 := by omega
          have h3 : 232+i.val-1440<264 := by omega
          simp only [row,OddJetCoefficient.operator,h,hb,hn,hr,if_false,if_true,
            Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2,h3]
          have hidx : 232+i.val-1440-232=i.val-1440 := by omega
          rw [hidx,ruling_binding,← OddJetCoefficient.witness_operator]
          rfl
        · have he : 264+i.val-1472<328 := by omega
          have h0 : ¬264+i.val-1472<104 := by omega
          have h1 : ¬264+i.val-1472<168 := by omega
          have h2 : ¬264+i.val-1472<232 := by omega
          have h3 : ¬264+i.val-1472<264 := by omega
          simp only [row,OddJetCoefficient.operator,h,hb,hn,hr,if_false,
            Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,h2,h3]
          have hidx : 264+i.val-1472-264=i.val-1472 := by omega
          rw [hidx]
          rfl

theorem cubic_binding (o : Fin 2) (c d : F) :
    CrossPolynomialOperator.cubic
      (⟨(witness o).source.left,(witness o).source.right,0,0⟩ :
        CrossPolynomialOperator.Data F) c d=RankWitnessCubic.Cross.cubic o c d := rfl

theorem witness_equation (o : Fin 2) (i : Fin 1536) :
    equation (witness o) (coordinates o i).1 (coordinates o i).2 (rowIndex i)=0 := by
  have hi := i.isLt
  unfold rowIndex coordinates
  by_cases h : i.val<1248
  · rw [if_pos h,if_pos h]
    have hm : i.val%104<104 := Nat.mod_lt _ (by decide)
    have he : i.val%104<328 := by omega
    simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,hm,if_true,cubic_binding]
    exact (RankWitnessCubic.Cross.all_points o _).1
  · rw [if_neg h,if_neg h]
    by_cases hb : i.val<1376
    · rw [if_pos hb,if_pos hb]
      have hm : (i.val-1248)%64<64 := Nat.mod_lt _ (by decide)
      have he : 104+(i.val-1248)%64<328 := by omega
      have h0 : ¬104+(i.val-1248)%64<104 := by omega
      have h1 : 104+(i.val-1248)%64<168 := by omega
      simp only [equation,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1,if_false,if_true]
      exact Agent31GraphRankBoundary.boundary_residue_quadratic o _
    · rw [if_neg hb,if_neg hb]
      by_cases hn : i.val<1440
      · have he : 168+i.val-1376<328 := by omega
        have h0 : ¬168+i.val-1376<104 := by omega
        have h1 : ¬168+i.val-1376<168 := by omega
        simp [equation,hn,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1]
      · by_cases hr : i.val<1472
        · have he : 232+i.val-1440<328 := by omega
          have h0 : ¬232+i.val-1440<104 := by omega
          have h1 : ¬232+i.val-1440<168 := by omega
          simp [equation,hn,hr,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1]
        · have he : 264+i.val-1472<328 := by omega
          have h0 : ¬264+i.val-1472<104 := by omega
          have h1 : ¬264+i.val-1472<168 := by omega
          simp [equation,hn,hr,Fin.val_ofNat,Nat.mod_eq_of_lt he,h0,h1]

theorem boundary_constant_ne (o : Fin 2) : witnessBt o≠0 := by
  fin_cases o <;> decide

theorem equation_nonzero (o : Fin 2) (f : R →+* F)
    (a : Data R) (ha : a.map f=witness o) (i : Fin 328) :
    MvPolynomial.map f (polyEquation a i)≠0 := by
  intro hz
  by_cases h : i.val<104
  · have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_equation,ha,map_zero] at he
    simp only [equation,h,if_true,cubic_binding] at he
    exact CrossPolynomialOperator.cubic_nonzero_witness o he
  · by_cases hb : i.val<168
    · have he := congrArg (eval (![0,0] : Fin 2 → F)) hz
      rw [eval_equation,ha,map_zero] at he
      have hbt : (witness o).source.bt=0 := by simpa [equation,h,hb] using he
      exact boundary_constant_ne o hbt
    · have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
      rw [eval_equation,ha,map_zero] at he
      simp [equation,h,hb] at he

theorem kernel {K : Type*} [Field K]
    (o : Fin 2) (f : R →+* F) (e : R →+* K) (he : Function.Injective e)
    (a : Data R) (ha : a.map f=witness o) (v : Fin 448 → K)
    (hv : ∀ i, MvPolynomial.map e (polyEquation a i) ∣
      ∑ j : Fin 448,v j • MvPolynomial.map e (polyRow a i j)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations f e he (polyRow a)
    (polyEquation a) (equation_nonzero o f a ha) rowIndex (point o) _ _ v hv
  · intro i
    change eval ![(coordinates o i).1,(coordinates o i).2]
      (MvPolynomial.map f (polyEquation a (rowIndex i)))=0
    rw [eval_equation,ha,witness_equation]
  · intro w hw
    apply OddJet.kernel_zero o w
    funext i
    have h := hw i
    change (∑ j : Fin 448,eval ![(coordinates o i).1,(coordinates o i).2]
      (MvPolynomial.map f (polyRow a (rowIndex i) j))*w j)=0 at h
    simp only [eval_row,ha,witness_row,OddJetCoefficient.witness_operator] at h
    exact h

end
end Brent.Paper2.Nonlinear.Agent31GraphRankOddOperator
