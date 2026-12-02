import Brent.Paper2.Nonlinear.Agent51GraphBoundaryAlgebra
import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical

/-! Both chart orders and both parity blocks use a genuine unit
minor in the graph boundary algebra. Modular witnesses are rebuilt
from the original rational data, not from stored determinant receipts. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankOdd Agent31GraphRankOddOperator
open Agent31GraphRankPhysical (physicalBase)
open CrossPolynomialOperator (H J)
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev F := Agent27RankSource.E

def witnessX : Matrix (Fin 8) (Fin 8) F :=
  CrossRuling.cache ((CrossRuling.Om*CrossRuling.R 0*
    CrossRuling.inv (CrossRuling.R 1)*CrossRuling.inv CrossRuling.Om).transpose)

def witnessRef (ch : Fin 2) : CrossPolynomialOperator.Ref F :=
  if ch=0 then (witness o).source.left else (witness o).source.right

def witnessCoord (i ch : Fin 2) : F :=
  if ch=0 then (OddJet.boundaryPoints o i).1 else (OddJet.boundaryPoints o i).2

def witnessH (i ch : Fin 2) := H (witnessRef o ch) (witnessCoord o i ch)
def witnessJ (i ch : Fin 2) := J (witnessRef o ch) (witnessCoord o i ch)

def witnessA (i ch : Fin 2) :=
  CrossRuling.cache (witnessH o i (CrossPolynomialOperator.other ch)*witnessJ o i ch)

def witnessMinor (i ch g : Fin 2) : Matrix (Fin 15) (Fin 15) F :=
  CrossRuling.cache (BoundaryCentralizerRank.minor
    (CrossPolynomialOperator.block witnessX g)
    (CrossPolynomialOperator.block (witnessA o i ch) g))

theorem cache_eq {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    CrossRuling.cache M=M := by
  ext i j
  simp [CrossRuling.cache,Array.getD]

theorem witness_minor_inverse : ∀ i ch g : Fin 2, ∀ a b : Fin 15,
    (CrossRuling.inv (witnessMinor o i ch g)*witnessMinor o i ch g) a b=
      (1 : Matrix (Fin 15) (Fin 15) F) a b := by
  fin_cases o <;> decide

theorem witness_minor_ne (i ch g : Fin 2) :
    (BoundaryCentralizerRank.minor (CrossPolynomialOperator.block witnessX g)
      (CrossPolynomialOperator.block (witnessH o i (CrossPolynomialOperator.other ch)*
        witnessJ o i ch) g)).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (witness_minor_inverse o i ch g))
  rw [Matrix.det_mul,Matrix.det_one,witnessMinor,cache_eq,witnessA,cache_eq] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

theorem witness_H_inverse : ∀ i ch : Fin 2, ∀ a b : Fin 8,
    (CrossRuling.inv (witnessH o i ch)*witnessH o i ch) a b=
      (1 : Matrix (Fin 8) (Fin 8) F) a b := by
  fin_cases o <;> decide

theorem witness_J_inverse : ∀ i ch : Fin 2, ∀ a b : Fin 8,
    (CrossRuling.inv (witnessJ o i ch)*witnessJ o i ch) a b=
      (1 : Matrix (Fin 8) (Fin 8) F) a b := by
  fin_cases o <;> decide

theorem witness_H_ne (i ch : Fin 2) : (witnessH o i ch).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (witness_H_inverse o i ch))
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

theorem witness_J_ne (i ch : Fin 2) : (witnessJ o i ch).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (witness_J_inverse o i ch))
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

def localRef (ch : Fin 2) : CrossPolynomialOperator.Ref (Agent31GraphRankLocal.R o) :=
  if ch=0 then (localData o).source.left else (localData o).source.right

def graphRef (ch : Fin 2) : CrossPolynomialOperator.Ref (L o) :=
  if ch=0 then (graphOddData o).source.left else (graphOddData o).source.right

theorem localRef_mark (ch : Fin 2) :
    (localRef o ch).map (Agent31GraphRankLocal.residue o)=witnessRef o ch := by
  fin_cases ch
  · exact congrArg (fun a => a.source.left) (local_mark o)
  · exact congrArg (fun a => a.source.right) (local_mark o)

theorem localRef_emb (ch : Fin 2) :
    (localRef o ch).map (embed o)=graphRef o ch := by
  fin_cases ch
  · exact congrArg (fun a => a.source.left) (local_emb o)
  · exact congrArg (fun a => a.source.right) (local_emb o)

def localCoord (ch : Fin 2) : LocalBoundary o :=
  if ch=0 then z o else localSecond o
def graphCoord (ch : Fin 2) : GraphBoundary o :=
  if ch=0 then graphZ o else graphSecond o

theorem localCoord_mark (i ch : Fin 2) :
    boundaryMark o i (localCoord o ch)=witnessCoord o i ch := by
  fin_cases ch
  · exact mark_z o i
  · exact second_mark o i

theorem localCoord_map (ch : Fin 2) :
    boundaryMap o (localCoord o ch)=graphCoord o ch := by
  fin_cases ch
  · exact map_z o
  · exact second_map o

theorem ref_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (a : CrossPolynomialOperator.Ref A) (f : A →+* B) (g : B →+* C) :
    (a.map f).map g=a.map (g.comp f) := by
  cases a
  rfl

theorem local_lift_ref_mark (i ch : Fin 2) :
    ((localRef o ch).map (ofLocal o)).map (boundaryMark o i)=witnessRef o ch := by
  rw [ref_map_map]
  have h : (boundaryMark o i).comp (ofLocal o)=Agent31GraphRankLocal.residue o := by
    ext a
    exact mark_of o i a
  rw [h,localRef_mark]

theorem local_lift_ref_map (ch : Fin 2) :
    ((localRef o ch).map (ofLocal o)).map (boundaryMap o)=
      (graphRef o ch).map (ofGraph o) := by
  rw [ref_map_map,← localRef_emb,ref_map_map]
  congr 1
  ext a
  exact map_of o a

def localH (ch : Fin 2) := H ((localRef o ch).map (ofLocal o)) (localCoord o ch)
def localJ (ch : Fin 2) := J ((localRef o ch).map (ofLocal o)) (localCoord o ch)
def graphH (ch : Fin 2) := H ((graphRef o ch).map (ofGraph o)) (graphCoord o ch)
def graphJ (ch : Fin 2) := J ((graphRef o ch).map (ofGraph o)) (graphCoord o ch)

theorem H_mark (i ch : Fin 2) : (localH o ch).map (boundaryMark o i)=witnessH o i ch := by
  rw [localH,CrossPolynomialOperator.map_H,local_lift_ref_mark,localCoord_mark,witnessH]
theorem J_mark (i ch : Fin 2) : (localJ o ch).map (boundaryMark o i)=witnessJ o i ch := by
  rw [localJ,CrossPolynomialOperator.map_J,local_lift_ref_mark,localCoord_mark,witnessJ]
theorem H_map (ch : Fin 2) : (localH o ch).map (boundaryMap o)=graphH o ch := by
  rw [localH,CrossPolynomialOperator.map_H,local_lift_ref_map,localCoord_map,graphH]
theorem J_map (ch : Fin 2) : (localJ o ch).map (boundaryMap o)=graphJ o ch := by
  rw [localJ,CrossPolynomialOperator.map_J,local_lift_ref_map,localCoord_map,graphJ]

theorem graphH_unit (ch : Fin 2) : IsUnit (graphH o ch) := by
  rw [← H_map]
  exact graph_matrix_unit o _ (fun i => by rw [H_mark]; exact witness_H_ne o i ch)

theorem graphJ_unit (ch : Fin 2) : IsUnit (graphJ o ch) := by
  rw [← J_map]
  exact graph_matrix_unit o _ (fun i => by rw [J_mark]; exact witness_J_ne o i ch)

/-- Actual donor X is lifted using the original donor matrices,
rather than by assuming that its reconstruction is regular. -/
theorem X_regular : MatAt (context o) (Receiving.X (physicalBase o)) witnessX := by
  let C := Agent27RankSource.ctx o
  have hd : (PhysicalSource.D Agent27RankSource.anchor.physical 1).det≠0 := by decide
  have h := ModularRegularAt.matrix_mul C
    (Agent27RankPhysical.donor_regular o 0)
    (ModularRegularAt.matrix_inv C (Agent27RankPhysical.donor_regular o 1) hd)
  have hh := Agent31GraphRankCross.transport_matrix o h
  rw [Agent31GraphRankPhysical.physicalBase,
    Agent31GraphRankPhysical.X_map _ _ (Agent31GraphRankPhysical.donor1_ne o)]
  have hx : Receiving.X Agent27RankSource.anchor=witnessX := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  simpa only [Receiving.X,Receiving.cache_eq,← hx] using hh

theorem centralizer_minor_unit (ch g : Fin 2) :
    IsUnit (BoundaryCentralizerRank.minor
      ((CrossPolynomialOperator.block (Receiving.X (physicalBase o)) g).map (ofGraph o))
      (CrossPolynomialOperator.block
        (graphH o (CrossPolynomialOperator.other ch)*graphJ o ch) g)) := by
  obtain ⟨X,hX,hXm⟩ := ModularRegularAt.matrix_lift (context o) (X_regular o)
  let N := BoundaryCentralizerRank.minor
    ((CrossPolynomialOperator.block X g).map (ofLocal o))
    (CrossPolynomialOperator.block
      (localH o (CrossPolynomialOperator.other ch)*localJ o ch) g)
  have hm (i : Fin 2) : (N.map (boundaryMark o i)).det≠0 := by
    have hx : (((CrossPolynomialOperator.block X g).map (ofLocal o)).map
        (boundaryMark o i))=CrossPolynomialOperator.block witnessX g := by
      ext a b
      rw [Matrix.map_apply,Matrix.map_apply,mark_of]
      exact congrArg (fun M : Matrix (Fin 8) (Fin 8) F =>
        CrossPolynomialOperator.block M g a b) hXm
    simp only [N,BoundaryCentralizerRank.minor_map,CrossPolynomialOperator.map_block,
      Matrix.map_mul,H_mark,J_mark]
    rw [← CrossPolynomialOperator.map_block,hx]
    exact witness_minor_ne o i ch g
  have hg : N.map (boundaryMap o)=BoundaryCentralizerRank.minor
      ((CrossPolynomialOperator.block (Receiving.X (physicalBase o)) g).map (ofGraph o))
      (CrossPolynomialOperator.block
        (graphH o (CrossPolynomialOperator.other ch)*graphJ o ch) g) := by
    have hx : (((CrossPolynomialOperator.block X g).map (ofLocal o)).map
        (boundaryMap o))=((CrossPolynomialOperator.block (Receiving.X (physicalBase o)) g).map
          (ofGraph o)) := by
      ext a b
      rw [Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,map_of]
      exact congrArg (fun M : Matrix (Fin 8) (Fin 8) (L o) =>
        ofGraph o (CrossPolynomialOperator.block M g a b)) hX
    simp only [N,BoundaryCentralizerRank.minor_map,CrossPolynomialOperator.map_block,
      Matrix.map_mul,H_map,J_map]
    rw [← CrossPolynomialOperator.map_block,hx]
  rw [← hg]
  exact graph_matrix_unit o N hm

end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
