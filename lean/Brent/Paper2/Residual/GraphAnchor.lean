import Brent.Paper2.Residual.QuadricAnchor

/-! Nine actual graph-invariance and restriction-trace checks.
Calculations take place in the free quadratic algebra
F[e]/(e^2+eta), represented by two coefficients. In particular
we do not choose a square root in the finite field or assume
that this quadratic algebra is a field. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

abbrev PairM := M × M

def plus (a b : PairM) : PairM := (a.1+b.1,a.2+b.2)
def minus (a b : PairM) : PairM := (a.1-b.1,a.2-b.2)
def scale (k : F) (a : PairM) : PairM := (k • a.1,k • a.2)
def times (e : F) (a b : PairM) : PairM :=
  (cache (a.1*b.1-e • (a.2*b.2)),cache (a.1*b.2+a.2*b.1))
def liftM (a : M) : PairM := (a,0)
def zeroPair (a : PairM) : Prop := ∀ i j : I, a.1 i j=0 ∧ a.2 i j=0
def tracePair (a : PairM) : F × F := (a.1.trace,a.2.trace)
def grading : M := Matrix.diagonal (fun i : I => if i.val<4 then 1 else -1)
def graphT (g : Fin 9) : PairM :=
  ((group g).X,(group g).Z+delta g • (1 : M))
def graphUm (g : Fin 9) : PairM :=
  ((group g).a+(quadCoeff g 0/2) • (1 : M),-((group g).c+delta g • (group g).b))
def graphUp (g : Fin 9) : PairM :=
  ((group g).a+(quadCoeff g 0/2) • (1 : M),(group g).c+delta g • (group g).b)
def graphFirst (g : Fin 9) : PairM :=
  plus (times (eta g) (times (eta g) (graphT g) (liftM grading)) (graphT g))
    (liftM (kappa g • grading))
def graphSecond (g : Fin 9) : PairM :=
  let t := graphT g
  let b := liftM (group g).b
  plus (minus (times (eta g) (times (eta g) t (graphUm g)) t)
    (scale (kappa g) (plus (times (eta g) t b) (times (eta g) b t))))
    (scale (kappa g) (graphUp g))
def restrictS (g : Fin 9) : PairM :=
  plus (liftM (-(group g).b)) (scale (kappa g)⁻¹ (times (eta g) (graphUm g) (graphT g)))
def restrictJ (g : Fin 9) : PairM := times (eta g) (liftM grading) (graphT g)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem invariant_graph_checks : ∀ g : Fin 9,
    zeroPair (graphFirst g) ∧ zeroPair (graphSecond g) := by
  intro g
  -- Reuse the exact group-field certificates instead of replaying the
  -- original reference construction inside each kernel arithmetic check.
  simp only [zeroPair, graphFirst, graphSecond, graphT, graphUm, graphUp,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.X_binding,
    ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem graph_trace_checks : ∀ g : Fin 9,
    tracePair (restrictS g)=(0,0) ∧
    tracePair (restrictJ g)=(0,0) ∧
    tracePair (times (eta g) (restrictS g) (restrictJ g))=(0,0) := by
  intro g
  simp only [restrictS, restrictJ, graphT, graphUm,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.X_binding,
    ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

def targetMinor (g : Fin 9) : Matrix (Fin 3) (Fin 3) F :=
  fun i j => quadMatrix g (quadRows g (Fin.ofNat 5 i.val)) (Fin.ofNat 5 j.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem target_minor_values : ∀ g : Fin 9,
    (targetMinor g).det=(![3376,1976,1976,1151,2142,2108,923,1783,599] : Fin 9 → F) g := by
  intro g
  unfold targetMinor
  simp only [quadMatrix, quadWords, transferWords,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

theorem target_minor_nonzero (g : Fin 9) : (targetMinor g).det≠0 := by
  rw [target_minor_values]
  fin_cases g <;> decide

/-! The two additional target words lie in the span of the first
three, at the anchor. This is a separate check from the combined
five-row solve. Generic word identities must still be transported
from the full-field target pencils. -/
def targetCoefficient (g : Fin 9) (j : Fin 2) : Fin 3 → F :=
  (inverse (targetMinor g)).mulVec (fun i =>
    quadMatrix g (quadRows g (Fin.ofNat 5 i.val)) (Fin.ofNat 5 (3+j.val)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem target_word_checks : ∀ g : Fin 9, ∀ j : Fin 2, ∀ i : Fin 64,
    quadMatrix g (Fin.ofNat 128 i.val) (Fin.ofNat 5 (3+j.val))=
      ∑ l : Fin 3, quadMatrix g (Fin.ofNat 128 i.val) (Fin.ofNat 5 l.val) *
        targetCoefficient g j l := by
  intro g
  unfold targetCoefficient targetMinor
  simp only [quadMatrix, quadWords, transferWords,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

end Brent.Paper2.Residual.ActualAnchor
