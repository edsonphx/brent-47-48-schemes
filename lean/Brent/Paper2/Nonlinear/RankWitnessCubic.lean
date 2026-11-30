import Brent.Paper2.Nonlinear.OddRulingRank
import Brent.Paper2.Nonlinear.OddJetRank

/-! Exact on-cubic and affine inverse checks for the actual
evaluated coefficient operators. A row is never accepted merely
because it happens to increase a numerical rank. -/
namespace Brent.Paper2.Nonlinear.RankWitnessCubic
open scoped BigOperators

namespace Odd
open OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

def cubic (c d : F) : F :=
  let M := rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)
  SmallDet.det4 (block M 0)-SmallDet.det4 (block M 1)

def valid (c d : F) : Prop :=
  cubic c d=0 ∧
    1+leftRef.s*c+leftRef.b*c*c≠0 ∧
    1+rightRef.s*d+rightRef.b*d*d≠0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_points : ∀ i : Fin 12, valid (points i).1 (points i).2 := by decide

theorem boundary_points : ∀ i : Fin 2,
    valid (boundaryPoints i).1 (boundaryPoints i).2 ∧
      1+el*(boundaryPoints i).1+em*(boundaryPoints i).2=0 := by decide

end Odd

namespace Cross
open CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

def cubic (o : Fin 2) (c d : F) : F :=
  let a := leftRef o
  let b := rightRef o
  let V := b.r+d • b.u-(a.r+c • a.u)
  SmallDet.det4 (block V 0)-SmallDet.det4 (block V 1)

def valid (o : Fin 2) (c d : F) : Prop :=
  cubic o c d=0 ∧
    1+(leftRef o).s*c+(leftRef o).b*c*c≠0 ∧
    1+(rightRef o).s*d+(rightRef o).b*d*d≠0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_points : ∀ o : Fin 2, ∀ i : Fin 20,
    valid o (points o i).1 (points o i).2 := by decide

theorem diagonal : ∀ o : Fin 2, valid o (ell o/A) (mu o/A) := by decide

theorem boundary_points : ∀ o i : Fin 2,
    valid o (OddJet.boundaryPoints o i).1 (OddJet.boundaryPoints o i).2 ∧
      1+OddJet.el o*(OddJet.boundaryPoints o i).1+
        OddJet.em o*(OddJet.boundaryPoints o i).2=0 := by decide

def refOK (r : Ref) : Prop :=
  ∀ i j : Fin 8,
    (r.r*r.j0) i j=(1 : M 8) i j ∧
    (r.r*r.j1+r.u*r.j0) i j=(r.s • (1 : M 8)) i j ∧
    (r.u*r.j1) i j=(r.b • (1 : M 8)) i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem affine_reference : ∀ o : Fin 2,
    refOK (leftRef o) ∧ refOK (rightRef o) := by decide

def commonQuartic (H J : M 8) : Prop :=
  ∀ i : Fin 5, SmallDet.coeff (block (H*J) 0) i.val=
    SmallDet.coeff (block (H*J) 1) i.val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem charpoly_checks : ∀ o : Fin 2, ∀ i : Fin 20,
    let (c,d) := points o i
    let a := leftRef o
    let b := rightRef o
    commonQuartic (b.r+d • b.u) (a.j0+c • a.j1) ∧
      commonQuartic (a.r+c • a.u) (b.j0+d • b.j1) := by decide

end Cross
end Brent.Paper2.Nonlinear.RankWitnessCubic
