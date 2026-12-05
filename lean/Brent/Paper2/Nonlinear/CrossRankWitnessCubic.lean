import Brent.Paper2.Nonlinear.OddJetOperator
import Brent.Paper2.Nonlinear.CrossRulingQuarticCertificate

/-! The original cross rank-witness sample, boundary, affine-reference,
and characteristic-quartic conditions, using the exact reference cubic.
Every declaration retains its original qualified mathematical name. -/
namespace Brent.Paper2.Nonlinear.RankWitnessCubic
open scoped BigOperators

namespace Cross
open CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

def cubic (o : Fin 2) (c d : F) : F :=
  let a := leftRef o
  let b := rightRef o
  let V := b.r+d • b.u-(a.r+c • a.u)
  SmallDet.det4 (block V 0)-SmallDet.det4 (block V 1)

theorem cubic_formula (o : Fin 2) (c d : F) :
    cubic o c d = if o=0 then CrossRulingCubicCertificate.referenceCubic c d
      else CrossRulingCubicCertificate.referenceCubic d c :=
  CrossRulingCubicCertificate.original_cubic o c d

def valid (o : Fin 2) (c d : F) : Prop :=
  cubic o c d=0 ∧
    1+(leftRef o).s*c+(leftRef o).b*c*c≠0 ∧
    1+(rightRef o).s*d+(rightRef o).b*d*d≠0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_points : ∀ o : Fin 2, ∀ i : Fin 20,
    valid o (points o i).1 (points o i).2 :=
  CrossRulingCubicCertificate.original_points

theorem diagonal : ∀ o : Fin 2, valid o (ell o/A) (mu o/A) := by
  intro o
  simp only [valid,cubic_formula,leftRef_table,rightRef_table]
  fin_cases o <;> decide +kernel

theorem boundary_points : ∀ o i : Fin 2,
    valid o (OddJet.boundaryPoints o i).1 (OddJet.boundaryPoints o i).2 ∧
      1+OddJet.el o*(OddJet.boundaryPoints o i).1+
        OddJet.em o*(OddJet.boundaryPoints o i).2=0 := by
  intro o
  simp only [valid,cubic_formula,leftRef_table,rightRef_table]
  fin_cases o <;> decide +kernel

def refOK (r : Ref) : Prop :=
  ∀ i j : Fin 8,
    (r.r*r.j0) i j=(1 : M 8) i j ∧
    (r.r*r.j1+r.u*r.j0) i j=(r.s • (1 : M 8)) i j ∧
    (r.u*r.j1) i j=(r.b • (1 : M 8)) i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem affine_reference : ∀ o : Fin 2,
    refOK (leftRef o) ∧ refOK (rightRef o) := by
  intro o
  simp only [leftRef_table,rightRef_table,refOK]
  fin_cases o <;> decide +kernel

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
      commonQuartic (a.r+c • a.u) (b.j0+d • b.j1) :=
  CrossRulingQuarticCertificate.original_point_quartics

end Cross

end Brent.Paper2.Nonlinear.RankWitnessCubic
