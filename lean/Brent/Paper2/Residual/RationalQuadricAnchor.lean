import Brent.Paper2.Residual.RationalAnchorCoefficient
import Brent.Paper2.Residual.QuadricAnchor
import Brent.Paper2.Nonlinear.SmallDet

/-! The five-row combined common-quadric solve at all nine actual
reference groups. The rows and coefficients are reconstructed from
the physical rank-84 anchor, including the divided references. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def quadIndex (i : Fin 128) : I × I :=
  (Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)

def quadWords (G : Group) : Fin 5 → M :=
  ![G.a,1,G.c*G.c,G.b*G.c,G.b*G.b]
def transferWords (G : Group) : Fin 5 → M :=
  ![0,0,G.Z*G.Z,G.Z,1]

def quadMatrix (g : Fin 9) : Matrix (Fin 128) (Fin 5) Rat :=
  let G := group g
  fun i j => let (r,c) := quadIndex i
    (if i.val<64 then quadWords G j else transferWords G j) r c

def quadRhs (g : Fin 9) (i : Fin 128) : Rat :=
  let G := group g
  let (r,c) := quadIndex i;
  -(if i.val<64 then G.a*G.a else G.X*G.X) r c

abbrev quadRows := ActualAnchor.quadRows

def quadMinor (g : Fin 9) : Matrix (Fin 5) (Fin 5) Rat :=
  (quadMatrix g).submatrix (quadRows g) id

def quadCoeff (g : Fin 9) : Fin 5 → Rat :=
  (inverse (quadMinor g)).mulVec (fun i => quadRhs g (quadRows g i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_coeff_binding : ∀ g : Fin 9, ∀ i : Fin 5,
    RationalReduction.good (p:=3943) (quadCoeff g i) ∧
      RationalReduction.red (p:=3943) (quadCoeff g i)=ActualAnchor.quadCoeff g i := by
  unfold RationalReduction.good
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_checks : ∀ g : Fin 9, ∀ i : Fin 128,
    (quadMatrix g).mulVec (quadCoeff g) i=quadRhs g i := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_inverse : ∀ g : Fin 9, ∀ i j : Fin 5,
    (inverse (quadMinor g)*quadMinor g) i j=(1 : Matrix (Fin 5) (Fin 5) Rat) i j := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_minor_binding : ∀ g : Fin 9, ∀ i j : Fin 5,
    RationalReduction.good (p:=3943) (quadMinor g i j) ∧
      RationalReduction.red (p:=3943) (quadMinor g i j)=ActualAnchor.quadMinor g i j := by
  unfold RationalReduction.good
  decide +kernel

theorem quad_minor_ne_zero (g : Fin 9) : (quadMinor g).det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ (quad_minor_binding g)
    (ActualAnchor.quad_minor_ne_zero g)

def eta (g : Fin 9) := quadCoeff g 2
def delta (g : Fin 9) := quadCoeff g 3/(2*eta g)
def kappa (g : Fin 9) := eta g*(delta g)^2-quadCoeff g 4
def chi (g : Fin 9) := (quadCoeff g 0)^2/4-quadCoeff g 1

theorem quad_units : ∀ g : Fin 9, eta g≠0 ∧ kappa g≠0 ∧ chi g≠0 := by decide

end Brent.Paper2.Residual.RationalAnchor
