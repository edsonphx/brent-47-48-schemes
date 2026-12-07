import Brent.Paper2.Residual.RationalAnchorCoefficient
import Brent.Paper2.Residual.RationalReductionInverse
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

-- Transport nonvanishing through the already-certified coefficient reduction.
-- Only the literal constants 2 and 4 are evaluated here; the rational anchor
-- matrices and their inverses are never unfolded by this proof.
open RationalReduction in
private theorem quad_units_of_binding (q : Fin 5 → Rat) (r : Fin 5 → ActualAnchor.F)
    (h : ∀ i, good (p:=3943) (q i) ∧ red (p:=3943) (q i)=r i)
    (he : r 2≠0)
    (hk : r 2*(r 3/(2*r 2))^2-r 4≠0)
    (hc : (r 0)^2/4-r 1≠0) :
    q 2≠0 ∧ q 2*(q 3/(2*q 2))^2-q 4≠0 ∧ (q 0)^2/4-q 1≠0 := by
  let S := goodSubring 3943
  let φ : S →+* ActualAnchor.F := reductionHom 3943
  let C (i : Fin 5) : S := ⟨q i,(h i).1⟩
  have hC (i : Fin 5) : φ (C i)=r i := (h i).2
  have nonzero (x : S) (hx : φ x≠0) : (x : Rat)≠0 := by
    intro hz
    have hx0 : x=0 := Subtype.ext hz
    exact hx ((congrArg φ hx0).trans φ.map_zero)
  let D : S := 2*C 2
  have hD : φ D=2*r 2 := by
    change φ (2*C 2)=_
    rw [map_mul,map_ofNat,hC]
  have hD0 : red (p:=3943) (D : Rat)≠0 := by
    change φ D≠0
    rw [hD]
    exact mul_ne_zero (by decide) he
  let invD : S := ⟨(D : Rat)⁻¹,good_inv hD0⟩
  have hiD : φ invD=(2*r 2)⁻¹ := by
    change red (p:=3943) (D : Rat)⁻¹=_
    rw [red_inv hD0]
    change (φ D)⁻¹=_
    rw [hD]
  let d : S := C 3*invD
  have hd : φ d=r 3/(2*r 2) := by
    change φ (C 3*invD)=_
    rw [map_mul,hC,hiD,div_eq_mul_inv]
  have hfour : red (p:=3943) (4 : Rat)=(4 : ActualAnchor.F) := by decide +kernel
  have hfour0 : red (p:=3943) (4 : Rat)≠0 := by
    rw [hfour]
    decide
  let invFour : S := ⟨(4 : Rat)⁻¹,good_inv hfour0⟩
  have hiFour : φ invFour=(4 : ActualAnchor.F)⁻¹ := by
    change red (p:=3943) (4 : Rat)⁻¹=_
    rw [red_inv hfour0,hfour]
  refine ⟨nonzero (C 2) (by rw [hC]; exact he), ?_, ?_⟩
  · have hh : φ (C 2*d^2-C 4)≠0 := by
      rw [map_sub,map_mul,map_pow,hC,hd,hC]
      exact hk
    have hq := nonzero (C 2*d^2-C 4) hh
    change q 2*(q 3*(2*q 2)⁻¹)^2-q 4≠0 at hq
    simpa only [div_eq_mul_inv] using hq
  · have hh : φ ((C 0)^2*invFour-C 1)≠0 := by
      rw [map_sub,map_mul,map_pow,hC,hiFour,hC]
      simpa only [div_eq_mul_inv] using hc
    have hq := nonzero ((C 0)^2*invFour-C 1) hh
    change (q 0)^2*(4 : Rat)⁻¹-q 1≠0 at hq
    simpa only [div_eq_mul_inv] using hq

theorem quad_units : ∀ g : Fin 9, eta g≠0 ∧ kappa g≠0 ∧ chi g≠0 := by
  intro g
  exact quad_units_of_binding (quadCoeff g) (ActualAnchor.quadCoeff g)
    (quad_coeff_binding g) (ActualAnchor.quad_units g).1
    (ActualAnchor.quad_units g).2.1 (ActualAnchor.quad_units g).2.2

end Brent.Paper2.Residual.RationalAnchor
