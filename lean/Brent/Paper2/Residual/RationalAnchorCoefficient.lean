import Brent.Paper2.Residual.RationalAnchorGroups

/-! The same coefficient operations as the modular rank certificate,
now on rational reference matrices. No finite-field matrix is
used as a characteristic-zero zero test. -/
namespace Brent.Paper2.Residual.RationalAnchor
open Brent.Paper2.Spectral
open Brent.Paper2.Nonlinear.Receiving (cache)
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩
abbrev omitted := ActualAnchor.omitted
abbrev spectralRows := ActualAnchor.spectralRows
abbrev spectralCols := ActualAnchor.spectralCols
abbrev minorRows := ActualAnchor.minorRows
def error (e : Fin 84) (k : I) : M :=
  let n := omitted e
  let l : I := Fin.ofNat 8 (n.val/32)
  let j : Fin 32 := Fin.ofNat 32 n.val
  if k=l then TransferJacobian.elementary (parity l) j else 0
def commDiff (a b u v : M) : M := bracket u b+bracket a v
def entry (A B : M) (i : Fin 64) : Rat :=
  let j : Fin 32 := Fin.ofNat 32 i.val
  if i.val<32 then A (TransferJacobian.row j) (TransferJacobian.col 1 j)
  else B (TransferJacobian.row j) (TransferJacobian.col 0 j)
def Hcol (g : Fin 9) (G : Group) (e : Fin 84) : Fin 64 → Rat :=
  let E := combine g (error e)
  let u := cache ((E 1-G.a*E 0)*G.Yinv)
  let v := cache ((E 2-G.b*E 0)*G.Yinv)
  let w := cache ((E 3-G.c*E 0)*G.Yinv)
  let L := cache (commDiff G.a G.c u w-G.X*commDiff G.b G.c v w+
    G.Z*commDiff G.b G.a v u)
  let K := cache (-(L*G.Cinv))
  let L2 := cache (bracket u G.Z+bracket G.X w+G.Z*v*G.X-G.X*v*G.Z)
  let B := cache (-(K*G.D)-(if moving g then 0 else L2))
  entry K B
def J (G : Group) : Matrix (Fin 64) (Fin 64) Rat :=
  cache (TransferJacobian.jac G.a G.b G.c G.X G.Z)
def H (g : Fin 9) (G : Group) : Matrix (Fin 64) (Fin 84) Rat :=
  let a := Array.ofFn fun e : Fin 84 => Array.ofFn (Hcol g G e)
  fun i j => (a.getD j.val #[]).getD i.val 0
def pivot (G : Group) : Matrix (Fin 46) (Fin 46) Rat :=
  cache ((J G).submatrix spectralRows spectralCols)
def Qgroup (g : Fin 9) : Matrix (Fin 64) (Fin 84) Rat :=
  let G := group g
  let j := J G
  let h := H g G
  let ji := cache (j.submatrix id spectralCols)
  let pi := inverse (pivot G)
  let hs := cache (h.submatrix spectralRows id)
  cache (h-cache (cache (ji*pi)*hs))
def Q : Matrix (Fin 576) (Fin 84) Rat :=
  let qs := Array.ofFn fun g : Fin 9 =>
    let q := Qgroup g
    Array.ofFn fun i : Fin 64 => Array.ofFn fun j : Fin 84 => q i j
  fun i j => ((qs.getD (i.val/64) #[]).getD (i.val%64) #[]).getD j.val 0
def residualMinor : Matrix (Fin 84) (Fin 84) Rat :=
  cache (Q.submatrix minorRows id)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pivot_binding : ∀ g : Fin 9, ∀ i j : Fin 46,
    RationalReduction.good (p:=3943) (pivot (group g) i j) ∧
      RationalReduction.red (p:=3943) (pivot (group g) i j)=
        ActualAnchor.pivot (ActualAnchor.group g) i j := by decide

theorem pivot_nonzero (g : Fin 9) : (pivot (group g)).det≠0 := by
  apply RationalReduction.det_nonzero_of_binding _ (ActualAnchor.pivot (ActualAnchor.group g))
    (pivot_binding g)
  apply InverseReplay.det_nonzero
  rw [← ActualAnchor.inverse_eq]
  exact Matrix.ext (ActualAnchor.spectral_pivot_inverse g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem minor_binding : ∀ i j : Fin 84,
    RationalReduction.good (p:=3943) (residualMinor i j) ∧
      RationalReduction.red (p:=3943) (residualMinor i j)=
        ActualAnchor.residualMinor i j := by decide

theorem residual_minor_ne_zero : residualMinor.det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ minor_binding ActualAnchor.residual_minor_ne_zero

theorem rank84 : Q.rank=84 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width Q
  · by_contra hn
    apply residual_minor_ne_zero
    rw [residualMinor,Nonlinear.Receiving.cache_eq]
    exact Census.Minors.det_submatrix_eq_zero Q minorRows id (by omega)

end Brent.Paper2.Residual.RationalAnchor
