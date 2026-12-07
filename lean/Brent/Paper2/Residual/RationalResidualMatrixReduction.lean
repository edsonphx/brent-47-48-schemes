import Brent.Paper2.Residual.RationalAnchorCoefficientData
import Brent.Paper2.Residual.RationalAnchorGroupReduction
import Brent.Paper2.Residual.ActualAnchorRank84

/-! Denominator-safe transport of the original spectral Jacobians and
residual matrices. The certified modular pivot inverses are reused; no
rational zero is inferred from equality after reduction. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
open RationalReduction
open RationalAnchor (I M)
open Brent.Paper2.Spectral
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem elementary_binding (e : Nat) (k : Fin 32) :
    MatrixBinding (TransferJacobian.elementary (R:=Rat) e k)
      (TransferJacobian.elementary (R:=ActualAnchor.F) e k) := by
  intro i j
  by_cases h : i=row k ∧ j=col e k
  · simpa only [TransferJacobian.elementary,if_pos h] using
      (And.intro (good_one (p:=3943)) (red_one (p:=3943)))
  · simpa only [TransferJacobian.elementary,if_neg h] using
      (And.intro (good_zero (p:=3943)) (red_zero (p:=3943)))

theorem error_binding (e : Fin 84) (k : I) :
    MatrixBinding (RationalAnchor.error e k) (ActualAnchor.error e k) := by
  exact MatrixBinding.ite
    (P:=k=Fin.ofNat 8 ((ActualAnchor.omitted e).val/32))
    (elementary_binding
      (ActualAnchor.parity (Fin.ofNat 8 ((ActualAnchor.omitted e).val/32)))
      (Fin.ofNat 32 (ActualAnchor.omitted e).val)) MatrixBinding.zero

theorem bracket_binding {a b : M} {a' b' : ActualAnchor.M}
    (ha : MatrixBinding a a') (hb : MatrixBinding b b') :
    MatrixBinding (bracket a b) (bracket a' b') :=
  (ha.mul hb).sub (hb.mul ha)

theorem commDiff_binding {a b u v : M} {a' b' u' v' : ActualAnchor.M}
    (ha : MatrixBinding a a') (hb : MatrixBinding b b')
    (hu : MatrixBinding u u') (hv : MatrixBinding v v') :
    MatrixBinding (RationalAnchor.commDiff a b u v) (ActualAnchor.commDiff a' b' u' v') :=
  (bracket_binding hu hb).add (bracket_binding ha hv)

theorem entry_binding {A B : M} {A' B' : ActualAnchor.M}
    (hA : MatrixBinding A A') (hB : MatrixBinding B B') (i : Fin 64) :
    good (p:=3943) (RationalAnchor.entry A B i) ∧
      red (p:=3943) (RationalAnchor.entry A B i)=ActualAnchor.entry A' B' i := by
  by_cases h : i.val<32
  · simpa only [RationalAnchor.entry,ActualAnchor.entry,if_pos h] using
      hA (row (Fin.ofNat 32 i.val)) (col 1 (Fin.ofNat 32 i.val))
  · simpa only [RationalAnchor.entry,ActualAnchor.entry,if_neg h] using
      hB (row (Fin.ofNat 32 i.val)) (col 0 (Fin.ofNat 32 i.val))

theorem Hcol_binding (g : Fin 9)
    {G : RationalAnchor.Group} {G' : ActualAnchor.Group} (h : GroupBinding G G')
    (e : Fin 84) (i : Fin 64) :
    good (p:=3943) (RationalAnchor.Hcol g G e i) ∧
      red (p:=3943) (RationalAnchor.Hcol g G e i)=ActualAnchor.Hcol g G' e i := by
  let Erat : Fin 4 → M := RationalAnchor.combine g (RationalAnchor.error e)
  let Efin : Fin 4 → ActualAnchor.M := ActualAnchor.combine g (ActualAnchor.error e)
  have hE (k : Fin 4) : MatrixBinding (Erat k) (Efin k) :=
    combine_binding g (error_binding e) k
  let uq : M := Nonlinear.Receiving.cache ((Erat 1-G.a*Erat 0)*G.Yinv)
  let uf : ActualAnchor.M := ActualAnchor.cache ((Efin 1-G'.a*Efin 0)*G'.Yinv)
  let vq : M := Nonlinear.Receiving.cache ((Erat 2-G.b*Erat 0)*G.Yinv)
  let vf : ActualAnchor.M := ActualAnchor.cache ((Efin 2-G'.b*Efin 0)*G'.Yinv)
  let wq : M := Nonlinear.Receiving.cache ((Erat 3-G.c*Erat 0)*G.Yinv)
  let wf : ActualAnchor.M := ActualAnchor.cache ((Efin 3-G'.c*Efin 0)*G'.Yinv)
  have hu : MatrixBinding uq uf := cache_binding (((hE 1).sub (h.a.mul (hE 0))).mul h.Yinv)
  have hv : MatrixBinding vq vf := cache_binding (((hE 2).sub (h.b.mul (hE 0))).mul h.Yinv)
  have hw : MatrixBinding wq wf := cache_binding (((hE 3).sub (h.c.mul (hE 0))).mul h.Yinv)
  let Lq : M := Nonlinear.Receiving.cache
    (RationalAnchor.commDiff G.a G.c uq wq-G.X*RationalAnchor.commDiff G.b G.c vq wq+
      G.Z*RationalAnchor.commDiff G.b G.a vq uq)
  let Lf : ActualAnchor.M := ActualAnchor.cache
    (ActualAnchor.commDiff G'.a G'.c uf wf-G'.X*ActualAnchor.commDiff G'.b G'.c vf wf+
      G'.Z*ActualAnchor.commDiff G'.b G'.a vf uf)
  have hL : MatrixBinding Lq Lf := cache_binding
    (((commDiff_binding h.a h.c hu hw).sub
      (h.X.mul (commDiff_binding h.b h.c hv hw))).add
        (h.Z.mul (commDiff_binding h.b h.a hv hu)))
  let Kq : M := Nonlinear.Receiving.cache (-(Lq*G.Cinv))
  let Kf : ActualAnchor.M := ActualAnchor.cache (-(Lf*G'.Cinv))
  have hK : MatrixBinding Kq Kf := cache_binding (hL.mul h.Cinv).neg
  let L2q : M := Nonlinear.Receiving.cache
    (bracket uq G.Z+bracket G.X wq+G.Z*vq*G.X-G.X*vq*G.Z)
  let L2f : ActualAnchor.M := ActualAnchor.cache
    (bracket uf G'.Z+bracket G'.X wf+G'.Z*vf*G'.X-G'.X*vf*G'.Z)
  have hL2 : MatrixBinding L2q L2f := cache_binding
    ((((bracket_binding hu h.Z).add (bracket_binding h.X hw)).add
      ((h.Z.mul hv).mul h.X)).sub ((h.X.mul hv).mul h.Z))
  have hB : MatrixBinding
      (Nonlinear.Receiving.cache (-(Kq*G.D)-
        (if RationalAnchor.moving g then 0 else L2q)))
      (ActualAnchor.cache (-(Kf*G'.D)-
        (if ActualAnchor.moving g then 0 else L2f))) :=
    cache_binding ((hK.mul h.D).neg.sub
      (MatrixBinding.ite (P:=RationalAnchor.moving g=true) MatrixBinding.zero hL2))
  exact entry_binding hK hB i

theorem first_binding {X Z dX dZ : M} {X' Z' dX' dZ' : ActualAnchor.M}
    (hX : MatrixBinding X X') (hZ : MatrixBinding Z Z')
    (hdX : MatrixBinding dX dX') (hdZ : MatrixBinding dZ dZ') :
    MatrixBinding (TransferJacobian.dfirst X Z dX dZ)
      (TransferJacobian.dfirst X' Z' dX' dZ') :=
  (bracket_binding hdX hZ).add (bracket_binding hX hdZ)

theorem second_binding {a b c X Z dX dZ : M}
    {a' b' c' X' Z' dX' dZ' : ActualAnchor.M}
    (ha : MatrixBinding a a') (hb : MatrixBinding b b') (hc : MatrixBinding c c')
    (hX : MatrixBinding X X') (hZ : MatrixBinding Z Z')
    (hdX : MatrixBinding dX dX') (hdZ : MatrixBinding dZ dZ') :
    MatrixBinding (TransferJacobian.dsecond a b c X Z dX dZ)
      (TransferJacobian.dsecond a' b' c' X' Z' dX' dZ') :=
  (((((bracket_binding ha hdZ).add (bracket_binding hdX hc)).add
    ((hdZ.mul hb).mul hX)).add ((hZ.mul hb).mul hdX)).sub
      ((hdX.mul hb).mul hZ)).sub ((hX.mul hb).mul hdZ)

theorem spectral_jacobian_binding {a b c X Z : M} {a' b' c' X' Z' : ActualAnchor.M}
    (ha : MatrixBinding a a') (hb : MatrixBinding b b') (hc : MatrixBinding c c')
    (hX : MatrixBinding X X') (hZ : MatrixBinding Z Z') :
    MatrixBinding (TransferJacobian.jac a b c X Z)
      (TransferJacobian.jac a' b' c' X' Z') := by
  intro i j
  let k : Fin 32 := Fin.ofNat 32 j.val
  have hdx : MatrixBinding
      (if j.val<32 then TransferJacobian.elementary (R:=Rat) 1 k else 0)
      (if j.val<32 then TransferJacobian.elementary (R:=ActualAnchor.F) 1 k else 0) :=
    MatrixBinding.ite (elementary_binding 1 k) MatrixBinding.zero
  have hdz : MatrixBinding
      (if j.val<32 then 0 else TransferJacobian.elementary (R:=Rat) 0 k)
      (if j.val<32 then 0 else TransferJacobian.elementary (R:=ActualAnchor.F) 0 k) :=
    MatrixBinding.ite MatrixBinding.zero (elementary_binding 0 k)
  have h1 := first_binding hX hZ hdx hdz
  have h2 := second_binding ha hb hc hX hZ hdx hdz
  by_cases hi : i.val<32
  · simpa only [TransferJacobian.jac,if_pos hi] using
      h1 (row (Fin.ofNat 32 i.val)) (col 1 (Fin.ofNat 32 i.val))
  · simpa only [TransferJacobian.jac,if_neg hi] using
      h2 (row (Fin.ofNat 32 i.val)) (col 0 (Fin.ofNat 32 i.val))

theorem J_binding {G : RationalAnchor.Group} {G' : ActualAnchor.Group}
    (h : GroupBinding G G') :
    MatrixBinding (RationalAnchor.J G) (ActualAnchor.J G') :=
  cache_binding (spectral_jacobian_binding h.a h.b h.c h.X h.Z)

theorem H_binding (g : Fin 9) {G : RationalAnchor.Group} {G' : ActualAnchor.Group}
    (h : GroupBinding G G') :
    MatrixBinding (RationalAnchor.H g G) (ActualAnchor.H g G') := by
  intro i j
  simpa [RationalAnchor.H,ActualAnchor.H,Array.getD,Fin.isLt] using Hcol_binding g h j i

theorem spectral_pivot_binding (g : Fin 9) :
    MatrixBinding (RationalAnchor.pivot (RationalAnchor.group g))
      (ActualAnchor.pivot (ActualAnchor.group g)) :=
  cache_binding ((J_binding (group_binding g)).submatrix
    ActualAnchor.spectralRows ActualAnchor.spectralCols)

theorem residual_group_binding (g : Fin 9) :
    MatrixBinding (RationalAnchor.Qgroup g) (ActualAnchor.Qgroup g) := by
  have hg := group_binding g
  have hj := J_binding hg
  have hh := H_binding g hg
  have hp := spectral_pivot_binding g
  have hpi := inverse_binding hp (Matrix.ext (ActualAnchor.spectral_pivot_inverse g))
  have hji := cache_binding (hj.submatrix id ActualAnchor.spectralCols)
  have hhs := cache_binding (hh.submatrix ActualAnchor.spectralRows id)
  exact cache_binding (hh.sub (cache_binding ((cache_binding (hji.mul hpi)).mul hhs)))

theorem residual_matrix_binding :
    MatrixBinding RationalAnchor.Q ActualAnchor.Q := by
  intro i j
  have hg : i.val/64<9 := by have := i.isLt; omega
  have hk : i.val%64<64 := Nat.mod_lt _ (by decide)
  let g : Fin 9 := ⟨i.val/64,hg⟩
  let k : Fin 64 := ⟨i.val%64,hk⟩
  have h := residual_group_binding g k j
  simpa [RationalAnchor.Q,ActualAnchor.Q,Array.getD,Fin.isLt,hg,hk,g,k] using h

theorem residual_minor_binding :
    MatrixBinding RationalAnchor.residualMinor ActualAnchor.residualMinor :=
  cache_binding (residual_matrix_binding.submatrix ActualAnchor.minorRows id)

end Brent.Paper2.Residual.RationalAnchorReduction
