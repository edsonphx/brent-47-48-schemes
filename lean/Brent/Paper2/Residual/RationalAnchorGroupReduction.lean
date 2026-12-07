import Brent.Paper2.Residual.RationalAnchorGroupData
import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Brent.Paper2.Residual.RationalReductionMatrixOperations

/-! Structural reduction of the original nine physical reference groups.
The original normal and velocity inputs are reused exactly. Each inverse is
transported using its established modular left-inverse certificate. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
open RationalReduction
open RationalAnchor (I M Slices)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem cache_binding {m n : Nat}
    {A : Matrix (Fin m) (Fin n) Rat}
    {B : Matrix (Fin m) (Fin n) ActualAnchor.F}
    (h : MatrixBinding A B) :
    MatrixBinding (Nonlinear.Receiving.cache A) (ActualAnchor.cache B) := by
  simpa only [Nonlinear.Receiving.cache_eq,ActualAnchor.cache_eq] using h

theorem inverse_binding {n : Nat}
    {A : Matrix (Fin n) (Fin n) Rat}
    {B : Matrix (Fin n) (Fin n) ActualAnchor.F}
    (h : MatrixBinding A B) (hB : ActualAnchor.inverse B*B=1) :
    MatrixBinding (RationalAnchor.inverse A) (ActualAnchor.inverse B) := by
  simpa only [RationalAnchor.inverse,Nonlinear.Receiving.inv,
    Nonlinear.Receiving.cache_eq] using h.certified_inverse hB

theorem permute_binding (m : Nat) {t : Slices} {u : ActualAnchor.Slices}
    (h : ∀ k, MatrixBinding (t k) (u k)) :
    ∀ k, MatrixBinding (RationalAnchor.permute m t k) (ActualAnchor.permute m u k) := by
  intro k i j
  by_cases h0 : m=0
  · simpa only [RationalAnchor.permute,ActualAnchor.permute,if_pos h0] using h k i j
  · by_cases h1 : m=1
    · simpa only [RationalAnchor.permute,ActualAnchor.permute,if_neg h0,if_pos h1]
        using h j k i
    · simpa only [RationalAnchor.permute,ActualAnchor.permute,if_neg h0,if_neg h1]
        using h j i k

theorem combine_binding (g : Fin 9) {t : Slices} {u : ActualAnchor.Slices}
    (h : ∀ k, MatrixBinding (t k) (u k)) (k : Fin 4) :
    MatrixBinding (RationalAnchor.combine g t k) (ActualAnchor.combine g u k) := by
  exact cache_binding (matrix_sum_smul_binding
    (RationalAnchor.W g k) (ActualAnchor.W g k)
    (RationalAnchor.permute (RationalAnchor.mode g) t)
    (ActualAnchor.permute (ActualAnchor.mode g) u)
    (RationalAnchor.W_binding g k) (permute_binding (RationalAnchor.mode g) h))

theorem total_slice_binding (g : Fin 9) (l : Fin 2) (k : Fin 4) :
    MatrixBinding (RationalAnchor.tt g l k) (ActualAnchor.tt g l k) :=
  combine_binding g (slice_binding l) k

theorem normal_receiver_binding (k : I) :
    MatrixBinding (RationalAnchor.normalReceiver k) (ActualAnchor.normalReceiver k) := by
  by_cases h : k.val<4
  · simpa only [RationalAnchor.normalReceiver,ActualAnchor.normalReceiver,dif_pos h]
      using RationalAnchor.velocity_binding 0 ⟨k.val,h⟩
  · simpa only [RationalAnchor.normalReceiver,ActualAnchor.normalReceiver,dif_neg h]
      using (MatrixBinding.zero (p:=3943) (ι:=I) (κ:=I))

theorem regular_receiver_binding (g : Fin 9) (k : Fin 4) :
    MatrixBinding (RationalAnchor.regularReceiver g k) (ActualAnchor.regularReceiver g k) := by
  have hc := combine_binding g normal_receiver_binding k
  have ht := total_slice_binding g 0 k
  have hcols : MatrixBinding
      (fun (i j : I) => if j.val<4 then RationalAnchor.combine g RationalAnchor.normalReceiver k i j
        else RationalAnchor.tt g 0 k i j)
      (fun (i j : I) => if j.val<4 then ActualAnchor.combine g ActualAnchor.normalReceiver k i j
        else ActualAnchor.tt g 0 k i j) := by
    intro i j
    by_cases h : j.val<4
    · simpa only [if_pos h] using hc i j
    · simpa only [if_neg h] using ht i j
  exact MatrixBinding.ite (P:=g=1) (RationalAnchor.velocity_binding 0 k)
    (MatrixBinding.ite (P:=g=2) (RationalAnchor.velocity_binding 1 k)
      (MatrixBinding.ite (P:=RationalAnchor.mode g=0) ht hcols))

structure GroupBinding (G : RationalAnchor.Group) (H : ActualAnchor.Group) : Prop where
  Yinv : MatrixBinding G.Yinv H.Yinv
  Rinv : MatrixBinding G.Rinv H.Rinv
  Sinv : MatrixBinding G.Sinv H.Sinv
  Binv : MatrixBinding G.Binv H.Binv
  Cinv : MatrixBinding G.Cinv H.Cinv
  Y : ∀ k, MatrixBinding (G.Y k) (H.Y k)
  R : ∀ k, MatrixBinding (G.R k) (H.R k)
  S : ∀ k, MatrixBinding (G.S k) (H.S k)
  a : MatrixBinding G.a H.a
  b : MatrixBinding G.b H.b
  c : MatrixBinding G.c H.c
  X : MatrixBinding G.X H.X
  Z : MatrixBinding G.Z H.Z
  C : MatrixBinding G.C H.C
  D : MatrixBinding G.D H.D
  B : MatrixBinding G.B H.B

/-- All sixteen fields of the unchanged group constructor reduce to the
original modular constructor, with all denominators justified. -/
theorem group_binding (g : Fin 9) :
    GroupBinding (RationalAnchor.group g) (ActualAnchor.group g) := by
  let Yq (k : Fin 4) : M := Nonlinear.Receiving.cache
    (RationalAnchor.tt g 0 k+RationalAnchor.tt g 1 k)
  let Yf (k : Fin 4) : ActualAnchor.M := ActualAnchor.cache
    (ActualAnchor.tt g 0 k+ActualAnchor.tt g 1 k)
  let Rq : Fin 4 → M := RationalAnchor.regularReceiver g
  let Rf : Fin 4 → ActualAnchor.M := ActualAnchor.regularReceiver g
  let Sq : Fin 4 → M := RationalAnchor.tt g 1
  let Sf : Fin 4 → ActualAnchor.M := ActualAnchor.tt g 1
  have hY (k : Fin 4) : MatrixBinding (Yq k) (Yf k) :=
    cache_binding ((total_slice_binding g 0 k).add (total_slice_binding g 1 k))
  have hR (k : Fin 4) : MatrixBinding (Rq k) (Rf k) := regular_receiver_binding g k
  have hS (k : Fin 4) : MatrixBinding (Sq k) (Sf k) := total_slice_binding g 1 k
  have hYiLeft : ActualAnchor.inverse (Yf 0)*Yf 0=1 :=
    Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).1)
  have hRiLeft : ActualAnchor.inverse (Rf 0)*Rf 0=1 :=
    Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.1)
  have hSiLeft : ActualAnchor.inverse (Sf 0)*Sf 0=1 :=
    Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.1)
  have hYi := inverse_binding (hY 0) hYiLeft
  have hRi := inverse_binding (hR 0) hRiLeft
  have hSi := inverse_binding (hS 0) hSiLeft
  let Aq (k : Fin 4) : M := Nonlinear.Receiving.cache (Yq k*RationalAnchor.inverse (Yq 0))
  let Af (k : Fin 4) : ActualAnchor.M := ActualAnchor.cache (Yf k*ActualAnchor.inverse (Yf 0))
  let Fq (k : Fin 4) : M := Nonlinear.Receiving.cache (Rq k*RationalAnchor.inverse (Rq 0))
  let Ff (k : Fin 4) : ActualAnchor.M := ActualAnchor.cache (Rf k*ActualAnchor.inverse (Rf 0))
  let Hq (k : Fin 4) : M := Nonlinear.Receiving.cache (Sq k*RationalAnchor.inverse (Sq 0))
  let Hf (k : Fin 4) : ActualAnchor.M := ActualAnchor.cache (Sf k*ActualAnchor.inverse (Sf 0))
  let Bq (k : Fin 4) : M := Nonlinear.Receiving.cache (Fq k-Hq k)
  let Bf (k : Fin 4) : ActualAnchor.M := ActualAnchor.cache (Ff k-Hf k)
  have hA (k : Fin 4) : MatrixBinding (Aq k) (Af k) := cache_binding ((hY k).mul hYi)
  have hF (k : Fin 4) : MatrixBinding (Fq k) (Ff k) := cache_binding ((hR k).mul hRi)
  have hH (k : Fin 4) : MatrixBinding (Hq k) (Hf k) := cache_binding ((hS k).mul hSi)
  have hB (k : Fin 4) : MatrixBinding (Bq k) (Bf k) := cache_binding ((hF k).sub (hH k))
  have hBiLeft : ActualAnchor.inverse (Bf 2)*Bf 2=1 :=
    Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.2.1)
  have hBi := inverse_binding (hB 2) hBiLeft
  let Uq : M := Nonlinear.Receiving.cache
    ((if RationalAnchor.moving g then Rq 0 else RationalAnchor.tt g 0 0)*
      RationalAnchor.inverse (Yq 0))
  let Uf : ActualAnchor.M := ActualAnchor.cache
    ((if ActualAnchor.moving g then Rf 0 else ActualAnchor.tt g 0 0)*
      ActualAnchor.inverse (Yf 0))
  have hU : MatrixBinding Uq Uf := cache_binding
    ((MatrixBinding.ite (P:=RationalAnchor.moving g=true) (hR 0)
      (total_slice_binding g 0 0)).mul hYi)
  let Vq : M := if RationalAnchor.moving g then 1 else Nonlinear.Receiving.cache (1-Uq)
  let Vf : ActualAnchor.M := if ActualAnchor.moving g then 1 else ActualAnchor.cache (1-Uf)
  have hV : MatrixBinding Vq Vf := MatrixBinding.ite
    (P:=RationalAnchor.moving g=true) MatrixBinding.one
    (cache_binding (MatrixBinding.one.sub hU))
  let Cq : M := Nonlinear.Receiving.cache (Bq 2*(Vq*Fq 2*Uq-Uq*Hq 2*Vq))
  let Cf : ActualAnchor.M := ActualAnchor.cache (Bf 2*(Vf*Ff 2*Uf-Uf*Hf 2*Vf))
  have hC : MatrixBinding Cq Cf := cache_binding
    ((hB 2).mul (((hV.mul (hF 2)).mul hU).sub ((hU.mul (hH 2)).mul hV)))
  have hCiLeft : ActualAnchor.inverse Cf*Cf=1 :=
    Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.2.2)
  have hCi := inverse_binding hC hCiLeft
  have hD : MatrixBinding
      (Nonlinear.Receiving.cache (Bq 2*
        (if RationalAnchor.moving g then Fq 2 else Vq*Fq 2+Uq*Hq 2)*
          RationalAnchor.inverse (Bq 2)))
      (ActualAnchor.cache (Bf 2*
        (if ActualAnchor.moving g then Ff 2 else Vf*Ff 2+Uf*Hf 2)*
          ActualAnchor.inverse (Bf 2))) :=
    cache_binding (((hB 2).mul (MatrixBinding.ite
      (P:=RationalAnchor.moving g=true) (hF 2)
      ((hV.mul (hF 2)).add (hU.mul (hH 2))))).mul hBi)
  exact {
    Yinv := hYi, Rinv := hRi, Sinv := hSi, Binv := hBi, Cinv := hCi
    Y := hY, R := hR, S := hS
    a := hA 1, b := hA 2, c := hA 3
    X := cache_binding ((hB 1).mul hBi)
    Z := cache_binding ((hB 3).mul hBi)
    C := hC, D := hD, B := hB 2 }

theorem inverse_left_from_binding {n : Nat}
    {A : Matrix (Fin n) (Fin n) Rat}
    {B L : Matrix (Fin n) (Fin n) ActualAnchor.F}
    (h : MatrixBinding A B) (hL : L*B=1) :
    RationalAnchor.inverse A*A=1 :=
  Nonlinear.Receiving.inv_left A
    (det_nonzero_of_binding A B h (Matrix.det_ne_zero_of_left_inverse hL))

end Brent.Paper2.Residual.RationalAnchorReduction

namespace Brent.Paper2.Residual.RationalAnchor
open RationalAnchorReduction
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_inverses : ∀ g : Fin 9, ∀ i j : I,
    let G := group g
    (G.Yinv*G.Y 0) i j=(1 : M) i j ∧
    (G.Rinv*G.R 0) i j=(1 : M) i j ∧
    (G.Sinv*G.S 0) i j=(1 : M) i j ∧
    (G.Binv*G.B) i j=(1 : M) i j ∧
    (G.Cinv*G.C) i j=(1 : M) i j := by
  intro g i j
  have h := group_binding g
  have hY : (group g).Yinv*(group g).Y 0=1 :=
    inverse_left_from_binding (h.Y 0)
      (show (ActualAnchor.group g).Yinv*(ActualAnchor.group g).Y 0=1 from
        Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).1))
  have hR : (group g).Rinv*(group g).R 0=1 :=
    inverse_left_from_binding (h.R 0)
      (show (ActualAnchor.group g).Rinv*(ActualAnchor.group g).R 0=1 from
        Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.1))
  have hS : (group g).Sinv*(group g).S 0=1 :=
    inverse_left_from_binding (h.S 0)
      (show (ActualAnchor.group g).Sinv*(ActualAnchor.group g).S 0=1 from
        Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.1))
  have hB : (group g).Binv*(group g).B=1 :=
    inverse_left_from_binding h.B
      (show (ActualAnchor.group g).Binv*(ActualAnchor.group g).B=1 from
        Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.2.1))
  have hC : (group g).Cinv*(group g).C=1 :=
    inverse_left_from_binding h.C
      (show (ActualAnchor.group g).Cinv*(ActualAnchor.group g).C=1 from
        Matrix.ext (fun i j => (ActualAnchor.reference_inverses g i j).2.2.2.2))
  exact ⟨congrFun (congrFun hY i) j,congrFun (congrFun hR i) j,
    congrFun (congrFun hS i) j,congrFun (congrFun hB i) j,
    congrFun (congrFun hC i) j⟩

end Brent.Paper2.Residual.RationalAnchor
