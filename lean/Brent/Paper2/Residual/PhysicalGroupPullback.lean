import Brent.Paper2.Residual.GroupBinding
import Brent.Paper2.Residual.ActualRelativeClosure
import Brent.Paper2.Spectral.FormalGraphRecovery

/-! Exact physical coefficient operator for the 84 shared omissions.
There is one physical error tensor; the nine reference frames act
on it by their actual permutations and slice combinations.
The marked coefficient formula is the rational Hcol construction. -/
namespace Brent.Paper2.Residual.PhysicalGroupPullback
open scoped BigOperators
open Spectral
open RationalAnchor (I omitted parity moving mode)
open TransferJacobian (row col elementary)
open LinearOperators
open CoefficientMatrix

variable {R : Type*} [CommRing R]
abbrev M (R : Type*) := Matrix I I R
abbrev V (R : Type*) := Fin 84 → R
abbrev LM (R : Type*) [CommRing R] := V R →ₗ[R] M R

def errorBasis (j : Fin 84) (k : I) : M R :=
  let n := omitted j
  let l : I := Fin.ofNat 8 (n.val/32)
  let i : Fin 32 := Fin.ofNat 32 n.val
  if k=l then elementary (parity l) i else 0

def permutedBasis (g : Fin 9) (j : Fin 84) (k : I) : M R :=
  fun i l => if mode g=0 then errorBasis j k i l
    else if mode g=1 then errorBasis j l k i
    else errorBasis j l i k

def combinedBasis (g : Fin 9) (W : Matrix (Fin 4) I R)
    (j : Fin 84) (k : Fin 4) : M R :=
  ∑ i : I, W k i • permutedBasis g j i

def errorMap (g : Fin 9) (W : Matrix (Fin 4) I R) (k : Fin 4) : LM R where
  toFun e := ∑ j : Fin 84, e j • combinedBasis g W j k
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

theorem errorMap_single (g : Fin 9) (W : Matrix (Fin 4) I R)
    (k : Fin 4) (j : Fin 84) :
    errorMap g W k (Pi.single j 1)=combinedBasis g W j k := by
  classical
  simp [errorMap,Pi.single_apply,ite_smul]

def entries (i : Fin 64) : Fin 2 × I × I :=
  let j := Fin.ofNat 32 i.val
  if i.val<32 then (0,row j,col 1 j) else (1,row j,col 0 j)

/-- C is the actual bottom-left block in an ordinary group and
its divided value C/h in a moving-donor group. -/
structure Data (R : Type*) [CommRing R] where
  W : Matrix (Fin 4) I R
  Y : (M R)ˣ
  a : M R
  b : M R
  c : M R
  X : M R
  Z : M R
  C : (M R)ˣ
  D : M R

def da (g : Fin 9) (d : Data R) : LM R :=
  normalization d.a d.Y (errorMap g d.W 1) (errorMap g d.W 0)
def db (g : Fin 9) (d : Data R) : LM R :=
  normalization d.b d.Y (errorMap g d.W 2) (errorMap g d.W 0)
def dc (g : Fin 9) (d : Data R) : LM R :=
  normalization d.c d.Y (errorMap g d.W 3) (errorMap g d.W 0)

def numerator (g : Fin 9) (d : Data R) (h : R) (e : V R) : LM R :=
  first d.a d.b (d.c+h • dc g d e) (d.a+h • da g d e)
    (d.b+h • db g d e) d.X d.Z (da g d) (db g d) (dc g d)

def second (g : Fin 9) (d : Data R) : LM R :=
  LinearOperators.transfer d.X d.Z (da g d) (db g d) (dc g d)

noncomputable def H (g : Fin 9) (d : Data R) (h : R) (e : V R) :
    Matrix (Fin 64) (Fin 84) R :=
  let N := numerator g d h e
  let E := second g d
  matrix (ordinaryFirst N d.C)
    (if moving g then movingSecond h N E d.C d.D
      else ordinarySecond N E d.C d.D) entries

def f (d : Data R) : Fin 64 → R :=
  GroupBinding.entries (bracket d.X d.Z)
    (CommutatorVariation.transfer d.a d.b d.c d.X d.Z) entries

theorem normalization_eq (g : Fin 9) (d : Data R) (h : R)
    (e : V R) (Y₀ Y₁ Y₂ Y₃ : M R)
    (hY : (d.Y : M R)=Y₀+h • errorMap g d.W 0 e)
    (h₁ : Y₁=d.a*Y₀) (h₂ : Y₂=d.b*Y₀) (h₃ : Y₃=d.c*Y₀) :
    (Y₁+h • errorMap g d.W 1 e)*(↑d.Y⁻¹ : M R)=d.a+h • da g d e ∧
    (Y₂+h • errorMap g d.W 2 e)*(↑d.Y⁻¹ : M R)=d.b+h • db g d e ∧
    (Y₃+h • errorMap g d.W 3 e)*(↑d.Y⁻¹ : M R)=d.c+h • dc g d e := by
  refine ⟨?_,?_,?_⟩ <;>
    first
    | exact NormalizedTotal.normalized_difference h d.a Y₀ Y₁ _ _ d.Y h₁ hY
    | exact NormalizedTotal.normalized_difference h d.b Y₀ Y₂ _ _ d.Y h₂ hY
    | exact NormalizedTotal.normalized_difference h d.c Y₀ Y₃ _ _ d.Y h₃ hY

/-- The exact pullback is obtained from the two perturbed block
equations. Neither residual vector nor moving block is linearized
or truncated in h. -/
theorem pullback [IsDomain R] (g : Fin 9) (d : Data R) (h : R) (hh : h≠0)
    (e : V R)
    (hab : Commute d.a d.b) (hac : Commute d.a d.c) (hbc : Commute d.b d.c)
    (Cact : M R)
    (hC : Cact=if moving g then h • (d.C : M R) else ↑d.C)
    (h1 : bracket (d.a+h • da g d e) (d.c+h • dc g d e)+
      bracket d.X d.Z*Cact-
      d.X*bracket (d.b+h • db g d e) (d.c+h • dc g d e)+
      d.Z*bracket (d.b+h • db g d e) (d.a+h • da g d e)=0)
    (h2 : CommutatorVariation.transfer (d.a+h • da g d e)
      (d.b+h • db g d e) (d.c+h • dc g d e) d.X d.Z+
      bracket d.X d.Z*d.D=0) :
    ∀ i, f d i=MixedStack.scaleFor h moving g*(H g d h e).mulVec e i := by
  obtain ⟨hn,he⟩ := CommutatorVariation.perturbed_equations
    d.a d.b d.c (da g d e) (db g d e) (dc g d e) d.X d.Z Cact d.D h
    hab hac hbc h1 h2
  rw [← first_apply d.a d.b d.c d.X d.Z h (da g d) (db g d) (dc g d) e] at hn
  rw [← transfer_apply d.X d.Z (da g d) (db g d) (dc g d) e] at he
  change bracket d.X d.Z*Cact=h • numerator g d h e e at hn
  change CommutatorVariation.transfer d.a d.b d.c d.X d.Z+
    bracket d.X d.Z*d.D= -(h • second g d e) at he
  by_cases hm : moving g=true
  · have hC' : Cact=h • (d.C : M R) := by simpa [hm] using hC
    rw [hC'] at hn
    have hbind := GroupBinding.moving h hh d.X d.Z
      (CommutatorVariation.transfer d.a d.b d.c d.X d.Z) d.D
      (numerator g d h e) (second g d) d.C e entries hn he
    simpa [H,f,MixedStack.scaleFor,hm] using hbind
  · have hC' : Cact=(d.C : M R) := by simpa [hm] using hC
    rw [hC'] at hn
    have hbind := GroupBinding.ordinary h d.X d.Z
      (CommutatorVariation.transfer d.a d.b d.c d.X d.Z) d.D
      (numerator g d h e) (second g d) d.C e entries hn he
    simpa [H,f,MixedStack.scaleFor,hm] using hbind

/-- This is the data binding needed at the rational mark, including
the divided inverse C^-1 in the moving groups. -/
structure AtMark (mark : R →+* Rat) (g : Fin 9) (d : Data R) : Prop where
  W : d.W.map mark=RationalAnchor.W g
  Yinv : (↑d.Y⁻¹ : M R).map mark=(RationalAnchor.group g).Yinv
  a : d.a.map mark=(RationalAnchor.group g).a
  b : d.b.map mark=(RationalAnchor.group g).b
  c : d.c.map mark=(RationalAnchor.group g).c
  X : d.X.map mark=(RationalAnchor.group g).X
  Z : d.Z.map mark=(RationalAnchor.group g).Z
  Cinv : (↑d.C⁻¹ : M R).map mark=(RationalAnchor.group g).Cinv
  D : d.D.map mark=(RationalAnchor.group g).D

end Brent.Paper2.Residual.PhysicalGroupPullback
