import Mathlib.Algebra.Group.Commute.Defs

/-! Change a common reference using explicit inverse identities. The
argument is valid in a monoid, so it applies unchanged to matrix jets over
dual numbers. The central inverse numerator is never divided. -/
namespace Brent.Paper2.Nonlinear.CommonReferenceSandwich
variable {S : Type*} [Monoid S]

theorem sandwich_of_common_reference (P U H Hi J A B q : S)
    (hUP : U*P=1) (hPU : P*U=1) (hHiH : Hi*H=1)
    (hHJ : H*J=q) (hq : ∀ T : S, Commute q T)
    (hHA : Commute (H*U) (A*U))
    (hHB : Commute (H*U) (B*U))
    (hAB : Commute (A*U) (B*U)) :
    A*J*B=B*J*A := by
  let W := H*U
  let V := P*Hi
  let C := P*J
  let X := A*U
  let Y := B*U
  have hVW : V*W=1 := by
    calc
      _ = P*(Hi*H)*U := by dsimp [V,W]; simp only [mul_assoc]
      _ = _ := by rw [hHiH,mul_one,hPU]
  have hWC : W*C=q := by
    calc
      _ = H*(U*P)*J := by dsimp [W,C]; simp only [mul_assoc]
      _ = _ := by rw [hUP,mul_one,hHJ]
  have hcentral (T : S) (hT : Commute W T) : Commute C T := by
    show C*T=T*C
    calc
      _ = V*(W*(C*T)) := by rw [← mul_assoc V W (C*T),hVW,one_mul]
      _ = V*(q*T) := by rw [← mul_assoc W C T,hWC]
      _ = V*(T*q) := by rw [(hq T).eq]
      _ = V*(W*(T*C)) := by rw [← mul_assoc W T C,hT.eq,mul_assoc T W C,hWC]
      _ = _ := by rw [← mul_assoc V W (T*C),hVW,one_mul]
  have hx : Commute C X := hcentral X hHA
  have hy : Commute C Y := hcentral Y hHB
  have hz : X*C*Y=Y*C*X := by
    calc
      _ = C*(X*Y) := by rw [← hx.eq,mul_assoc]
      _ = C*(Y*X) := by rw [hAB.eq]
      _ = (C*Y)*X := (mul_assoc C Y X).symm
      _ = _ := by rw [hy.eq]
  have hbind (E F : S) :
      (E*U)*C*(F*U)=(E*J*F)*U := by
    calc
      _ = E*(U*P)*J*F*U := by dsimp [C]; simp only [mul_assoc]
      _ = _ := by rw [hUP,mul_one]
  change (A*U)*C*(B*U)=(B*U)*C*(A*U) at hz
  rw [hbind,hbind] at hz
  have hh := congrArg (fun M : S => M*P) hz
  simpa only [mul_assoc,hUP,mul_one] using hh

end Brent.Paper2.Nonlinear.CommonReferenceSandwich
