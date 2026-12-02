import Brent.Paper2.Spectral.BlockDilation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

/-! Riccati product and transfer commutator calculations.  Scalar symbols
are represented by central algebra-map elements; the matrix variables
need not commute unless a displayed hypothesis requires it. -/
namespace Brent.Paper2.Spectral

section Ring
variable {A : Type*} [Ring A]

theorem bracket_eq_zero_of_commute {a b : A} (h : Commute a b) :
    bracket a b = 0 := sub_eq_zero.mpr h.eq

/-- If W T is the unit scalar k, the Riccati equation for T implies the
linear relation used in the product proof. -/
theorem linear_of_riccati (k : Aˣ) (T W Uminus Uplus b : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (hWT : W*T = (k : A))
    (hR : T*Uminus*T-(k : A)*(T*b+b*T)+(k : A)*Uplus = 0) :
    Uminus*T-W*b*T+W*Uplus = (k : A)*b := by
  have h : (k : A)*(Uminus*T-W*b*T+W*Uplus-(k : A)*b) = 0 := by
    calc
      _ = (W*T)*Uminus*T-(k : A)*(W*T*b+W*b*T)+(k : A)*W*Uplus := by
        rw [hWT]; noncomm_ring
      _ = W*(T*Uminus*T-(k : A)*(T*b+b*T)+(k : A)*Uplus) := by
        calc
          _ = W*T*Uminus*T-(W*(k : A))*(T*b+b*T)+(W*(k : A))*Uplus := by
            rw [← (hk W).eq]; noncomm_ring
          _ = _ := by noncomm_ring
      _ = 0 := by rw [hR,mul_zero]
  have h' := congrArg (fun x : A => (↑k⁻¹ : A)*x) h
  dsimp only at h'
  rw [← mul_assoc,Units.inv_mul,one_mul,mul_zero] at h'
  exact sub_eq_zero.mp h'

/-- Product identity without any diagonalization of X. -/
theorem riccati_product (k chi t b T W Uminus Uplus : A)
    (ht : ∀ x : A, Commute t x)
    (hb : Commute b Uplus)
    (hquad : Uminus*Uplus = chi+k*b*b)
    (hWT : W*T = k)
    (hL : Uminus*T-W*b*T+W*Uplus = k*b) :
    (Uminus-W*(b+t))*(Uplus-T*(b+t)) = chi+k*t*t := by
  let H := b+t
  have hH : H*Uplus = Uplus*H := by
    dsimp [H]
    rw [add_mul,mul_add,hb.eq,(ht Uplus).eq]
  have hWt : W*t*T = t*k := by
    rw [(ht W).eq.symm,mul_assoc,hWT]
  have hkt : t*k = k*t := (ht k).eq
  change (Uminus-W*H)*(Uplus-T*H) = _
  calc
    _ = Uminus*Uplus-Uminus*T*H-W*(H*Uplus)+W*H*T*H := by noncomm_ring
    _ = Uminus*Uplus-(Uminus*T-W*b*T+W*Uplus)*H+W*t*T*H := by
      rw [hH]
      dsimp [H]
      noncomm_ring
    _ = chi+k*b*b-k*b*H+k*t*H := by rw [hquad,hL,hWt,hkt]
    _ = chi+k*t*t := by
      dsimp [H]
      have htb := (ht b).eq
      calc
        _ = chi+k*t*t+k*(t*b-b*t) := by noncomm_ring
        _ = _ := by rw [htb,sub_self,mul_zero,add_zero]

/-- A scalar product becomes a commuting pair when the first factor is
invertible. In the application this is proved after passing to Laurent
series at infinity, not asserted at the marked singular reference. -/
theorem commute_of_unit_product (a : Aˣ) (b c : A)
    (hc : Commute (a : A) c) (h : (a : A)*b = c) :
    b*(a : A) = c := by
  calc
    b*(a : A) = (↑a⁻¹ : A)*((a : A)*b)*(a : A) := by simp [← mul_assoc]
    _ = (↑a⁻¹ : A)*c*(a : A) := by rw [h]
    _ = (↑a⁻¹ : A)*((a : A)*c) := by rw [mul_assoc,hc.eq.symm]
    _ = c := by simp [← mul_assoc]

/-- Transfer commutator expansion; all cancellations are noncommutative. -/
theorem transfer_commutator (a b c X Z t : A)
    (ht : ∀ x : A, Commute t x)
    (hac : Commute a c) (hab : Commute a b) (hbc : Commute b c)
    (hXZ : Commute X Z) :
    bracket (a-X*(b+t)) (c-Z*(b+t)) =
      -(bracket a Z+bracket X c+Z*b*X-X*b*Z)*(b+t) := by
  let H := b+t
  have hHa : H*a = a*H := by
    dsimp [H]
    rw [add_mul,mul_add,hab.eq.symm,(ht a).eq]
  have hHc : H*c = c*H := by
    dsimp [H]
    rw [add_mul,mul_add,hbc.eq,(ht c).eq]
  have hXtZ : X*t*Z = Z*t*X := by
    calc
      _ = t*(X*Z) := by rw [(ht X).eq.symm,mul_assoc]
      _ = t*(Z*X) := by rw [hXZ.eq]
      _ = _ := by rw [← mul_assoc,(ht Z).eq]
  change bracket (a-X*H) (c-Z*H) = _
  unfold bracket
  calc
    _ = a*c-c*a-a*Z*H+Z*(H*a)-X*(H*c)+c*X*H+
        (X*H*Z-Z*H*X)*H := by noncomm_ring
    _ = (-(a*Z-Z*a+X*c-c*X)+X*b*Z-Z*b*X+X*t*Z-Z*t*X)*H := by
      rw [hac.eq,hHa,hHc]
      dsimp [H]
      noncomm_ring
    _ = _ := by rw [hXtZ]; dsimp [H]; noncomm_ring

theorem transfer_equation_of_commutation (a b c X Z t : A)
    (ht : ∀ x : A, Commute t x)
    (hac : Commute a c) (hab : Commute a b) (hbc : Commute b c)
    (hXZ : Commute X Z)
    (hpq : Commute (a-X*(b+t)) (c-Z*(b+t)))
    (hcancel : ∀ x : A, x*(b+t)=0 → x=0) :
    bracket a Z+bracket X c+Z*b*X-X*b*Z = 0 := by
  have h := transfer_commutator a b c X Z t ht hac hab hbc hXZ
  rw [bracket_eq_zero_of_commute hpq] at h
  exact neg_eq_zero.mp (hcancel _ h.symm)

/-- The common-quadric relation and the inverse graph automatically
supply the first transfer commutator. -/
theorem affine_graph_commute (T W X Z α β d : A)
    (hTW : Commute T W)
    (hα : ∀ x : A, Commute α x) (hβ : ∀ x : A, Commute β x)
    (hd : ∀ x : A, Commute d x)
    (hX : X = α*(T+W)) (hZ : Z = β*(T-W)-d) :
    Commute X Z := by
  rw [hX,hZ]
  show α*(T+W)*(β*(T-W)-d) = (β*(T-W)-d)*(α*(T+W))
  have h1 : Commute (T+W) (T-W) := by
    show (T+W)*(T-W) = (T-W)*(T+W)
    calc
      _ = T*T-T*W+W*T-W*W := by noncomm_ring
      _ = T*T+T*W-W*T-W*W := by rw [hTW.eq]; noncomm_ring
      _ = _ := by noncomm_ring
  have h2 : Commute (α*(T+W)) (β*(T-W)) := by
    show α*(T+W)*(β*(T-W)) = β*(T-W)*(α*(T+W))
    calc
      _ = α*((T+W)*β)*(T-W) := by noncomm_ring
      _ = α*(β*(T+W))*(T-W) := by rw [(hβ (T+W)).eq]
      _ = (α*β)*((T+W)*(T-W)) := by noncomm_ring
      _ = (β*α)*((T-W)*(T+W)) := by rw [(hα β).eq,h1.eq]
      _ = β*(α*(T-W))*(T+W) := by noncomm_ring
      _ = β*((T-W)*α)*(T+W) := by rw [(hα (T-W)).eq]
      _ = _ := by noncomm_ring
  exact (h2.sub_right (hd (α*(T+W))).symm).eq

end Ring
end Brent.Paper2.Spectral
