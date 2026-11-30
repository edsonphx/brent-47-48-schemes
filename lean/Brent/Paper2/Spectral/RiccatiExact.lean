import Brent.Paper2.Spectral.Riccati

/-! The reverse Riccati product is an exact ring identity. This
strengthens the Laurent-unit argument in the paper: no domain,
Laurent series, or unit assumption on a shifted factor is needed. -/
namespace Brent.Paper2.Spectral
variable {A : Type*} [Ring A]

theorem reverse_linear (k : Aˣ) (T W Um Up b : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (hTW : T*W=(k : A)) (hWT : W*T=(k : A))
    (hL : Um*T-W*b*T+W*Up=(k : A)*b) :
    Up*W-T*b*W+T*Um=(k : A)*b := by
  have h : (k : A)*(Up*W-T*b*W+T*Um-(k : A)*b)=0 := by
    calc
      _ = T*(Um*T-W*b*T+W*Up-(k : A)*b)*W := by
        calc
          _ = (T*W)*Up*W-(T*W)*b*(T*W)+(T*Um)*(T*W)-T*(k : A)*b*W := by
            rw [hTW,← (hk (T*Um)).eq,← (hk T).eq]
            have hb : (k : A)*b*(k : A)=(k : A)*(k : A)*b := by
              rw [mul_assoc,← (hk b).eq,← mul_assoc]
            rw [hb]
            noncomm_ring
          _ = _ := by noncomm_ring
      _ = 0 := by rw [hL,sub_self,mul_zero,zero_mul]
  have hh := congrArg (fun z : A => (↑k⁻¹ : A)*z) h
  rw [← mul_assoc,Units.inv_mul,mul_one,mul_zero] at hh
  exact sub_eq_zero.mp hh

theorem both_riccati_products (k : Aˣ) (chi t b T W Um Up : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (ht : ∀ x : A, Commute t x)
    (hb0 : Commute b Um) (hb1 : Commute b Up)
    (hU : Commute Um Up)
    (hquad : Um*Up=chi+(k : A)*b*b)
    (hTW : T*W=(k : A)) (hWT : W*T=(k : A))
    (hR : T*Um*T-(k : A)*(T*b+b*T)+(k : A)*Up=0) :
    (Um-W*(b+t))*(Up-T*(b+t))=chi+(k : A)*t*t ∧
    (Up-T*(b+t))*(Um-W*(b+t))=chi+(k : A)*t*t := by
  have hL := linear_of_riccati k T W Um Up b hk hWT hR
  have hL' := reverse_linear k T W Um Up b hk hTW hWT hL
  refine ⟨riccati_product _ _ _ _ _ _ _ _ ht hb1 hquad hWT hL,?_⟩
  exact riccati_product _ _ _ _ _ _ _ _ ht hb0 (hU.eq.symm.trans hquad) hTW hL'

/-- Two central evaluations suffice to remove the last factor b+t.
In particular one does not have to invert b or b+1. -/
theorem transfer_from_two_values (a b c X Z : A)
    (hac : Commute a c) (hab : Commute a b) (hbc : Commute b c)
    (hXZ : Commute X Z)
    (h0 : Commute (a-X*b) (c-Z*b))
    (h1 : Commute (a-X*(b+1)) (c-Z*(b+1))) :
    bracket a Z+bracket X c+Z*b*X-X*b*Z=0 := by
  let F := bracket a Z+bracket X c+Z*b*X-X*b*Z
  have hzero := transfer_commutator a b c X Z 0 (fun x => by simp [Commute,SemiconjBy])
    hac hab hbc hXZ
  have hone := transfer_commutator a b c X Z 1 (fun x => by simp [Commute,SemiconjBy])
    hac hab hbc hXZ
  rw [add_zero,bracket_eq_zero_of_commute h0] at hzero
  rw [bracket_eq_zero_of_commute h1] at hone
  change 0= -F*b at hzero
  change 0= -F*(b+1) at hone
  have h : F= -F*b-(-F*(b+1)) := by noncomm_ring
  rw [h,← hzero,← hone,sub_self]

/-- A purely algebraic replacement for the infinity argument in
the spectral graph proof. The scalar half and epsilon are units,
and the two graph shifts are exactly the paper's affine shifts. -/
theorem graph_spectral (k eps two : Aˣ) (chi d alpha a b c X Z T W Um Up : A)
    (hk : ∀ x : A, Commute (k : A) x)
    (he : ∀ x : A, Commute (eps : A) x)
    (htwo : (two : A)=1+1)
    (hd : ∀ x : A, Commute d x)
    (ha : ∀ x : A, Commute alpha x)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hU : Commute Um Up) (hb0 : Commute b Um) (hb1 : Commute b Up)
    (hquad : Um*Up=chi+(k : A)*b*b)
    (hTW : T*W=(k : A)) (hWT : W*T=(k : A))
    (hX : (two : A)*X=T+W)
    (hZ : (two : A)*(eps : A)*(Z+d)=T-W)
    (hUm : Um=a+alpha-(eps : A)*(c+d*b))
    (hUp : Up=a+alpha+(eps : A)*(c+d*b))
    (hR : T*Um*T-(k : A)*(T*b+b*T)+(k : A)*Up=0) :
    bracket X Z=0 ∧ bracket a Z+bracket X c+Z*b*X-X*b*Z=0 := by
  have ht : ∀ x : A, Commute (two : A) x := by
    intro x
    show (two : A)*x=x*(two : A)
    rw [htwo]; noncomm_ring
  have hXc : X=(↑two⁻¹ : A)*(T+W) := by
    rw [← hX,← mul_assoc,Units.inv_mul,one_mul]
  have hZc : Z=(↑eps⁻¹ : A)*(↑two⁻¹ : A)*(T-W)-d := by
    rw [← hZ]
    calc
      _ = (↑eps⁻¹ : A)*((↑two⁻¹ : A)*(two : A))*((eps : A)*(Z+d))-d := by noncomm_ring
      _ = Z := by rw [Units.inv_mul,one_mul,← mul_assoc,Units.inv_mul,one_mul]; abel
  have invCentral (u : Aˣ) (hu : ∀ x : A, Commute (u : A) x) (x : A) :
      Commute (↑u⁻¹ : A) x := by
    show (↑u⁻¹ : A)*x=x*(↑u⁻¹ : A)
    calc
      _ = (↑u⁻¹ : A)*(x*(u : A))*(↑u⁻¹ : A) := by simp [mul_assoc]
      _ = (↑u⁻¹ : A)*((u : A)*x)*(↑u⁻¹ : A) := by rw [(hu x).eq]
      _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]
  have hXZ := affine_graph_commute T W X Z (↑two⁻¹ : A)
    ((↑eps⁻¹ : A)*(↑two⁻¹ : A)) d
    (show Commute T W from hTW.trans hWT.symm)
    (invCentral two ht)
    (fun x => (invCentral eps he x).mul_left (invCentral two ht x))
    hd hXc hZc
  refine ⟨bracket_eq_zero_of_commute hXZ,?_⟩
  have hT : T=X+(eps : A)*(Z+d) := by
    have hh : (two : A)*(T-(X+(eps : A)*(Z+d)))=0 := by
      rw [mul_sub,mul_add,← mul_assoc,hZ,hX,htwo]
      noncomm_ring
    have hh' := congrArg (fun x : A => (↑two⁻¹ : A)*x) hh
    rw [← mul_assoc,Units.inv_mul,one_mul,mul_zero] at hh'
    exact sub_eq_zero.mp hh'
  have hW : W=X-(eps : A)*(Z+d) := by
    rw [hT] at hX
    have hh : (two : A)*X=(1+1)*X := by rw [htwo]
    rw [hh] at hX
    calc
      W = (X+(eps : A)*(Z+d)+W)-(X+(eps : A)*(Z+d)) := by abel
      _ = _ := by rw [← hX]; noncomm_ring
  have comm (t : A) (hcentral : ∀ x : A, Commute t x) :
      Commute (a-X*(b+t)) (c-Z*(b+t)) := by
    let P := a-X*(b+t)
    let Q := c-Z*(b+t)
    let E := (eps : A)
    have hl : Um-W*(b+t)=P+alpha-E*(Q-d*t) := by
      rw [hUm,hW]; dsimp [P,Q,E]; noncomm_ring
    have hr : Up-T*(b+t)=P+alpha+E*(Q-d*t) := by
      rw [hUp,hT]; dsimp [P,Q,E]; noncomm_ring
    obtain ⟨hp,hn⟩ := both_riccati_products k chi t b T W Um Up
      hk hcentral hb0 hb1 hU hquad hTW hWT hR
    rw [hl,hr] at hp hn
    have hdiff :
        (P+alpha-E*(Q-d*t))*(P+alpha+E*(Q-d*t))-
        (P+alpha+E*(Q-d*t))*(P+alpha-E*(Q-d*t))=
          (two : A)*E*bracket P Q := by
      have hdt : Commute (d*t) P := (hd P).mul_left (hcentral P)
      have hEa : Commute E (P+alpha) := (he P).add_right (he alpha)
      have haQ := (ha (Q-d*t)).eq
      unfold bracket
      calc
        _ = (1+1)*((P+alpha)*E*(Q-d*t)-E*(Q-d*t)*(P+alpha)) := by noncomm_ring
        _ = (1+1)*E*((P+alpha)*(Q-d*t)-(Q-d*t)*(P+alpha)) := by
          rw [← hEa.eq]
          noncomm_ring
        _ = (1+1)*E*(P*Q-Q*P) := by
          have h : (P+alpha)*(Q-d*t)-(Q-d*t)*(P+alpha)=P*Q-Q*P := by
            calc
              _ = P*Q-Q*P+(d*t*P-P*(d*t))+(alpha*(Q-d*t)-(Q-d*t)*alpha) := by noncomm_ring
              _ = _ := by rw [hdt.eq,haQ,sub_self,sub_self]; abel
          rw [h]
        _ = _ := by rw [htwo]
    rw [hp,hn,sub_self] at hdiff
    have hz := congrArg (fun x : A => (↑eps⁻¹ : A)*(↑two⁻¹ : A)*x) hdiff
    have hcancel : (↑eps⁻¹ : A)*(↑two⁻¹ : A)*((two : A)*E*bracket P Q)=bracket P Q := by
      dsimp [E]
      simp [mul_assoc]
    rw [hcancel,mul_zero] at hz
    exact sub_eq_zero.mp hz.symm
  exact transfer_from_two_values a b c X Z hac hab hbc hXZ
    (by simpa using comm 0 (fun x => by simp [Commute,SemiconjBy]))
    (comm 1 (fun x => by simp [Commute,SemiconjBy]))

end Brent.Paper2.Spectral
