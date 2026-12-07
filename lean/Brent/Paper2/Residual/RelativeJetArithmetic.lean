import Brent.Paper2.Residual.RelativeSourceJets

/-! First-order calculus for regular fraction-field expressions.
All lifts are unique by the injectivity of the actual formal
ring embedding. In particular, the derivative is independent
of the proof of regularity used to construct a lift.

For a vanishing factor A, d(AB)=d(A)B(0): the first receiver
observable can be differentiated without differentiating the
receiving cubic, the inverse frame, or the eta correction. -/
namespace Brent.Paper2.Residual.RelativeJetArithmetic
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeSourceJets (jet first)
noncomputable section

def d (j : Fin 3) {x : K} {q : Rat} (h : At ctx x q) : Rat :=
  first j (RegularAt.lift ctx h)

theorem lift_eq {x : K} {q r : Rat}
    (h : At ctx x q) (h' : At ctx x r) :
    RegularAt.lift ctx h=RegularAt.lift ctx h' :=
  RegularAt.lift_unique ctx h _ (RegularAt.lift_emb ctx h')

theorem d_congr (j : Fin 3) {x y : K} {q r : Rat}
    (h : At ctx x q) (h' : At ctx y r) (he : x=y) :
    d j h=d j h' := by
  subst y
  exact congrArg (first j) (lift_eq h h')

theorem d_of_series (j : Fin 3) (x : Source) {q : Rat}
    (h : At ctx (ctx.emb x) q) : d j h=first j x := by
  unfold d
  rw [RegularAt.lift_unique ctx h x rfl]

theorem d_zero (j : Fin 3) : d j (RegularAt.zero ctx)=0 := by
  rw [d_of_series j 0]
  simp [RelativeSourceJets.first]

theorem d_one (j : Fin 3) : d j (RegularAt.one ctx)=0 := by
  rw [d_of_series j 1]
  simp [RelativeSourceJets.first]

theorem d_nat (j : Fin 3) (n : Nat) : d j (RegularAt.nat ctx n)=0 := by
  have he : ctx.emb (C (n : Rat))=(n : K) := by simp [ctx]
  have hh : RegularAt.lift ctx (RegularAt.nat ctx n)=C (n : Rat) :=
    RegularAt.lift_unique ctx _ _ he
  simp [d,hh,RelativeSourceJets.first,RelativeSourceJets.jet_C]

theorem d_add (j : Fin 3) {x y : K} {q r : Rat}
    (hx : At ctx x q) (hy : At ctx y r) :
    d j (RegularAt.add ctx hx hy)=d j hx+d j hy := by
  have h := RegularAt.lift_unique ctx (RegularAt.add ctx hx hy)
    (RegularAt.lift ctx hx+RegularAt.lift ctx hy)
    (by rw [map_add,RegularAt.lift_emb,RegularAt.lift_emb])
  simp only [d,h,RelativeSourceJets.first,map_add,TrivSqZeroExt.snd_add]

theorem d_neg (j : Fin 3) {x : K} {q : Rat} (hx : At ctx x q) :
    d j (RegularAt.neg ctx hx)=-d j hx := by
  have h := RegularAt.lift_unique ctx (RegularAt.neg ctx hx)
    (-RegularAt.lift ctx hx) (by rw [map_neg,RegularAt.lift_emb])
  simp only [d,h,RelativeSourceJets.first,map_neg,TrivSqZeroExt.snd_neg]

theorem d_sub (j : Fin 3) {x y : K} {q r : Rat}
    (hx : At ctx x q) (hy : At ctx y r) :
    d j (RegularAt.sub ctx hx hy)=d j hx-d j hy := by
  have h := RegularAt.lift_unique ctx (RegularAt.sub ctx hx hy)
    (RegularAt.lift ctx hx-RegularAt.lift ctx hy)
    (by rw [map_sub,RegularAt.lift_emb,RegularAt.lift_emb])
  simp only [d,h,RelativeSourceJets.first,map_sub,TrivSqZeroExt.snd_sub]

theorem d_mul (j : Fin 3) {x y : K} {q r : Rat}
    (hx : At ctx x q) (hy : At ctx y r) :
    d j (RegularAt.mul ctx hx hy)=q*d j hy+d j hx*r := by
  have h := RegularAt.lift_unique ctx (RegularAt.mul ctx hx hy)
    (RegularAt.lift ctx hx*RegularAt.lift ctx hy)
    (by rw [map_mul,RegularAt.lift_emb,RegularAt.lift_emb])
  simp only [d,h,RelativeSourceJets.first,map_mul,DualNumber.snd_mul,
    RelativeSourceJets.jet_fst,← show ctx.mark=MvPowerSeries.constantCoeff from rfl,
    RegularAt.lift_mark]
  ring

theorem d_inv (j : Fin 3) {x : K} {q : Rat}
    (hx : At ctx x q) (hq : q≠0) :
    d j (RegularAt.inv ctx hx hq)= -d j hx/q^2 := by
  have hn := RelativeGraphSource.ne_of_regular hx hq
  have he := d_congr j (RegularAt.mul ctx hx (RegularAt.inv ctx hx hq))
    (RegularAt.one ctx) (mul_inv_cancel₀ hn)
  rw [d_mul,d_one] at he
  apply (eq_div_iff (pow_ne_zero 2 hq)).mpr
  calc
    _ = q*(q*d j (RegularAt.inv ctx hx hq)) := by ring
    _ = q*(-d j hx*q⁻¹) := by rw [show q*d j (RegularAt.inv ctx hx hq)=
      -d j hx*q⁻¹ by linarith]
    _ = -d j hx := by field_simp [hq]

theorem d_div (j : Fin 3) {x y : K} {q r : Rat}
    (hx : At ctx x q) (hy : At ctx y r) (hr : r≠0) :
    d j (RegularAt.div ctx hx hy hr)=(d j hx*r-q*d j hy)/r^2 := by
  rw [d_congr j _ (RegularAt.mul ctx hx (RegularAt.inv ctx hy hr)) (div_eq_mul_inv x y),
    d_mul,d_inv]
  field_simp [hr]
  ring

def dmat (j : Fin 3) {I J : Type*} {A : Matrix I J K} {A₀ : Matrix I J Rat}
    (h : MatAt ctx A A₀) : Matrix I J Rat := fun i k => d j (h i k)

theorem dmat_congr (j : Fin 3) {I J : Type*}
    {A B : Matrix I J K} {A₀ B₀ : Matrix I J Rat}
    (hA : MatAt ctx A A₀) (hB : MatAt ctx B B₀) (he : A=B) :
    dmat j hA=dmat j hB := by
  ext i k
  exact d_congr j (hA i k) (hB i k) (congrFun (congrFun he i) k)

theorem dmat_add (j : Fin 3) {I J : Type*}
    {A B : Matrix I J K} {A₀ B₀ : Matrix I J Rat}
    (hA : MatAt ctx A A₀) (hB : MatAt ctx B B₀) :
    dmat j (RegularAt.matrix_add ctx hA hB)=dmat j hA+dmat j hB :=
  Matrix.ext fun i k => d_add j (hA i k) (hB i k)

theorem dmat_sub (j : Fin 3) {I J : Type*}
    {A B : Matrix I J K} {A₀ B₀ : Matrix I J Rat}
    (hA : MatAt ctx A A₀) (hB : MatAt ctx B B₀) :
    dmat j (RegularAt.matrix_sub ctx hA hB)=dmat j hA-dmat j hB :=
  Matrix.ext fun i k => d_sub j (hA i k) (hB i k)

theorem dmat_smul (j : Fin 3) {I J : Type*}
    {x : K} {q : Rat} {A : Matrix I J K} {A₀ : Matrix I J Rat}
    (hx : At ctx x q) (hA : MatAt ctx A A₀) :
    dmat j (RegularAt.matrix_smul ctx hx hA)=q • dmat j hA+d j hx • A₀ :=
  Matrix.ext fun i k => d_mul j hx (hA i k)

theorem d_sum_univ (j : Fin 3) {I : Type*} [Fintype I]
    (x : I → K) (q : I → Rat) (h : ∀ i, At ctx (x i) (q i)) :
    d j (RegularAt.sum ctx Finset.univ x q (fun i _ => h i))=
      ∑ i,d j (h i) := by
  classical
  let z : I → Source := fun i => RegularAt.lift ctx (h i)
  have he : ctx.emb (∑ i,z i)=∑ i,x i := by
    simp [z,map_sum,RegularAt.lift_emb]
  have hsum := RegularAt.lift_unique ctx
    (RegularAt.sum ctx Finset.univ x q (fun i _ => h i)) (∑ i,z i) he
  simp [d,hsum,RelativeSourceJets.first,map_sum,z]

theorem dmat_mul (j : Fin 3) {I J L : Type*} [Fintype J]
    {A : Matrix I J K} {B : Matrix J L K}
    {A₀ : Matrix I J Rat} {B₀ : Matrix J L Rat}
    (hA : MatAt ctx A A₀) (hB : MatAt ctx B B₀) :
    dmat j (RegularAt.matrix_mul ctx hA hB)=
      A₀*dmat j hB+dmat j hA*B₀ := by
  ext i k
  have hh := d_congr j (RegularAt.matrix_mul ctx hA hB i k)
    (RegularAt.sum ctx Finset.univ _ _
      (fun l _ => RegularAt.mul ctx (hA i l) (hB l k))) (Matrix.mul_apply A B i k)
  rw [dmat,hh,d_sum_univ]
  simp only [d_mul,Matrix.add_apply,Matrix.mul_apply,dmat,Finset.sum_add_distrib]

theorem dmat_zero (j : Fin 3) {I J : Type*} :
    dmat j (RegularAt.matrix_zero ctx (I:=I) (J:=J))=0 :=
  Matrix.ext fun i k => d_zero j

theorem dmat_one (j : Fin 3) {I : Type*} [DecidableEq I] :
    dmat j (RegularAt.matrix_one ctx (I:=I))=0 := by
  ext i k
  by_cases h : i=k
  · exact (d_congr j _ (RegularAt.one ctx) (by simp [Matrix.one_apply,h])).trans (d_one j)
  · exact (d_congr j _ (RegularAt.zero ctx) (by simp [Matrix.one_apply,h])).trans (d_zero j)

/-- Derivative of an actual invertible matrix, in the marked field.
No differentiation of the executable Gaussian algorithm is needed. -/
theorem dmat_inv (j : Fin 3) {n : Nat}
    {A : Matrix (Fin n) (Fin n) K} {A₀ : Matrix (Fin n) (Fin n) Rat}
    (hA : MatAt ctx A A₀) (hd : A₀.det≠0) :
    dmat j (RegularAt.matrix_inv ctx hA hd)=
      -(Receiving.inv A₀*dmat j hA*Receiving.inv A₀) := by
  have hAn : A.det≠0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx hA hd)).ne_zero
  let hI := RegularAt.matrix_inv ctx hA hd
  have he := dmat_congr j (RegularAt.matrix_mul ctx hA hI)
    (RegularAt.matrix_one ctx) (Receiving.inv_right A hAn)
  rw [dmat_mul,dmat_one] at he
  have hz := congrArg (fun M => Receiving.inv A₀*M) he
  rw [Matrix.mul_add,← Matrix.mul_assoc,Receiving.inv_left A₀ hd,
    Matrix.one_mul,Matrix.mul_zero] at hz
  exact eq_neg_of_add_eq_zero_left (by simpa [Matrix.mul_assoc] using hz)

/-- Vanishing-factor derivative. This is the critical simplification
for the first upper receiver slice at the relative anchor. -/
theorem dmat_mul_zero_left (j : Fin 3) {I J L : Type*} [Fintype J]
    {A : Matrix I J K} {B : Matrix J L K} {B₀ : Matrix J L Rat}
    (hA : MatAt ctx A 0) (hB : MatAt ctx B B₀) :
    dmat j (RegularAt.matrix_mul ctx hA hB)=dmat j hA*B₀ := by
  rw [dmat_mul,Matrix.zero_mul,zero_add]

end
end Brent.Paper2.Residual.RelativeJetArithmetic
