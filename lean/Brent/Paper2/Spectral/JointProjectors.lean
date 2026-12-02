import Brent.Paper2.Spectral.GraphOperators
import Brent.Paper2.Spectral.AdicRoot

/-! Simultaneous projectors for the two commuting involutions in
the relative graph construction. They are polynomial expressions
and therefore lift with the target and quadric parameters. -/
namespace Brent.Paper2.Spectral.JointProjectors
open scoped BigOperators

section Algebra
variable {A : Type*} [Ring A]
abbrev Label := Bool × Bool

def side (e : A) (i : Bool) : A := if i then e else 1-e
def P (e f : A) (j : Label) : A := side e j.1*side f j.2

theorem side_mul (e : A) (he : e*e=e) (i j : Bool) :
    side e i*side e j=if i=j then side e i else 0 := by
  cases i <;> cases j <;> simp [side]
  · calc
      _ = 1-e-e+e*e := by noncomm_ring
      _ = _ := by rw [he]; abel
  · rw [sub_mul,one_mul,he,sub_self]
  · rw [mul_sub,mul_one,he,sub_self]
  · exact he

theorem side_commute (e f : A) (hef : Commute e f) (i j : Bool) :
    Commute (side e i) (side f j) := by
  show side e i*side f j=side f j*side e i
  cases i <;> cases j <;> simp only [side,if_true,if_false,Bool.false_eq_true]
  · calc
      _ = 1-e-f+e*f := by noncomm_ring
      _ = _ := by rw [hef.eq]; noncomm_ring
  · calc
      _ = f-e*f := by noncomm_ring
      _ = _ := by rw [hef.eq]; noncomm_ring
  · calc
      _ = e-e*f := by noncomm_ring
      _ = _ := by rw [hef.eq]; noncomm_ring
  · exact hef.eq

theorem orthogonal (e f : A) (he : e*e=e) (hf : f*f=f)
    (hef : Commute e f) (i j : Label) :
    P e f i*P e f j=if i=j then P e f i else 0 := by
  have h := (side_commute e f hef j.1 i.2).eq
  calc
    _ = side e i.1*(side f i.2*side e j.1)*side f j.2 := by
      unfold P
      noncomm_ring
    _ = (side e i.1*side e j.1)*(side f i.2*side f j.2) := by
      rw [← h]
      noncomm_ring
    _ = _ := by
      rw [side_mul e he,side_mul f hf]
      rcases i with ⟨i₀,i₁⟩
      rcases j with ⟨j₀,j₁⟩
      by_cases h₀ : i₀=j₀ <;> by_cases h₁ : i₁=j₁ <;>
        simp [P,h₀,h₁]

theorem side_sum (e : A) : (∑ i : Bool, side e i)=1 := by
  simp [side]

theorem complete (e f : A) : (∑ i : Label, P e f i)=1 := by
  simp only [P,Fintype.sum_prod_type,← Finset.mul_sum,side_sum,mul_one]

def positive (h s : A) : A := h*(1+s)

theorem positive_eigen (h s : A) (hcomm : Commute h s) (hs : s*s=1) :
    s*positive h s=positive h s := by
  unfold positive
  rw [← mul_assoc,← hcomm.eq,mul_assoc,mul_add,mul_one,hs,add_comm s 1]

theorem positive_idempotent (h s : A) (hhalf : h+h=1)
    (hcomm : Commute h s) (hs : s*s=1) :
    positive h s*positive h s=positive h s := by
  let p := positive h s
  have hp : s*p=p := positive_eigen h s hcomm hs
  change (h*(1+s))*p=p
  rw [mul_assoc,add_mul,one_mul,hp,mul_add,← add_mul,hhalf,one_mul]

theorem side_eigen (h s : A) (hhalf : h+h=1)
    (hcomm : Commute h s) (hs : s*s=1) (i : Bool) :
    s*side (positive h s) i=if i then side (positive h s) i
      else -side (positive h s) i := by
  cases i
  · have hp : s*positive h s=positive h s := positive_eigen h s hcomm hs
    have hdouble : positive h s+positive h s=1+s := by
      unfold positive
      rw [← add_mul,hhalf,one_mul]
    simp only [side,Bool.false_eq_true,if_false,mul_sub,mul_one,hp,neg_sub]
    calc
      s-positive h s = (positive h s+positive h s-1)-positive h s := by
        rw [hdouble]; abel
      _ = _ := by abel
  · simpa [side] using positive_eigen h s hcomm hs

theorem positive_commute (h s t : A)
    (hs : Commute h s) (ht : Commute h t) (hst : Commute s t) :
    Commute (positive h s) (positive h t) := by
  have hsh : (1+s)*h=h*(1+s) := by
    rw [add_mul,mul_add,one_mul,mul_one,← hs.eq]
  have hth : (1+t)*h=h*(1+t) := by
    rw [add_mul,mul_add,one_mul,mul_one,← ht.eq]
  have hst' : (1+s)*(1+t)=(1+t)*(1+s) := by
    calc
      _ = 1+s+t+s*t := by noncomm_ring
      _ = _ := by rw [hst.eq]; noncomm_ring
  show positive h s*positive h t=positive h t*positive h s
  unfold positive
  calc
    _ = h*((1+s)*h)*(1+t) := by noncomm_ring
    _ = h*h*((1+s)*(1+t)) := by rw [hsh]; noncomm_ring
    _ = h*h*((1+t)*(1+s)) := by rw [hst']
    _ = h*((1+t)*h)*(1+s) := by rw [hth]; noncomm_ring
    _ = _ := by noncomm_ring

end Algebra

section Matrices
open scoped BigOperators
open MvPowerSeries
variable {R K σ I : Type*} [CommRing R] [Field K]
  [Fintype I] [DecidableEq I]

/-- Every column is projected onto its assigned joint eigenspace.
This is the actual varying frame; the chosen marked columns are
not assumed to remain eigenvectors away from the mark. -/
def projectedFrame (p : Label → Matrix I I R) (B : Matrix I I R)
    (label : I → Label) : Matrix I I R :=
  fun i j => (p (label j)*B) i j

theorem projected_eigen (p : Label → Matrix I I R) (B S : Matrix I I R)
    (label : I → Label) (eigenvalue : Label → R)
    (hS : ∀ j, S*p j=eigenvalue j • p j) :
    S*projectedFrame p B label=
      projectedFrame p B label*Matrix.diagonal (eigenvalue ∘ label) := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (S*(p (label j)*B)) i j=(p (label j)*B) i j*eigenvalue (label j)
  rw [← mul_assoc,hS,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem projected_reduction (p : Label → Matrix I I (MvPowerSeries σ K))
    (B : Matrix I I K) (p₀ : Label → Matrix I I K) (label : I → Label)
    (hp : ∀ j, (p j).map constantCoeff=p₀ j)
    (hB : ∀ i j, (p₀ (label j)*B) i j=B i j) :
    (projectedFrame p (B.map MvPowerSeries.C) label).map constantCoeff=B := by
  have hconst : (B.map (MvPowerSeries.C : K →+* MvPowerSeries σ K)).map constantCoeff=B := by
    ext i j
    simp
  ext i j
  change constantCoeff ((p (label j)*
    B.map (MvPowerSeries.C : K →+* MvPowerSeries σ K)) i j)=B i j
  have hm : (p (label j)*
      B.map (MvPowerSeries.C : K →+* MvPowerSeries σ K)).map constantCoeff=p₀ (label j)*B := by
    rw [Matrix.map_mul,hp,hconst]
  exact (congrFun (congrFun hm i) j).trans (hB i j)

theorem projected_unit (p : Label → Matrix I I (MvPowerSeries σ K))
    (B : Matrix I I K) (p₀ : Label → Matrix I I K) (label : I → Label)
    (hp : ∀ j, (p j).map constantCoeff=p₀ j)
    (hB : ∀ i j, (p₀ (label j)*B) i j=B i j)
    (hdet : IsUnit B.det) :
    IsUnit (projectedFrame p (B.map MvPowerSeries.C) label) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply,projected_reduction p B p₀ label hp hB]
  exact hdet

end Matrices

section Roots
open Polynomial MvPowerSeries
variable {σ K : Type*} [Fintype σ] [Field K] [CharZero K]

/-- Every marked nonzero square root extends over all the formal
parameters, not only to a finite jet. -/
theorem lift_square_root (q : MvPowerSeries σ K) (r : K)
    (hr : r*r=constantCoeff q) (hu : r≠0) :
    ∃ x : MvPowerSeries σ K, x*x=q ∧ constantCoeff x=r := by
  let p : Polynomial (MvPowerSeries σ K) := Polynomial.X^2-Polynomial.C q
  let a : MvPowerSeries σ K := MvPowerSeries.C r
  have h0 : constantCoeff (p.eval a)=0 := by
    simp [p,a,pow_two,hr]
  have hd : IsUnit (constantCoeff (p.derivative.eval a)) := by
    have h : constantCoeff (p.derivative.eval a)=2*r := by
      simp [p,a,Polynomial.derivative_pow,Polynomial.derivative_sub,map_ofNat]
    rw [h]
    exact (mul_ne_zero (by norm_num) hu).isUnit
  obtain ⟨x,hx,hm⟩ := AdicRoot.lift_simple_root p a h0 hd
  refine ⟨x,?_,by simpa [a] using hm⟩
  apply sub_eq_zero.mp
  simpa [p,pow_two] using hx

end Roots
end Brent.Paper2.Spectral.JointProjectors
