import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.RulingParameters
import Brent.Paper2.Nonlinear.DonorDivisionBoundary

/-! The ruling direction has an inverse-free graph numerator.
This is an identity over the whole graph base, not an interpolation
of the value of the ruling at its distinguished rational point. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingGraphNumerator
open PhysicalSource GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def delta (h d z : K) := 4*d*(z+1)^2-h*h*z*(z+2)
def av (h d z : K) := -2*d*(z+1)*(z+2)/delta h d z
def bv (h d z : K) := h*z*(z+2)/delta h d z
def e (h d z : K) := av h d z^2+h*av h d z*bv h d z+d*bv h d z^2
def ea (h d z : K) := 2*av h d z+h*bv h d z
def eb (h d z : K) := h*av h d z+2*d*bv h d z
def ll (h d z : K) := 1+2*av h d z+h*bv h d z
def fa (h d z : K) :=
  z*((1+ea h d z)*ll h d z+2*(av h d z+e h d z))+
  2*(ll h d z+e h d z)+2*av h d z*(2+ea h d z)
def fb (h d z : K) :=
  z*(eb h d z*ll h d z+h*(av h d z+e h d z))+
  2*av h d z*(h+eb h d z)
def alpha (h d z : K) := -4*d*h*(z+1)*(z+2)/delta h d z
def beta (h d z : K) := (z+2)*(4*d*(z+1)^2-h*h*z*z)/delta h d z

theorem scalar_constant (h d z : K) (hu : delta h d z≠0) :
    (1+av h d z)*alpha h d z-d*bv h d z*beta h d z=fb h d z := by
  simp only [alpha,beta,fb,eb,ll,e,av,bv]
  field_simp [hu] <;> unfold delta <;> ring

theorem scalar_linear (h d z : K) (hu : delta h d z≠0) :
    (1+av h d z)*beta h d z+bv h d z*alpha h d z+
      h*bv h d z*beta h d z= -fa h d z := by
  simp only [alpha,beta,fa,ea,ll,e,av,bv]
  field_simp [hu] <;> unfold delta <;> ring

theorem square2 (B : M2 (K:=K)) :
    B*B=tr B • B-det B • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr,det,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem vertex_product (B : M2 (K:=K)) (z : K)
    (hu : delta (tr B) (det B) z≠0) :
    ((1+av (tr B) (det B) z) • (1 : M2)+bv (tr B) (det B) z • B)*
    (alpha (tr B) (det B) z • (1 : M2)+beta (tr B) (det B) z • B)=
      fb (tr B) (det B) z • (1 : M2)-fa (tr B) (det B) z • B := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,square2,smul_sub]
  have h0 := scalar_constant (tr B) (det B) z hu
  have h1 := scalar_linear (tr B) (det B) z hu
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination (1 : M2) i j*h0+B i j*h1

def jNumer (b : Base K) : M2 (K:=K) := !![0,b.A;-1,0]
def aNumer (b : Base K) := -4*dn b*hn b*(b.z+1)
def bNumer (b : Base K) := 4*dn b*(b.z+1)^2-hn b*hn b*b.z^2
def tgNumer (b : Base K) : M2 (K:=K) :=
  jNumer b*(aNumer b • (1 : M2)+bNumer b • BN b)
def tgDen (b : Base K) := b.A*denB b*F b

theorem tgDen_ne (b : GraphBase K) (h : GraphOpen b) :
    tgDen b.physical≠0 :=
  mul_ne_zero (mul_ne_zero h.physical.A (denB_ne _ h.physical h.plus)) h.refl

theorem tg_formula (b : GraphBase K) (h : GraphOpen b) :
    (gauge b).tg=((b.z+2)/tgDen b.physical) • tgNumer b.physical := by
  let g := gauge b
  let B := g.B
  have hh : g.h=tr B := rfl
  have hd : g.d=det B := rfl
  have ha : g.av=av (tr B) (det B) b.z := rfl
  have hb : g.bv=bv (tr B) (det B) b.z := rfl
  have hV : g.V=(1+av (tr B) (det B) b.z) • (1 : M2)+
      bv (tr B) (det B) b.z • B := by
    change cache _=_
    rw [cache_eq]
    rfl
  have hu : delta (tr B) (det B) b.z≠0 := by
    change 4*g.d*(b.z+1)^2-g.h*g.h*b.z*(b.z+2)≠0
    rw [gauge_reflDen b h]
    exact div_ne_zero h.refl (pow_ne_zero _ (denB_ne _ h.physical h.plus))
  let U := alpha (tr B) (det B) b.z • (1 : M2)+beta (tr B) (det B) b.z • B
  have hU : g.V*U=fb (tr B) (det B) b.z • (1 : M2)-
      fa (tr B) (det B) b.z • B := by
    rw [hV]
    exact vertex_product B b.z hu
  have hJ : g.J*DonorDivisionBoundary.Jinv b=1 :=
    DonorDivisionBoundary.J_right b h.physical.A
  have ht : g.tg=DonorDivisionBoundary.Jinv b*U := by
    have ht0 : g.tg=cache (inv (g.V*g.J)*
        (fb (tr B) (det B) b.z • (1 : M2)-
          fa (tr B) (det B) b.z • B)) := by
      dsimp only [g,B,gauge,fb,fa,eb,ll,ea,e,av,bv,delta]
      simp only [pow_two,mul_assoc]
    rw [ht0,cache_eq,← hU]
    calc
      _ = inv (g.V*g.J)*(g.V*(g.J*DonorDivisionBoundary.Jinv b)*U) := by rw [hJ,mul_one]
      _ = inv (g.V*g.J)*(g.V*g.J)*(DonorDivisionBoundary.Jinv b*U) := by
        simp only [mul_assoc]
      _ = _ := by rw [inv_left _ h.evenFrame,one_mul]
  have ha0 : b.A≠0 := h.physical.A
  have hden := denB_ne b.physical h.physical h.plus
  have hr : delta g.h g.d b.z=F b.physical/(denB b.physical)^2 :=
    gauge_reflDen b h
  have hgH : g.h=hn b.physical/denB b.physical := gauge_h b h
  have hgD : g.d=dn b.physical/(denB b.physical)^2 := gauge_d b h
  have hgB : g.B=(denB b.physical)⁻¹ • BN b.physical := gaugeB_binding b h
  let c := (b.z+2)/(denB b.physical*F b.physical)
  have hα : alpha g.h g.d b.z=c*aNumer b.physical := by
    unfold alpha
    rw [hr,hgH,hgD]
    dsimp only [c,aNumer]
    simp only [physical_z]
    field_simp [hden,h.refl] <;> ring
  have hβ : beta g.h g.d b.z*(denB b.physical)⁻¹=c*bNumer b.physical := by
    unfold beta
    rw [hr,hgH,hgD]
    dsimp only [c,bNumer]
    simp only [physical_z]
    field_simp [hden,h.refl] <;> ring
  have hJi : DonorDivisionBoundary.Jinv b=b.A⁻¹ • jNumer b.physical := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [DonorDivisionBoundary.Jinv,jNumer,Matrix.smul_apply,smul_eq_mul,ha0]
  rw [ht]
  unfold U
  change DonorDivisionBoundary.Jinv b*(alpha g.h g.d b.z • (1 : M2)+
    beta g.h g.d b.z • g.B)=_
  rw [hα,hgB,smul_smul (beta g.h g.d b.z) (denB b.physical)⁻¹
    (BN b.physical),hβ,hJi]
  rw [mul_smul c (aNumer b.physical) (1 : M2 (K:=K)),
    mul_smul c (bNumer b.physical) (BN b.physical),← smul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  change (b.A⁻¹*c) • tgNumer b.physical=_
  congr 1
  dsimp only [c,tgDen]
  simp only [physical_A]
  field_simp [ha0,hden,h.refl] <;> ring

def b0 (p : Base K) := -(tgNumer p 1 1)
def b1 (p : Base K) := tgNumer p 1 0

/-- The two coefficients are written with the same scalar
denominator. This is the negative of the original tg row
convention for both coefficients simultaneously. -/
theorem row_formula (b : GraphBase K) (h : GraphOpen b) :
    (gauge b).tg 1 1= -(b.z+2)/tgDen b.physical*b0 b.physical ∧
    -(gauge b).tg 1 0= -(b.z+2)/tgDen b.physical*b1 b.physical := by
  rw [tg_formula b h]
  simp [b0,b1,Matrix.smul_apply,smul_eq_mul,neg_div] <;> ring <;> simp

end Brent.Paper2.Nonlinear.Receiving.RulingGraphNumerator
