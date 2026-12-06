import Brent.Paper2.Nonlinear.ReceivingMap
import Brent.Paper2.Nonlinear.DonorInverse

/-! Root-free even receiving pencil = two-root resolvent pencil.
The identity is in the actual physical source, before taking the
determinant cubic or using any modular coefficient witness.
It is valid on every field extension in which the two roots are
distinct and the indicated reference matrices are invertible. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def shift (x : M8 (K:=K)) (l : K) : M8 (K:=K) := x+l • (1 : M8)

theorem shift_product (x : M8 (K:=K)) (l m : K) :
    shift x l*shift x m=x*x+(l+m) • x+(l*m) • (1 : M8) := by
  simp only [shift, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add,
    add_smul, mul_comm m l]
  abel

theorem shift_commute (x : M8 (K:=K)) (l m : K) :
    shift x l*shift x m=shift x m*shift x l := by
  rw [shift_product,shift_product,add_comm l m,mul_comm l m]

def leftWeight (a b l m : K) : K := (a+b*l)/(l-m)
def rightWeight (a b l m : K) : K := -(a+b*m)/(l-m)

theorem weight_sum (a b l m : K) (h : l≠m) :
    leftWeight a b l m+rightWeight a b l m=b := by
  unfold leftWeight rightWeight
  field_simp [sub_ne_zero.mpr h] <;> ring

theorem weight_linear (a b l m : K) (h : l≠m) :
    m*leftWeight a b l m+l*rightWeight a b l m= -a := by
  unfold leftWeight rightWeight
  field_simp [sub_ne_zero.mpr h] <;> ring

theorem weight_constant (a b l m : K) (h : l≠m) :
    -m^2*leftWeight a b l m-l^2*rightWeight a b l m=
      a*(l+m)+b*l*m := by
  unfold leftWeight rightWeight
  field_simp [sub_ne_zero.mpr h] <;> ring

theorem even_one_numerator (x : M8 (K:=K)) (a b l m : K) (h : l≠m) :
    leftWeight a b l m • shift x m+rightWeight a b l m • shift x l=
      b • x-a • (1 : M8) := by
  have hh : leftWeight a b l m*m+rightWeight a b l m*l= -a := by
    simpa [mul_comm] using weight_linear a b l m h
  unfold shift
  simp only [smul_add,smul_smul]
  calc
    _ = (leftWeight a b l m+rightWeight a b l m) • x+
        (leftWeight a b l m*m+rightWeight a b l m*l) • (1 : M8) := by
      simp only [add_smul]
      abel
    _ = _ := by rw [weight_sum a b l m h,hh,neg_smul,sub_eq_add_neg]

theorem even_zero_numerator (x : M8 (K:=K)) (a b l m : K) (h : l≠m) :
    (-m*leftWeight a b l m) • shift x m+
      (-l*rightWeight a b l m) • shift x l=
      a • x+(a*(l+m)+b*l*m) • (1 : M8) := by
  have hlin : -m*leftWeight a b l m + -l*rightWeight a b l m=a := by
    linear_combination -(weight_linear a b l m h)
  have hconst : (-m*leftWeight a b l m)*m+
      (-l*rightWeight a b l m)*l=a*(l+m)+b*l*m := by
    linear_combination weight_constant a b l m h
  unfold shift
  simp only [smul_add,smul_smul]
  calc
    _ = (-m*leftWeight a b l m + -l*rightWeight a b l m) • x+
        ((-m*leftWeight a b l m)*m+(-l*rightWeight a b l m)*l) • (1 : M8) := by
      simp only [add_smul]
      abel
    _ = _ := by rw [hlin,hconst]

/-- The product of the shifted donor operators is precisely the
actual matrix S used in the root-free map. -/
theorem S_factor (s : Source K) (v : Input K) (l m : K)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A) :
    S s v=shift (X s.base) l*shift (X s.base) m := by
  rw [shift_product,hs,hp]
  simp only [S,Q,cache_eq,smul_sub,smul_smul,sub_smul,neg_smul]
  abel

theorem mn_roots (s : Source K) (v : Input K) (l m : K)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A) :
    mn s v=v.a*(l+m)+v.b*(l*m) := by rw [hs,hp]; rfl

theorem S_times_shift_inverse (s : Source K) (v : Input K) (l m : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    S s v*inv (shift (X s.base) l)=shift (X s.base) m ∧
      S s v*inv (shift (X s.base) m)=shift (X s.base) l := by
  constructor
  · rw [hS,shift_commute (X s.base) l m,mul_assoc,inv_right _ hl,mul_one]
  · rw [hS,mul_assoc,inv_right _ hm,mul_one]

theorem S_unit (s : Source K) (v : Input K) (l m : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    (S s v).det≠0 := by
  rw [hS,Matrix.det_mul]
  exact mul_ne_zero hl hm

/-- The two resolvent denominators follow from the single root-free
unit condition. No additional open conditions are necessary. -/
theorem shift_units_of_S (s : Source K) (v : Input K) (l m : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hu : (S s v).det≠0) :
    (shift (X s.base) l).det≠0 ∧ (shift (X s.base) m).det≠0 := by
  rw [hS, Matrix.det_mul] at hu
  exact ⟨fun h => hu (by rw [h, zero_mul]),
    fun h => hu (by rw [h, mul_zero])⟩

theorem inverse_split (s : Source K) (v : Input K) (l m c d : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    inv (S s v)*(c • shift (X s.base) m+d • shift (X s.base) l)=
      c • inv (shift (X s.base) l)+d • inv (shift (X s.base) m) := by
  obtain ⟨h1,h2⟩ := S_times_shift_inverse s v l m hS hl hm
  have h : S s v*(c • inv (shift (X s.base) l)+d • inv (shift (X s.base) m))=
      c • shift (X s.base) m+d • shift (X s.base) l := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,h1,h2]
  rw [← h,← mul_assoc,inv_left _ (S_unit s v l m hS hl hm),one_mul]

def resolvent (b : GraphBase K) (l : K) : M8 (K:=K) :=
  Q b*inv (shift (X b) l)*D b.physical 1

theorem donor_zero (b : GraphBase K) (hd : (D b.physical 1).det≠0) :
    X b*D b.physical 1=D b.physical 0 := by
  rw [X,cache_eq,mul_assoc,inv_left _ hd,mul_one]

/-- The actual second even receiving slice in two-root coordinates. -/
theorem receiving_one_roots (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hd : (D s.base.physical 1).det≠0)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    receiving s v 1=R s.base.physical 1+
      leftWeight v.a v.b l m • resolvent s.base l+
      rightWeight v.a v.b l m • resolvent s.base m := by
  have hS := S_factor s v l m hs hp
  have hn := even_one_numerator (X s.base) v.a v.b l m hne
  have hD : v.b • D s.base.physical 0-v.a • D s.base.physical 1=
      (v.b • X s.base-v.a • (1 : M8))*D s.base.physical 1 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,donor_zero _ hd,Matrix.one_mul]
  simp only [receiving,cache_eq,show (1 : Fin 4)≠0 by decide,if_false,if_true,L]
  rw [hD,← hn,← mul_assoc (Q s.base*inv (S s v)),mul_assoc (Q s.base),
    inverse_split s v l m _ _ hS hl hm]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,resolvent]
  abel

/-- The actual first even receiving slice. Both slices use the same
two-root coefficients; this is a generic identity, not an anchor test. -/
theorem receiving_zero_roots (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hd : (D s.base.physical 1).det≠0)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    receiving s v 0=R s.base.physical 0+
      (-m*leftWeight v.a v.b l m) • resolvent s.base l+
      (-l*rightWeight v.a v.b l m) • resolvent s.base m := by
  have hS := S_factor s v l m hs hp
  have hn := even_zero_numerator (X s.base) v.a v.b l m hne
  have hD : v.a • D s.base.physical 0+mn s v • D s.base.physical 1=
      (v.a • X s.base+mn s v • (1 : M8))*D s.base.physical 1 := by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,donor_zero _ hd,Matrix.one_mul]
  simp only [receiving,cache_eq,if_true,L]
  rw [hD,mn_roots s v l m hs hp,← mul_assoc v.b l m,← hn,
    ← mul_assoc (Q s.base*inv (S s v)),
    mul_assoc (Q s.base),inverse_split s v l m _ _ hS hl hm]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,resolvent]
  abel

end Brent.Paper2.Nonlinear.Receiving
