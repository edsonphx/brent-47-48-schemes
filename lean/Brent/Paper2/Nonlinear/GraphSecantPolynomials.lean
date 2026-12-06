import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact graph-plane and chord polynomials, independent of the marked
field, archive data and reference matrix calculations. The center identity
identifies the third regular chord point with the original gauge center.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
variable {K : Type*} [Field K]

def graphE (h d a t : K) : K := a^2+h*a*t+d*t^2
def graphD (h d a t : K) : K := 1+2*a+h*t+graphE h d a t
def graphPhi (z h d a t : K) : K :=
  z*(a+graphE h d a t)*(1+2*a+h*t)+2*a*graphD h d a t
def graphDt (z h d a t : K) : K :=
  graphD h d a t+z*(a+graphE h d a t)
def graphLg (z h a t : K) : K := 1+2*a+z*h*t/(z+1)
end Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate

namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

section Chords
variable {F : Type*} [Field F]

def chordA (z h d : F) (p q : F × F) : F :=
  graphE h d (q.1-p.1) (q.2-p.2) *
    (z*(2*(q.1-p.1)+h*(q.2-p.2))+2*(q.1-p.1))

def chordC (z h d : F) (p q : F × F) : F :=
  let a := p.1
  let t := p.2
  let u := q.1-a
  let v := q.2-t
  let e := graphE h d a t
  let e1 := 2*a*u+h*(a*v+t*u)+2*d*t*v
  let w := 2*u+h*v
  z*((u+e1)*(1+2*a+h*t)+(a+e)*w)+
    2*u*graphD h d a t+2*a*(w+e1)

def third (z h d : F) (p q : F × F) : F × F :=
  let k := chordC z h d p q / chordA z h d p q
  (p.1+k*(q.1-p.1),p.2+k*(q.2-p.2))

def onCurve (z h d : F) (p : F × F) : Prop :=
  graphPhi z h d p.1 p.2=0

/-- The middle coefficient of the graph quadratic on an affine line. -/
def quadraticLineMiddle (h d a t u v : F) : F :=
  2*a*u+h*(a*v+t*u)+2*d*t*v

/-- Exact affine-line expansion before the cubic graph equation is formed. -/
theorem graphE_line (h d a t u v s : F) :
    graphE h d (a+s*u) (t+s*v)=graphE h d a t+
      s*quadraticLineMiddle h d a t u v+s^2*graphE h d u v := by
  unfold graphE quadraticLineMiddle
  ring

private theorem cubic_product_expansion (z a u l w e₀ e₁ e₂ s : F) :
    z*((a+s*u)+(e₀+s*e₁+s^2*e₂))*(l+s*w)+
      2*(a+s*u)*((l+s*w)+(e₀+s*e₁+s^2*e₂)) =
    (z*(a+e₀)*l+2*a*(l+e₀))+
      s*(z*((u+e₁)*l+(a+e₀)*w)+2*u*(l+e₀)+2*a*(w+e₁))+
      s^2*(z*(e₂*l+(u+e₁)*w)+2*u*(w+e₁)+2*a*e₂)+
      s^3*(e₂*(z*w+2*u)) := by
  ring

def lineLinear (z h d a t u v : F) : F :=
  let e₀ := graphE h d a t
  let e₁ := quadraticLineMiddle h d a t u v
  let l := 1+2*a+h*t
  let w := 2*u+h*v
  z*((u+e₁)*l+(a+e₀)*w)+2*u*(l+e₀)+2*a*(w+e₁)

def lineQuadratic (z h d a t u v : F) : F :=
  let e₁ := quadraticLineMiddle h d a t u v
  let e₂ := graphE h d u v
  let l := 1+2*a+h*t
  let w := 2*u+h*v
  z*(e₂*l+(u+e₁)*w)+2*u*(w+e₁)+2*a*e₂

def lineLeading (z h d u v : F) : F :=
  graphE h d u v*(z*(2*u+h*v)+2*u)

/-- The four exact cubic line coefficients use the quadratic expansion
as an opaque intermediate certificate. -/
theorem graphPhi_line (z h d a t u v s : F) :
    graphPhi z h d (a+s*u) (t+s*v)=
      graphPhi z h d a t+s*lineLinear z h d a t u v+
        s^2*lineQuadratic z h d a t u v+s^3*lineLeading z h d u v := by
  have he := graphE_line h d a t u v s
  have hw : 1+2*(a+s*u)+h*(t+s*v)=(1+2*a+h*t)+s*(2*u+h*v) := by ring
  simp only [graphPhi,graphD,he,hw,lineLinear,lineQuadratic,lineLeading]
  exact cubic_product_expansion z a u (1+2*a+h*t) (2*u+h*v)
    (graphE h d a t) (quadraticLineMiddle h d a t u v) (graphE h d u v) s

def chordQuadratic (z h d : F) (p q : F × F) : F :=
  lineQuadratic z h d p.1 p.2 (q.1-p.1) (q.2-p.2)

/-- Exact Taylor coefficients for the original two-point chord. -/
theorem chord_expansion (z h d : F) (p q : F × F) (s : F) :
    graphPhi z h d (p.1+s*(q.1-p.1)) (p.2+s*(q.2-p.2)) =
      graphPhi z h d p.1 p.2+s*chordC z h d p q+
        s^2*chordQuadratic z h d p q+s^3*chordA z h d p q := by
  simpa only [lineLinear,lineLeading,quadraticLineMiddle,chordC,chordA,
    chordQuadratic,graphD] using
    graphPhi_line z h d p.1 p.2 (q.1-p.1) (q.2-p.2) s

private theorem cubic_chord_identity (a₀ a₁ a₂ a₃ s : F) :
    a₀+s*a₁+s^2*a₂+s^3*a₃ =
      a₀+s*((a₀+a₁+a₂+a₃)-a₀)+
        s*(s-1)*(a₃*s-a₁+((a₀+a₁+a₂+a₃)-a₀)) := by ring

/-- Exact cubic interpolation along the chord, with no division. -/
theorem chord_identity (z h d : F) (p q : F × F) (s : F) :
    graphPhi z h d (p.1+s*(q.1-p.1)) (p.2+s*(q.2-p.2)) =
    graphPhi z h d p.1 p.2+
      s*(graphPhi z h d q.1 q.2-graphPhi z h d p.1 p.2)+
      s*(s-1)*(chordA z h d p q*s-chordC z h d p q+
        (graphPhi z h d q.1 q.2-graphPhi z h d p.1 p.2)) := by
  have h₁ := chord_expansion z h d p q 1
  simp only [one_mul,one_pow] at h₁
  rw [show p.1+(q.1-p.1)=q.1 by ring,
    show p.2+(q.2-p.2)=q.2 by ring] at h₁
  rw [chord_expansion,h₁]
  exact cubic_chord_identity (graphPhi z h d p.1 p.2)
    (chordC z h d p q) (chordQuadratic z h d p q) (chordA z h d p q) s

theorem third_on (z h d : F) (p q : F × F)
    (hp : onCurve z h d p) (hq : onCurve z h d q)
    (ha : chordA z h d p q≠0) :
    onCurve z h d (third z h d p q) := by
  unfold onCurve at *
  unfold third
  dsimp only
  rw [chord_identity,hp,hq]
  have hh : chordA z h d p q *
      (chordC z h d p q/chordA z h d p q)-chordC z h d p q=0 := by
    rw [mul_div_cancel₀ _ ha,sub_self]
  rw [hh]
  ring

def p1 : F × F := (-1,0)
def p2 (z : F) : F × F := (-(z+2)/(2*(z+1)),0)
def p3 (h : F) : F × F := (0,-1/h)
def p4 (z h d : F) := third z h d (p2 z) (p3 h)
def p5 (z h d : F) := third z h d p1 (p4 z h d)
def p6 (z h d : F) := third z h d (p2 z) (p5 z h d)
def p7 (z h d : F) := third z h d p1 (p6 z h d)

theorem p1_on (z h d : F) : onCurve z h d p1 := by
  unfold onCurve p1 graphPhi graphD graphE
  dsimp only
  ring

theorem p2_on (z h d : F) (hz : 2*(z+1)≠0) :
    onCurve z h d (p2 z) := by
  let a := -(z+2)/(2*(z+1))
  have ha : z+2+2*(z+1)*a=0 := by
    dsimp only [a]
    rw [mul_div_cancel₀ _ hz,add_neg_cancel]
  change graphPhi z h d a 0=0
  calc
    _ = a*(a+1)*(z+2+2*(z+1)*a) := by
      unfold graphPhi graphD graphE
      ring
    _ = 0 := by rw [ha,mul_zero]

theorem p3_on (z h d : F) (hh : h≠0) :
    onCurve z h d (p3 h) := by
  have ht : h*(-1/h)=(-1 : F) := mul_div_cancel₀ _ hh
  simp [onCurve,p3,graphPhi,graphD,graphE,ht]

def samples (z h d : F) : Fin 6 → F × F :=
  ![p2 z,p3 h,p4 z h d,p5 z h d,p6 z h d,p7 z h d]

def sampleMatrix (z h d : F) : Matrix (Fin 6) (Fin 6) F :=
  fun i j =>
    let p := samples z h d i
    ![1,p.1,p.2,p.1*p.1,p.1*p.2,p.2*p.2] j
end Chords

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
