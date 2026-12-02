import Brent.Paper2.Nonlinear.Agent137GraphCertificate
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraph

/-! Exact C161 curve samples by the chord construction. Residue
computations certify only denominators and the interpolation minor.
Every curve equation is proved in the original characteristic-zero
field by a polynomial identity. The exceptional point (-1,0) is
used only as a chord seed, never as a regular moved donor. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
open Agent70GraphAxisCertificate ModularRegularAt
noncomputable section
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

/-- Exact cubic interpolation along the chord, with no division. -/
theorem chord_identity (z h d : F) (p q : F × F) (s : F) :
    graphPhi z h d (p.1+s*(q.1-p.1)) (p.2+s*(q.2-p.2)) =
    graphPhi z h d p.1 p.2+
      s*(graphPhi z h d q.1 q.2-graphPhi z h d p.1 p.2)+
      s*(s-1)*(chordA z h d p q*s-chordC z h d p q+
        (graphPhi z h d q.1 q.2-graphPhi z h d p.1 p.2)) := by
  unfold graphPhi graphD graphE chordA chordC
  dsimp only
  ring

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
    field_simp [ha] <;> ring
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
  simp [onCurve,p1,graphPhi,graphD,graphE]

theorem p2_on (z h d : F) (hz : 2*(z+1)≠0) :
    onCurve z h d (p2 z) := by
  let a := -(z+2)/(2*(z+1))
  have ha : z+2+2*(z+1)*a=0 := by
    dsimp only [a]
    field_simp [hz] <;> ring
  change graphPhi z h d a 0=0
  calc
    _ = a*(a+1)*(z+2+2*(z+1)*a) := by
      unfold graphPhi graphD graphE
      ring
    _ = 0 := by rw [ha,mul_zero]

theorem p3_on (z h d : F) (hh : h≠0) :
    onCurve z h d (p3 h) := by
  unfold onCurve p3 graphPhi graphD graphE
  dsimp only
  field_simp [hh] <;> ring

def samples (z h d : F) : Fin 6 → F × F :=
  ![p2 z,p3 h,p4 z h d,p5 z h d,p6 z h d,p7 z h d]

def sampleMatrix (z h d : F) : Matrix (Fin 6) (Fin 6) F :=
  fun i j =>
    let p := samples z h d i
    ![1,p.1,p.2,p.1*p.1,p.1*p.2,p.2*p.2] j
end Chords

section Regular
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
variable (C : Context R F E)

def PointAt (p : F × F) (q : E × E) : Prop :=
  At C p.1 q.1 ∧ At C p.2 q.2

local macro "reg137" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | apply ModularRegularAt.div
    | decide))

theorem chordA_at {z h d : F} {z0 h0 d0 : E}
    {p q : F × F} {p0 q0 : E × E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (hp : PointAt C p p0) (hq : PointAt C q q0) :
    At C (chordA z h d p q) (chordA z0 h0 d0 p0 q0) := by
  obtain ⟨hp1,hp2⟩ := hp
  obtain ⟨hq1,hq2⟩ := hq
  unfold chordA graphE
  reg137

theorem chordC_at {z h d : F} {z0 h0 d0 : E}
    {p q : F × F} {p0 q0 : E × E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (hp : PointAt C p p0) (hq : PointAt C q q0) :
    At C (chordC z h d p q) (chordC z0 h0 d0 p0 q0) := by
  obtain ⟨hp1,hp2⟩ := hp
  obtain ⟨hq1,hq2⟩ := hq
  unfold chordC graphD graphE
  dsimp only
  reg137

theorem third_at {z h d : F} {z0 h0 d0 : E}
    {p q : F × F} {p0 q0 : E × E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (hp : PointAt C p p0) (hq : PointAt C q q0)
    (ha : chordA z0 h0 d0 p0 q0≠0) :
    PointAt C (third z h d p q) (third z0 h0 d0 p0 q0) := by
  have hk := ModularRegularAt.div C (chordC_at C hz hh hd hp hq)
    (chordA_at C hz hh hd hp hq) ha
  exact ⟨ModularRegularAt.add C hp.1
      (ModularRegularAt.mul C hk (ModularRegularAt.sub C hq.1 hp.1)),
    ModularRegularAt.add C hp.2
      (ModularRegularAt.mul C hk (ModularRegularAt.sub C hq.2 hp.2))⟩

theorem p1_at : PointAt C p1 p1 :=
  ⟨ModularRegularAt.neg C (ModularRegularAt.one C),ModularRegularAt.zero C⟩

theorem p2_at {z : F} {z0 : E} (hz : At C z z0) (hu : 2*(z0+1)≠0) :
    PointAt C (p2 z) (p2 z0) := by
  constructor
  · change At C (-(z+2)/(2*(z+1))) (-(z0+2)/(2*(z0+1)))
    reg137
  · exact ModularRegularAt.zero C

theorem p3_at {h : F} {h0 : E} (hh : At C h h0) (hu : h0≠0) :
    PointAt C (p3 h) (p3 h0) :=
  ⟨ModularRegularAt.zero C,ModularRegularAt.div C
    (ModularRegularAt.neg C (ModularRegularAt.one C)) hh hu⟩

theorem sampleMatrix_at {z h d : F} {z0 h0 d0 : E}
    (hp : ∀ i : Fin 6, PointAt C (samples z h d i) (samples z0 h0 d0 i)) :
    MatAt C (sampleMatrix z h d) (sampleMatrix z0 h0 d0) := by
  intro i j
  obtain ⟨ha,ht⟩ := hp i
  fin_cases j <;> first
    | exact ModularRegularAt.one C
    | exact ha
    | exact ht
    | exact ModularRegularAt.mul C ha ha
    | exact ModularRegularAt.mul C ha ht
    | exact ModularRegularAt.mul C ht ht
end Regular

section OriginalField
open Agent27RankSource
open Agent27RankPhysical (gauge_regular z_regular)
open Agent34PhysicalUnits (generic_ne)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The actual six original-source samples, with characteristic-zero
curve identities and a nonzero interpolation determinant. -/
theorem actual_sample_certificate (o : Fin 2) :
    (∀ i : Fin 6, onCurve base.z (gauge base).h (gauge base).d
      (samples base.z (gauge base).h (gauge base).d i)) ∧
    (sampleMatrix base.z (gauge base).h (gauge base).d).det≠0 := by
  let z := base.z
  let h := (gauge base).h
  let d := (gauge base).d
  let z0 := anchor.z
  let h0 := (gauge anchor).h
  let d0 := (gauge anchor).d
  obtain ⟨_,_,_,_,_,hh,hd,_,_,_⟩ := gauge_regular o
  have hz := z_regular o
  have h1 : PointAt (ctx o) (p1 : K × K) (p1 : E × E) := p1_at _
  have h2 : PointAt (ctx o) (p2 z) (p2 z0) := p2_at _ hz (by decide)
  have h3 : PointAt (ctx o) (p3 h) (p3 h0) := p3_at _ hh (by decide)
  have ha4 := chordA_at (ctx o) hz hh hd h2 h3
  have h4 : PointAt (ctx o) (p4 z h d) (p4 z0 h0 d0) :=
    third_at _ hz hh hd h2 h3 (by decide)
  have ha5 := chordA_at (ctx o) hz hh hd h1 h4
  have h5 : PointAt (ctx o) (p5 z h d) (p5 z0 h0 d0) :=
    third_at _ hz hh hd h1 h4 (by decide)
  have ha6 := chordA_at (ctx o) hz hh hd h2 h5
  have h6 : PointAt (ctx o) (p6 z h d) (p6 z0 h0 d0) :=
    third_at _ hz hh hd h2 h5 (by decide)
  have ha7 := chordA_at (ctx o) hz hh hd h1 h6
  have h7 : PointAt (ctx o) (p7 z h d) (p7 z0 h0 d0) :=
    third_at _ hz hh hd h1 h6 (by decide)
  have u2 : 2*(z+1)≠0 := generic_ne
    (ModularRegularAt.mul (ctx o) (ModularRegularAt.nat (ctx o) 2)
      (ModularRegularAt.add (ctx o) hz (ModularRegularAt.one (ctx o)))) (by decide)
  have u3 : h≠0 := generic_ne hh (by decide)
  have q1 := p1_on z h d
  have q2 := p2_on z h d u2
  have q3 := p3_on z h d u3
  have q4 : onCurve z h d (p4 z h d) :=
    third_on z h d _ _ q2 q3 (generic_ne ha4 (by decide))
  have q5 : onCurve z h d (p5 z h d) :=
    third_on z h d _ _ q1 q4 (generic_ne ha5 (by decide))
  have q6 : onCurve z h d (p6 z h d) :=
    third_on z h d _ _ q2 q5 (generic_ne ha6 (by decide))
  have q7 : onCurve z h d (p7 z h d) :=
    third_on z h d _ _ q1 q6 (generic_ne ha7 (by decide))
  have hs : ∀ i : Fin 6, PointAt (ctx o) (samples z h d i) (samples z0 h0 d0 i) := by
    intro i
    fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  constructor
  · intro i
    fin_cases i <;> first | exact q2 | exact q3 | exact q4 | exact q5 | exact q6 | exact q7
  · exact generic_ne (matrix_det (ctx o) (sampleMatrix_at (ctx o) hs)) (by decide)

end OriginalField
end
end Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
