import Brent.Paper2.Nonlinear.ModularRegularMatrixCore
import Brent.Paper2.Nonlinear.GraphSecantPolynomials
import Mathlib.Tactic.FinCases

/-! Regularity of the original ordered graph chord samples. Every
specialization passes through the common coefficient ring and its
injective generic embedding. Nonzero residue denominators justify
inversion in that ring; residue vanishing is never lifted to the
characteristic-zero field. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate ModularRegularAt
noncomputable section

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

section RegularTransfer
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
variable (C : Context R F E)

/-- The six original samples remain regular in their original order
when the six residue denominators of the chord construction are nonzero. -/
theorem samples_at {z h d : F} {z0 h0 d0 : E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (h2 : 2*(z0+1)≠0) (h3 : h0≠0)
    (h4 : chordA z0 h0 d0 (p2 z0) (p3 h0)≠0)
    (h5 : chordA z0 h0 d0 p1 (p4 z0 h0 d0)≠0)
    (h6 : chordA z0 h0 d0 (p2 z0) (p5 z0 h0 d0)≠0)
    (h7 : chordA z0 h0 d0 p1 (p6 z0 h0 d0)≠0) :
    ∀ i : Fin 6, PointAt C (samples z h d i) (samples z0 h0 d0 i) := by
  have hp1 : PointAt C (p1 : F × F) (p1 : E × E) := p1_at C
  have hp2 := p2_at C hz h2
  have hp3 := p3_at C hh h3
  have hp4 := third_at C hz hh hd hp2 hp3 h4
  have hp5 := third_at C hz hh hd hp1 hp4 h5
  have hp6 := third_at C hz hh hd hp2 hp5 h6
  have hp7 := third_at C hz hh hd hp1 hp6 h7
  intro i
  fin_cases i <;> first | exact hp2 | exact hp3 | exact hp4 | exact hp5 | exact hp6 | exact hp7

/-- A nonzero marked determinant certifies the determinant of the
original regular sample matrix through the injective generic embedding. -/
theorem sampleMatrix_det_ne_of_regular {z h d : F} {z0 h0 d0 : E}
    (hp : ∀ i : Fin 6, PointAt C (samples z h d i) (samples z0 h0 d0 i))
    (hdet : (sampleMatrix z0 h0 d0).det≠0) :
    (sampleMatrix z h d).det≠0 := by
  obtain ⟨r,he,hm⟩ := matrix_det C (sampleMatrix_at C hp)
  intro hzero
  have hr : r=0 := zero_lift C (he.trans hzero)
  apply hdet
  rw [← hm,hr,map_zero]

end RegularTransfer
end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
