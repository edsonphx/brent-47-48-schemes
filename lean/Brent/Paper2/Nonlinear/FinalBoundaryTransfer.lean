import Brent.Paper2.Nonlinear.FinalBoundary

/-! Transfer the finite-boundary rank certificate through a genuine
mixed-characteristic coefficient ring. The boundary coordinates are
not assumed to lift as rational functions. The quadratic norm is
computed on the base, and consequently works in every extension field
in which a boundary root exists. -/
namespace Brent.Paper2.Nonlinear.Receiving.FinalBoundaryTransfer

open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualCrossReduction ActualOddInfinity FinalBoundary
open PhysicalReference (refR refU refJ0 refJ1)
open ModularRegularAt
open OddRuling (F)
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
noncomputable section

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [DecidableEq K]
variable (C : Context R K F)

/-- The remaining source specialization data are stated entrywise
on the original physical matrices, not on the desired minors. -/
structure ReferenceAt (b : GraphBase K) (l m : K) : Prop where
  rl : MatAt C (refR b l) OddRuling.leftRef.r
  ul : MatAt C (refU b l) OddRuling.leftRef.u
  rm : MatAt C (refR b m) OddRuling.rightRef.r
  um : MatAt C (refU b m) OddRuling.rightRef.u
  jl0 : MatAt C (refJ0 b l) OddRuling.leftRef.j0
  jl1 : MatAt C (refJ1 b l) OddRuling.leftRef.j1
  x : MatAt C (X b) BoundaryCentralizerRank.donorX
  a : At C (mixLeft (EtaArchive.actualSource b) l m 0) OddRuling.el
  e : At C (mixRight (EtaArchive.actualSource b) l m 0) OddRuling.em

theorem ne_of_at {x : K} {y : F} (h : At C x y) (hy : y≠0) : x≠0 := by
  obtain ⟨r,he,hm⟩ := h
  intro hx
  have hr : r=0 := C.inj (by rw [he,hx,map_zero])
  exact hy (by rw [← hm,hr,map_zero])

theorem value_regular {b : GraphBase K} {l m x : K} {y : F}
    (h : ReferenceAt C b l m) (hx : At C x y) :
    At C (actualValue b l m x) (witnessValue y) := by
  have hd := ModularRegularAt.div C
    (ModularRegularAt.neg C (ModularRegularAt.add C (ModularRegularAt.one C)
      (ModularRegularAt.mul C h.a hx))) h.e FiniteBoundaryCubic.witness_em_unit
  have hn : MatAt C (-refU b l) (-OddRuling.leftRef.u) :=
    fun i j => ModularRegularAt.neg C (h.ul i j)
  have hh := matrix_add C (matrix_add C (matrix_sub C h.rm h.rl)
    (matrix_smul C hx hn)) (matrix_smul C hd h.um)
  unfold actualValue witnessValue boundaryValue
  simp only [SmallDet.det4_eq]
  exact ModularRegularAt.sub C
    (matrix_det C (ModularRegularAt.block C hh 0))
    (matrix_det C (ModularRegularAt.block C hh 1))

theorem coefficients_regular {b : GraphBase K} {l m : K}
    (h : ReferenceAt C b l m) :
    At C (q0 (actualValue b l m)) (q0 witnessValue) ∧
    At C (q1 (actualValue b l m)) (q1 witnessValue) ∧
    At C (q2 (actualValue b l m)) (q2 witnessValue) := by
  have h0 := value_regular C h (ModularRegularAt.zero C)
  have h1 := value_regular C h (ModularRegularAt.one C)
  have hn := value_regular C h
    (ModularRegularAt.neg C (ModularRegularAt.one C))
  have ht := ModularRegularAt.mul C (ModularRegularAt.nat C 2) h0
  exact ⟨ht,ModularRegularAt.sub C h1 hn,
    ModularRegularAt.sub C (ModularRegularAt.add C h1 hn) ht⟩

theorem normalized_regular {b : GraphBase K} {l m : K}
    (h : ReferenceAt C b l m) :
    At C (q1 (actualValue b l m)/q2 (actualValue b l m))
      (q1 witnessValue/q2 witnessValue) ∧
    At C (q0 (actualValue b l m)/q2 (actualValue b l m))
      (q0 witnessValue/q2 witnessValue) := by
  obtain ⟨h0,h1,h2⟩ := coefficients_regular C h
  exact ⟨ModularRegularAt.div C h1 h2 witness_q2_nonzero,
    ModularRegularAt.div C h0 h2 witness_q2_nonzero⟩

def line0 {L : Type*} [Field L] (e : L) : L := -1/e
def line1 {L : Type*} [Field L] (a e : L) : L := -a/e

theorem partner_affine {L : Type*} [Field L] (a e x : L) :
    partner a e x=line0 e+line1 a e*x := by
  simp only [partner,line0,line1,div_eq_mul_inv]
  ring

theorem witness_line (t : Fin 2) :
    line0 OddRuling.em+line1 OddRuling.el OddRuling.em*
      (OddRuling.boundaryPoints t).1=(OddRuling.boundaryPoints t).2 := by
  rw [← partner_affine]
  exact (FiniteBoundaryCubic.witness_partner t).symm

/-- The two physical rank-15 minors are forced to be nonzero at
every root of the actual finite boundary, provided the original
reference entries have the specified common-ring specializations. -/
theorem boundary_minors {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0)
    (g : Fin 2) :
    (BoundaryCentralizerRank.minor (block (X b) g)
      ((block (refR b m) g+d • block (refU b m) g)*
        (block (refJ0 b l) g+c • block (refJ1 b l) g))).det≠0 := by
  let a := mixLeft (EtaArchive.actualSource b) l m 0
  let e := mixRight (EtaArchive.actualSource b) l m 0
  have he : e≠0 := (mix_nonzero o).2
  have hd : d=partner a e c := FiniteBoundaryCubic.boundary_coordinate _ _ _ _ he
    (by simpa [combined,a,e,mul_comm] using hl)
  have hq := ne_of_at C (coefficients_regular C h).2.2 witness_q2_nonzero
  have hroot := actual_root o c d hq hl hz
  obtain ⟨hs,ht⟩ := normalized_regular C h
  obtain ⟨sr,hsj,hsm⟩ := hs
  obtain ⟨tr,htj,htm⟩ := ht
  obtain ⟨d0,hd0j,hd0m⟩ := ModularRegularAt.div C
    (ModularRegularAt.neg C (ModularRegularAt.one C)) h.e FiniteBoundaryCubic.witness_em_unit
  obtain ⟨d1,hd1j,hd1m⟩ := ModularRegularAt.div C
    (ModularRegularAt.neg C h.a) h.e FiniteBoundaryCubic.witness_em_unit
  obtain ⟨Xr,hXj,hXm⟩ := matrix_lift C (ModularRegularAt.block C h.x g)
  obtain ⟨rr,hrj,hrm⟩ := matrix_lift C (ModularRegularAt.block C h.rm g)
  obtain ⟨ur,huj,hum⟩ := matrix_lift C (ModularRegularAt.block C h.um g)
  obtain ⟨jr,hjj,hjm⟩ := matrix_lift C (ModularRegularAt.block C h.jl0 g)
  obtain ⟨kr,hkj,hkm⟩ := matrix_lift C (ModularRegularAt.block C h.jl1 g)
  have hw (t : Fin 2) :
      (BoundaryCentralizerRank.minor (Xr.map C.mark)
        ((rr.map C.mark+(C.mark d0+C.mark d1*(OddRuling.boundaryPoints t).1) • ur.map C.mark)*
          (jr.map C.mark+(OddRuling.boundaryPoints t).1 • kr.map C.mark))).det≠0 := by
    rw [hXm,hrm,hum,hjm,hkm,hd0m,hd1m]
    change (BoundaryCentralizerRank.minor (BoundaryCentralizerRank.witnessX g)
      ((OddRuling.block OddRuling.rightRef.r g.val+
          (line0 OddRuling.em+line1 OddRuling.el OddRuling.em*(OddRuling.boundaryPoints t).1) •
            OddRuling.block OddRuling.rightRef.u g.val)*
        (OddRuling.block OddRuling.leftRef.j0 g.val+
          (OddRuling.boundaryPoints t).1 • OddRuling.block OddRuling.leftRef.j1 g.val))).det≠0
    rw [witness_line]
    have hW := BoundaryCentralizerRank.witness_nonzero t g
    unfold BoundaryCentralizerRank.witnessA BoundaryCentralizerRank.boundaryA at hW
    rw [BoundaryCentralizerRank.cache_eq] at hW
    -- The archived reference matrices are block diagonal. Verify
    -- the exact equality of the two block products at both marks.
    have hb : OddRuling.block
        ((OddRuling.rightRef.r+(OddRuling.boundaryPoints t).2 • OddRuling.rightRef.u)*
          (OddRuling.leftRef.j0+(OddRuling.boundaryPoints t).1 • OddRuling.leftRef.j1)) g.val =
        (OddRuling.block OddRuling.rightRef.r g.val+
          (OddRuling.boundaryPoints t).2 • OddRuling.block OddRuling.rightRef.u g.val)*
        (OddRuling.block OddRuling.leftRef.j0 g.val+
          (OddRuling.boundaryPoints t).1 • OddRuling.block OddRuling.leftRef.j1 g.val) := by
      ext i j
      fin_cases t <;> fin_cases g <;> fin_cases i <;> fin_cases j <;> decide
    rw [hb] at hW
    exact hW
  have hs' : (OddRuling.boundaryPoints 0).1+(OddRuling.boundaryPoints 1).1=
      -C.mark sr := by rw [hsm]; exact witness_sum
  have ht' : (OddRuling.boundaryPoints 0).1*(OddRuling.boundaryPoints 1).1=
      C.mark tr := by rw [htm]; exact witness_prod
  have hz' : c^2+C.emb sr*c+C.emb tr=0 := by rwa [hsj,htj]
  have H := BoundaryQuadraticRankTransfer.boundary_minor_nonzero
    C.emb C.mark C.inj sr tr Xr rr ur jr kr d0 d1
    (OddRuling.boundaryPoints 0).1 (OddRuling.boundaryPoints 1).1
    hs' ht' (hw 0) (hw 1) c hz'
  rw [hXj,hrj,huj,hjj,hkj,hd0j,hd1j] at H
  have hline : d=(-1/e)+(-a/e)*c := hd.trans (partner_affine a e c)
  rwa [← hline] at H

end
end Brent.Paper2.Nonlinear.Receiving.FinalBoundaryTransfer
