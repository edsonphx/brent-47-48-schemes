import Brent.Paper2.Nonlinear.FirstJetPath

/-! The original even trace selector is the exact determinant
tangent at the graph diagonal. This module keeps the common
D_trace scaling and proves the trace-to-determinant conversion
over characteristic zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetTrace
open scoped BigOperators
open PhysicalSource GraphReflection CubicBalance
open FirstJetResolvent FirstJetPhysical FirstJetPath
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def scaledEvenDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
  ∑ k : Fin 2, (gauge b).V h k • fullStar b t (Fin.castLE (by decide : 2≤4) k)+
    ((if k=1 then EtaDivisionData.etaDen b.physical/b.A else 0)*
      (gauge b).V h k-ell b t*(gauge b).V h k) •
      D b.physical (Fin.castLE (by decide : 2≤4) k)

def evenDifference (M : M8 (K:=K)) (i : Fin 4) : K :=
  blockAt M 0 0 i i-blockAt M 1 1 i i

theorem evenDifference_binding (b : GraphBase K) (t : K) (h : Fin 2) (i : Fin 4) :
    evenDifference (scaledEvenDot b t h) i=
      (gauge b).V h 0*deltaW b.physical t 0 i+
      (gauge b).V h 1*deltaW b.physical t 1 i+
      EtaDivisionData.etaDen b.physical/b.A*
        (gauge b).V h 1*deltaM b.physical 1 i-
      ell b t*((gauge b).V h 0*deltaM b.physical 0 i+
        (gauge b).V h 1*deltaM b.physical 1 i) := by
  have hW (k : Fin 2) :
      blockAt (fullStar b t (Fin.castLE (by decide : 2≤4) k)) 0 0=
        Wstar b.physical t (Fin.castLE (by decide : 2≤4) k) ∧
      blockAt (fullStar b t (Fin.castLE (by decide : 2≤4) k)) 1 1=
        -Wstar (flip b.physical) t (Fin.castLE (by decide : 2≤4) k) := by
    fin_cases k <;> simp [fullStar_block]
  have hM (k : Fin 2) :
      blockAt (D b.physical (Fin.castLE (by decide : 2≤4) k)) 0 0=
        donor b.physical (Fin.castLE (by decide : 2≤4) k) ∧
      blockAt (D b.physical (Fin.castLE (by decide : 2≤4) k)) 1 1=
        donor (flip b.physical) (Fin.castLE (by decide : 2≤4) k) := by
    fin_cases k <;> simp [donor_blockAt]
  unfold evenDifference scaledEvenDot
  simp only [Fin.sum_univ_two,show (0:Fin 2)≠1 by decide,if_false,if_pos rfl,
    zero_mul,zero_sub]
  have w00 := congrFun (congrFun (hW 0).1 i) i
  have w01 := congrFun (congrFun (hW 0).2 i) i
  have w10 := congrFun (congrFun (hW 1).1 i) i
  have w11 := congrFun (congrFun (hW 1).2 i) i
  have m00 := congrFun (congrFun (hM 0).1 i) i
  have m01 := congrFun (congrFun (hM 0).2 i) i
  have m10 := congrFun (congrFun (hM 1).1 i) i
  have m11 := congrFun (congrFun (hM 1).2 i) i
  simp only [blockAt,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,
    smul_eq_mul] at *
  rw [w00,w01,w10,w11,m00,m01,m10,m11]
  simp only [deltaW,deltaM]
  ring

theorem trace_selector (b : GraphBase K) (t : K)
    (h : physicalTraceM b≠0) :
    ∑ i : Fin 4, evenDifference (scaledEvenDot b t 1) i/E b.physical 1 i=0 := by
  have he : (∑ i : Fin 4, evenDifference (scaledEvenDot b t 1) i/E b.physical 1 i)=
      physicalTraceW b t+EtaDivisionData.etaDen b.physical/b.A*
        physicalTraceB b-ell b t*physicalTraceM b := by
    simp [evenDifference_binding,physicalTraceW,physicalTraceB,physicalTraceM,
      Fin.sum_univ_succ,div_eq_mul_inv] <;> ring
  rw [he,ell,div_mul_cancel₀ _ h,sub_self]

/-- The derivative of the four-dimensional determinant at a
diagonal matrix is its product of diagonal entries times the
usual trace functional. The proof expands the sixteen entries,
not an unspecified determinant derivative theorem. -/
theorem det_jet_diagonal (e : Fin 4 → K) (B : M4 (K:=K))
    (he : ∀ i, e i≠0) :
    (SmallDet.det4 (dj (Matrix.diagonal e) B)).snd=
      (∏ i : Fin 4,e i)*(∑ i : Fin 4,B i i/e i) := by
  simp [SmallDet.det4,SmallDet.det3,dj,Matrix.diagonal_apply,
    TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,
    Fin.sum_univ_succ,Fin.prod_univ_succ]
  field_simp [he 0,he 1,he 2,he 3]
  ring

theorem determinant_tangent (b : GraphBase K) (t : K)
    (ht : physicalTraceM b≠0) (he : ∀ i, E b.physical 1 i≠0) :
    (SmallDet.det4
      (dj (Matrix.diagonal (E b.physical 1)) (blockAt (scaledEvenDot b t 1) 0 0))).snd-
    (SmallDet.det4
      (dj (Matrix.diagonal (E b.physical 1)) (blockAt (scaledEvenDot b t 1) 1 1))).snd=0 := by
  rw [det_jet_diagonal _ _ he,det_jet_diagonal _ _ he,← mul_sub]
  have h := trace_selector b t ht
  unfold evenDifference at h
  simp only [sub_div,Finset.sum_sub_distrib] at h
  rw [h,mul_zero]

/-- The even mixing matrix obtained by evaluating the actual
coordinates and mn on the fixed-graph dual-number path. -/
theorem even_mixing_binding (b : GraphBase K) (ha : b.A≠0)
    (hp : FirstJetPath.p0 b≠0) (l : K) :
    (!![epsA b,mnJet b l;epsB b l,-epsA b] :
        Matrix (Fin 2) (Fin 2) (DualNumber K))=
      dj (even0 b) (even1 b l) := by
  rw [mn_binding b ha hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    rfl

theorem J_even1 (b : GraphBase K) (ha : b.A≠0) (l : K) :
    (gauge b).J*even1 b l=
      Matrix.diagonal (![ -l,b.A⁻¹-l] : Fin 2 → K) := by
  rw [ActualDonorCompatibility.J_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [even1,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
      div_eq_mul_inv]
  all_goals field_simp [ha] <;> ring

def evenIndex (h : Fin 2) : Fin 4 := Fin.castLE (by decide : 2≤4) h

/-- Derivative of the even receiving slices before applying the
constant vertex gauge. The constant R contributes no derivative. -/
def evenReceivingDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
  (-(inv (Q b)*dir b t))*mix2 (even0 b) (D b.physical) (evenIndex h)+
    mix2 (even1 b (slope b t)) (D b.physical) (evenIndex h)

def evenTransformedDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
  mix2 ((gauge b).V*(gauge b).J)
    (fun k => evenReceivingDot b t (Fin.ofNat 2 k.val)) (evenIndex h)

/-- The even path produces exactly the D_trace-scaled matrix used
by the original determinant trace selector. -/
theorem even_transformed_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hq : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (t : K) (h : Fin 2) :
    EtaDivisionData.etaDen b.physical • evenTransformedDot b t h=
      scaledEvenDot b t h := by
  let v := (gauge b).V
  let J := (gauge b).J
  let U := inv (Q b)*dir b t
  have hJ : v*J*even0 b= -v := by
    rw [mul_assoc,J_even0 b u.physical.A,Matrix.mul_neg,mul_one]
  have h1 : v*J*even1 b (slope b t)=
      v*Matrix.diagonal (![ -(slope b t),b.A⁻¹-slope b t] : Fin 2 → K) := by
    rw [mul_assoc,J_even1 b u.physical.A]
  have hs : EtaDivisionData.etaDen b.physical*slope b t=ell b t := by
    unfold slope
    field_simp [he]
  have hh₀ : evenTransformedDot b t h=
      (-U)*mix2 (v*J) (fun k => mix2 (even0 b) (D b.physical) k) (evenIndex h)+
      mix2 (v*J) (fun k => mix2 (even1 b (slope b t)) (D b.physical) k)
        (evenIndex h) := by
    fin_cases h <;>
      simp [evenTransformedDot,evenReceivingDot,mix2,evenIndex,
        Fin.sum_univ_two,Fin.ofNat,Matrix.mul_add,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.add_mul,smul_add,smul_smul,U,v,J] <;> module
  have hh : evenTransformedDot b t h=
      U*mix2 v (D b.physical) (evenIndex h)+
      mix2 (v*Matrix.diagonal (![ -(slope b t),b.A⁻¹-slope b t] :
        Fin 2 → K)) (D b.physical) (evenIndex h) := by
    rw [hh₀,ActualDonorCompatibility.mix2_comp,ActualDonorCompatibility.mix2_comp,hJ,h1]
    have hneg : mix2 (-v) (D b.physical) (evenIndex h)=
        -mix2 v (D b.physical) (evenIndex h) := by
      simp [mix2,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]
    rw [hneg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hw (k : Fin 2) :
      EtaDivisionData.etaDen b.physical • (U*D b.physical (evenIndex k))=
        fullStar b t (evenIndex k) := (fullStar_binding b u hd hr hl hq t _).symm
  rw [hh]
  unfold scaledEvenDot
  rw [← hs]
  fin_cases h <;>
    simp [mix2,evenIndex,Fin.sum_univ_two,Fin.ofNat,
      Matrix.mul_diagonal,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,smul_smul,sub_smul,neg_smul] <;>
    rw [← hw 0,← hw 1] <;>
    simp only [smul_smul] <;>
    rw [show EtaDivisionData.etaDen b.physical/b.A=
      EtaDivisionData.etaDen b.physical*b.A⁻¹ by ring] <;>
    module

end Brent.Paper2.Nonlinear.Receiving.FirstJetTrace
