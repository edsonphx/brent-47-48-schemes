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

def scaledEvenDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 :=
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

end Brent.Paper2.Nonlinear.Receiving.FirstJetTrace
