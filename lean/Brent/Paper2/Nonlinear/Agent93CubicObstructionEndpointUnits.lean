import Brent.Paper2.Nonlinear.Agent93CubicObstructionGraphZero
import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen

/-! Residue-local nonvanishing certificates for the actual graph endpoint.
Only nonzero scalar and determinant witnesses are transferred. No
vanishing matrix identity is deduced from a modular computation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource GraphReflection ModularRegularAt
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankCross (transport_at)
open Agent33MarkedDescentNaturality (mapGraph mapGauge gauge_map)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

local macro "reg93" : tactic =>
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

theorem endpoint_gauge_B_regular (i j : Fin 2) :
    At (context o) ((gauge (physicalBase o)).B i j) ((gauge anchor).B i j) := by
  change At (context o) ((gauge (mapGraph (baseFieldMap o) base)).B i j) _
  rw [← gauge_map (baseFieldMap o) base]
  exact transport_at o ((Agent27RankPhysical.gauge_regular o).1 i j)

theorem endpoint_gauge_h_regular :
    At (context o) (gauge (physicalBase o)).h (gauge anchor).h := by
  obtain ⟨_,_,_,_,_,hh,_,_,_,_⟩ := Agent27RankPhysical.gauge_regular o
  change At (context o) (gauge (mapGraph (baseFieldMap o) base)).h _
  rw [← gauge_map (baseFieldMap o) base]
  exact transport_at o hh

theorem endpoint_gauge_av_regular :
    At (context o) (gauge (physicalBase o)).av (gauge anchor).av := by
  obtain ⟨_,_,_,_,_,_,_,ha,_,_⟩ := Agent27RankPhysical.gauge_regular o
  change At (context o) (gauge (mapGraph (baseFieldMap o) base)).av _
  rw [← gauge_map (baseFieldMap o) base]
  exact transport_at o ha

theorem endpoint_gauge_bv_regular :
    At (context o) (gauge (physicalBase o)).bv (gauge anchor).bv := by
  obtain ⟨_,_,_,_,_,_,_,_,hb,_⟩ := Agent27RankPhysical.gauge_regular o
  change At (context o) (gauge (mapGraph (baseFieldMap o) base)).bv _
  rw [← gauge_map (baseFieldMap o) base]
  exact transport_at o hb

structure EndpointUnits (b : GraphBase (L o)) (m : L o) : Prop where
  leading : b.z*endpointH b m+2*endpointAlpha b m≠0
  evenDen : endpointD b m≠0
  oddDen : endpointDt b m≠0
  oddScale : endpointLg b m≠0
  source : EndpointSourceOpen b m
  donor : DonorAlgebra.delta (endpointBase b m).physical≠0

/-- Both graph endpoints are certified in the actual residue-local
component, with the original six source coordinates fixed. -/
theorem endpoint_units_of_regular (m : L o) (t : Fin 2)
    (hm : At (context o) m (CrossRuling.ell t)) :
    EndpointUnits o (physicalBase o) m := by
  let b := physicalBase o
  let a := anchor
  let n := CrossRuling.ell t
  have hA : At (context o) b.A a.A := transport_at o (Agent27RankPhysical.A_regular o)
  have hT : At (context o) b.T a.T := transport_at o (Agent27RankPhysical.T_regular o)
  have hs : At (context o) b.s a.s := transport_at o (Agent27RankPhysical.s_regular o)
  have hr : At (context o) b.r a.r := transport_at o (Agent27RankPhysical.r_regular o)
  have hz : At (context o) b.z a.z := transport_at o (Agent27RankPhysical.z_regular o)
  have hy : At (context o) b.y a.y := transport_at o (Agent27RankPhysical.y_regular o)
  have hB00 := endpoint_gauge_B_regular o 0 0
  have hB10 := endpoint_gauge_B_regular o 1 0
  have hB11 := endpoint_gauge_B_regular o 1 1
  have hh := endpoint_gauge_h_regular o
  have hav := endpoint_gauge_av_regular o
  have hbv := endpoint_gauge_bv_regular o
  have hsc : At (context o) (endpointScale b m) (endpointScale a n) := by
    unfold endpointScale endpointEigen
    reg93
  have hBne : (gauge a).B 1 0≠0 := by decide
  have hα : At (context o) (endpointAlpha b m) (endpointAlpha a n) := by
    unfold endpointAlpha
    reg93
  have hβ : At (context o) (endpointBeta b m) (endpointBeta a n) := by
    unfold endpointBeta
    reg93
  have hH : At (context o) (endpointH b m) (endpointH a n) := by
    unfold endpointH
    reg93
  have hL : At (context o) (b.z*endpointH b m+2*endpointAlpha b m)
      (a.z*endpointH a n+2*endpointAlpha a n) := by reg93
  have hLn : a.z*endpointH a n+2*endpointAlpha a n≠0 :=
    (show ∀ j : Fin 2, anchor.z*endpointH anchor (CrossRuling.ell j)+
      2*endpointAlpha anchor (CrossRuling.ell j)≠0 by decide) t
  have hE : At (context o) (endpointE b m) (endpointE a n) := by
    unfold endpointE
    reg93
  have hD : At (context o) (endpointD b m) (endpointD a n) := by
    unfold endpointD
    reg93
  have hDn : endpointD a n≠0 :=
    (show ∀ j : Fin 2, endpointD anchor (CrossRuling.ell j)≠0 by decide) t
  have hDt : At (context o) (endpointDt b m) (endpointDt a n) := by
    unfold endpointDt
    reg93
  have hLg : At (context o) (endpointLg b m) (endpointLg a n) := by
    unfold endpointLg
    reg93
  have hZ : At (context o) (endpointZ b m) (endpointZ a n) := by
    unfold endpointZ
    reg93
  have hY : At (context o) (endpointGraphY b m) (endpointGraphY a n) := by
    unfold endpointGraphY
    reg93
  let P := (endpointBase b m).physical
  let P₀ := (endpointBase a n).physical
  have hw : At (context o) P.w P₀.w := by
    change At (context o) (4*b.A*b.T*endpointGraphY b m/(b.A+b.T)^2-endpointZ b m)
      (4*a.A*a.T*endpointGraphY a n/(a.A+a.T)^2-endpointZ a n)
    reg93
  have hPA : At (context o) P.A P₀.A := hA
  have hPT : At (context o) P.T P₀.T := hT
  have hPs : At (context o) P.s P₀.s := hs
  have hPr : At (context o) P.r P₀.r := hr
  have hPz : At (context o) P.z P₀.z := hZ
  have hG : At (context o) (G P) (G P₀) := by
    unfold G G0 k
    reg93
  have hg1 : At (context o)
      (ActualGraph.g1 b.A b.T (endpointZ b m) (endpointGraphY b m))
      (ActualGraph.g1 a.A a.T (endpointZ a n) (endpointGraphY a n)) := by
    unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
    reg93
  have hp1 : MatAt (context o) (DonorPolynomial.P P 1) (DonorPolynomial.P P₀ 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
        DonorPolynomial.smallH1,DonorPolynomial.graphPoly,PhysicalSource.k,
        PhysicalSource.G,PhysicalSource.G0,PhysicalSource.W,PhysicalSource.L,
        Fin.zero_eta,Fin.reduceFinMk,Fin.reduceEq,Fin.reduceLT,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,
        if_true,if_false] <;> reg93
  have hBase := (Agent57GraphAxis.physical_graph_open o).physical
  have hUnit : UnitOpen P := by
    refine ⟨hBase.A,hBase.T,hBase.A1,hBase.k,hBase.sr,hBase.sr1,?_,?_,?_,?_,?_,?_⟩
    · exact regular_ne o hPz ((show ∀ j : Fin 2, endpointZ anchor (CrossRuling.ell j)≠0 by decide) t)
    · exact regular_ne o (ModularRegularAt.add (context o) hPz (ModularRegularAt.one (context o)))
        ((show ∀ j : Fin 2, endpointZ anchor (CrossRuling.ell j)+1≠0 by decide) t)
    · exact regular_ne o (ModularRegularAt.add (context o) hPz (ModularRegularAt.nat (context o) 2))
        ((show ∀ j : Fin 2, endpointZ anchor (CrossRuling.ell j)+2≠0 by decide) t)
    · exact regular_ne o hw ((show ∀ j : Fin 2, (endpointBase anchor (CrossRuling.ell j)).physical.w≠0 by decide) t)
    · exact regular_ne o (ModularRegularAt.add (context o) hw hPz)
        ((show ∀ j : Fin 2, (endpointBase anchor (CrossRuling.ell j)).physical.w+
          endpointZ anchor (CrossRuling.ell j)≠0 by decide) t)
    · exact regular_ne o hG ((show ∀ j : Fin 2, G (endpointBase anchor (CrossRuling.ell j)).physical≠0 by decide) t)
  refine ⟨regular_ne o hL hLn, regular_ne o hD hDn,
    regular_ne o hDt ((show ∀ j : Fin 2, endpointDt anchor (CrossRuling.ell j)≠0 by decide) t),
    regular_ne o hLg ((show ∀ j : Fin 2, endpointLg anchor (CrossRuling.ell j)≠0 by decide) t),
    ⟨hUnit,regular_ne o hg1 ((show ∀ j : Fin 2, ActualGraph.g1 anchor.A anchor.T
      (endpointZ anchor (CrossRuling.ell j)) (endpointGraphY anchor (CrossRuling.ell j))≠0 by decide) t)⟩,?_⟩
  unfold DonorAlgebra.delta
  exact regular_ne o (matrix_det (context o) hp1)
    ((show ∀ j : Fin 2, (DonorPolynomial.P (endpointBase anchor (CrossRuling.ell j)).physical 1).det≠0 by decide) t)

theorem endpoint_root_units :
    EndpointUnits o (physicalBase o) (graphRoot o) :=
  endpoint_units_of_regular o _ o (root_regular o)

theorem endpoint_other_units :
    EndpointUnits o (physicalBase o) (graphOther o) := by
  apply endpoint_units_of_regular o _ (if o=0 then 1 else 0)
  have h := other_regular o
  rw [residue_swap o] at h
  exact h

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
