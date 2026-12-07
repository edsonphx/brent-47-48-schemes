import Brent.Paper2.Residual.RelativeMovingFamily

/-! Construct the family and its off-shell parameter recovery.
Only target identities are inputs. In particular the eighteen
recovered parameters, the spectral equations, and the selected
Jacobian are not assumed. -/
namespace Brent.Paper2.Residual.RelativeMovingChart
open scoped BigOperators
open MvPowerSeries Brent.Formal Spectral
open RelativePivotHull (Hull HullVars)
open RelativeSpectralAmbient (Base Source Vars R baseVar)
open RelativeMovingFamily
open RelativeSpectralCoordinates (Graded)
open RationalAnchor (group grading quadRows)
open PhysicalGroupPullback (Data AtMark)
open FormalQuadricGraph (Target projectors)
open FormalSpectralRoots (Roots)
open GraphTransport
open BlockCoefficientMap (BM)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [Algebra Rat K]

/-- Parity conjugation supplies precisely the support used by the
packed transfer coordinates. -/
theorem grade_of_conjugation (P : M (S (K:=K))) (e : Fin 2)
    (h : gamma*P*gamma=if e=0 then P else -P) : Graded e.val P := by
  intro i j hij
  have hdiag : gamma (K:=K)=Matrix.diagonal (fun i : Fin 8 =>
      if i.val<4 then 1 else -1) := by
    ext i j
    by_cases he : i=j
    · subst j; simp [gamma,VaryingTransferRecovery.gamma,VaryingTransferRecovery.mat,
        VaryingTransferRecovery.liftScalar,grading,Matrix.diagonal_apply]
    · simp [gamma,VaryingTransferRecovery.gamma,VaryingTransferRecovery.mat,
        VaryingTransferRecovery.liftScalar,grading,Matrix.diagonal_apply,he]
  have he := congrFun (congrFun h i) j
  rw [hdiag,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  have hi := i.isLt
  have hj := j.isLt
  fin_cases e <;> by_cases h₁ : i.val<4 <;> by_cases h₂ : j.val<4 <;>
    simp [h₁,h₂,Matrix.neg_apply] at he hij <;>
    first | omega | linear_combination he / 2 | linear_combination -he / 2

/-- The five-row inverse is a unit on the entire ambient ring,
including points not satisfying either quadric. -/
theorem ambient_quadric_unit (g : Fin 9) (d : Data Hull)
    (hm : AtMark constantCoeff g d) :
    IsUnit (QuadricRecovery.pivot (d.a.map (ambientBase (K:=K)))
      (d.b.map ambientBase) (d.c.map ambientBase)
      ((RelativeSpectralAmbient.transferZ g).map (castA (K:=K))) (quadRows g)).det := by
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply,VaryingTransferRecovery.pivot_map]
  have hbase (p : Hull) :
      constantCoeff (ambientBase (K:=K) p)=algebraMap Rat K (constantCoeff p) := by
    simp [ambientBase,castA,constantCoeff,coeff_map,RelativeSpectralAmbient.baseLift_mark]
  have ha : (d.a.map (ambientBase (K:=K))).map constantCoeff=
      ActualGraphAnchor.lift (group g).a := by
    ext i j; rw [Matrix.map_apply,Matrix.map_apply,hbase,← Matrix.map_apply,hm.a]; rfl
  have hb : (d.b.map (ambientBase (K:=K))).map constantCoeff=
      ActualGraphAnchor.lift (group g).b := by
    ext i j; rw [Matrix.map_apply,Matrix.map_apply,hbase,← Matrix.map_apply,hm.b]; rfl
  have hc : (d.c.map (ambientBase (K:=K))).map constantCoeff=
      ActualGraphAnchor.lift (group g).c := by
    ext i j; rw [Matrix.map_apply,Matrix.map_apply,hbase,← Matrix.map_apply,hm.c]; rfl
  have hz : ((RelativeSpectralAmbient.transferZ g).map (castA (K:=K))).map constantCoeff=
      ActualGraphAnchor.lift (group g).Z := by
    ext i j
    simp [castA,constantCoeff,coeff_map,← RelativeSpectralAmbient.mark_Z g,
      ActualGraphAnchor.lift]
  rw [ha,hb,hc,hz]
  have hp := VaryingTransferRecovery.pivot_map (algebraMap Rat K)
    (group g).a (group g).b (group g).c (group g).Z (quadRows g)
  rw [← hp,QuadricRecovery.Anchor.pivot_binding,← RingHom.map_det]
  exact (RationalAnchor.quad_minor_ne_zero g).isUnit.map (algebraMap Rat K)

def offQuad (g : Fin 9) (d : Data Hull) : Fin 5 → A (K:=K) :=
  QuadricRecovery.recover (d.a.map ambientBase) (d.b.map ambientBase) (d.c.map ambientBase)
    ((RelativeSpectralAmbient.transferX g).map castA)
    ((RelativeSpectralAmbient.transferZ g).map castA) (quadRows g)

def offFree (g : Fin 9) (d : Data Hull) (i : Fin 2) : A (K:=K) :=
  QuadricRecovery.free (offQuad g d) i-C (algebraMap Rat K (QuadricPlane.Anchor.free g i))

theorem offQuad_map (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z)
    (hP : Graded 1 P) (hQ : Graded 0 Q) :
    (fun i => familyHom g P Q hp hq (offQuad g d i))=
      QuadricRecovery.recover (d.a.map liftBase) (d.b.map liftBase)
        (d.c.map liftBase) P Q (quadRows g) := by
  let f := familyHom g P Q hp hq
  have ⟨hx,hz⟩ := family_transfer g P Q hp hq hP hQ
  have ha : (d.a.map (ambientBase (K:=K))).map f=d.a.map liftBase :=
    Matrix.ext fun i j => family_base g P Q hp hq _
  have hb : (d.b.map (ambientBase (K:=K))).map f=d.b.map liftBase :=
    Matrix.ext fun i j => family_base g P Q hp hq _
  have hc : (d.c.map (ambientBase (K:=K))).map f=d.c.map liftBase :=
    Matrix.ext fun i j => family_base g P Q hp hq _
  unfold offQuad
  rw [VaryingTransferRecovery.recover_map f _ _ _ _ _ _
      (ambient_quadric_unit (K:=K) g d hm),ha,hb,hc,hx,hz]

def recoverVar (g : Fin 9) (d : Data Hull) : Source → A (K:=K)
  | Sum.inl (Sum.inl i) => X (baseVar i)
  | Sum.inl (Sum.inr i) => offFree g d i
  | Sum.inr _ => 0

/-- Recovery of the common-quadric parameters gives a substitution
of the full moving projector frame back into the ambient ring.
This substitution kills only graph parameters, not base parameters. -/
theorem recovery_substitution (g : Fin 9) (d : Data Hull)
    (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z)
    (hfree : ∀ i, familyHom g P Q hp hq (offFree g d i)=X (Sum.inl (Sum.inr i))) :
    ∃ rho : S (K:=K) →+* A (K:=K),
      (∀ q : K,rho (C q)=C q) ∧
      (∀ p, familyHom g P Q hp hq (rho p)=erase p) := by
  let f := familyHom g P Q hp hq
  have hf : constantCoeff.comp f=constantCoeff :=
    substHom_mark _ _
  have hz : ∀ i,constantCoeff (recoverVar (K:=K) g d i)=0 := by
    intro i
    rcases i with (i|i)|i
    · simp [recoverVar]
    · change constantCoeff (offFree g d i)=0
      rw [← DFunLike.congr_fun hf (offFree g d i),RingHom.comp_apply,hfree,constantCoeff_X]
    · simp [recoverVar]
  refine ⟨substHom (recoverVar g d) hz,substHom_C _ _,?_⟩
  intro p
  change subst (familyVar g P Q) (subst (recoverVar g d) p)=subst eraseVar p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
    (hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq))]
  congr 1
  funext i
  rcases i with (i|i)|i
  · change subst (familyVar g P Q) (X (baseVar i))=_
    rw [show subst (familyVar g P Q) (X (baseVar i))=familyVar g P Q (baseVar i) from
      substAlgHom_X (hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq)) _]
    simp [familyVar,RelativeSpectralAmbient.indexOf_base,inBase,eraseVar]
  · exact hfree i
  · simp [recoverVar,eraseVar]

/-- The actual recovered family, relative to the varying target.
The root values are taken in a characteristic-zero splitting field.
They enter only the graph parametrization, not the residual ring. -/
theorem family_exists (g : Fin 9) (d : Data Hull)
    (hm : AtMark constantCoeff g d)
    (t₀ : Target (σ:=Base) (K:=K))
    (ht₀ : FormalQuadricMark.AtMark g t₀)
    (ha₀ : t₀.a=d.a.map (liftBase (K:=K)))
    (hb₀ : t₀.b=d.b.map (liftBase (K:=K)))
    (hc₀ : t₀.c=d.c.map (liftBase (K:=K)))
    (hg₀ : t₀.gamma=gamma)
    (hv₀ : 2*t₀.eta*t₀.delta=params g 0)
    (hv₁ : t₀.eta*t₀.delta*t₀.delta-(t₀.k : S)=params g 1)
    (e l m : K)
    (he : e*e= -algebraMap Rat K (RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hmu : m*m=algebraMap Rat K (MarkedJointOperators.muSq g)) :
    ∃ family : Vars → S (K:=K), ∃ recover : Source → A (K:=K),
      (∀ i,constantCoeff (family i)=0) ∧
      (∀ i,subst family (recover i)=X i) ∧
      (∀ i,subst family (ClosureFromGraphFamilies.liftF (K:=K)
        (RelativeSpectralAmbient.F g d) i)=0) := by
  have he0 : e≠0 := by
    intro h
    apply (RationalAnchor.quad_units g).1
    apply (algebraMap Rat K).injective
    simpa [h] using he.symm
  have hl0 : l≠0 := by
    intro h
    apply MarkedJointOperators.lambdaSq_ne g
    apply (algebraMap Rat K).injective
    simpa [h] using hl.symm
  have hm0 : m≠0 := by
    intro h
    apply MarkedJointOperators.muSq_ne g
    apply (algebraMap Rat K).injective
    simpa [h] using hmu.symm
  have hl' : l*l= -(constantCoeff (t₀.k : S))⁻¹*constantCoeff t₀.chi := by
    rw [ht₀.k,ht₀.chi,← map_inv₀,← map_neg,← map_mul]
    simpa [MarkedJointOperators.lambdaSq,div_eq_mul_inv,mul_comm,neg_mul] using hl
  obtain ⟨r₀,hr₀,hrl,hrm⟩ := FormalSpectralRoots.exists_roots t₀.eta t₀.chi t₀.k e l m
    (by rw [ht₀.eta]; exact he) hl' (by rw [ht₀.k]; simpa [MarkedJointOperators.muSq] using hmu)
    he0 hl0 hm0
  let t := MovingTargetFunctor.mapTarget erase t₀
  let r := MovingTargetFunctor.mapRoots erase t₀ r₀
  have her : constantCoeff.comp (erase (K:=K))=constantCoeff := substHom_mark _ _
  have ht : FormalQuadricMark.AtMark g t := MovingTargetFunctor.target_mark erase her g t₀ ht₀
  have ha : t.a=d.a.map (liftBase (K:=K)) := by
    change t₀.a.map erase=_
    rw [ha₀]
    ext i j; exact erase_base _
  have hb : t.b=d.b.map (liftBase (K:=K)) := by
    change t₀.b.map erase=_
    rw [hb₀]
    ext i j; exact erase_base _
  have hc : t.c=d.c.map (liftBase (K:=K)) := by
    change t₀.c.map erase=_
    rw [hc₀]
    ext i j; exact erase_base _
  have hg : t.gamma=gamma := by change t₀.gamma.map erase=_; rw [hg₀,erase_gamma]
  have hv3 : 2*t.eta*t.delta=params g 0 := by
    have h := congrArg (erase (K:=K)) hv₀
    simpa [t,MovingTargetFunctor.mapTarget,erase_params] using h
  have hv4 : t.eta*t.delta*t.delta-(t.k : S)=params g 1 := by
    have h := congrArg (erase (K:=K)) hv₁
    simpa [t,MovingTargetFunctor.mapTarget,erase_params] using h
  have hre : constantCoeff (r.eps : S)=e :=
    (DFunLike.congr_fun her (r₀.eps : S)).trans hr₀
  have hrl' : constantCoeff (r.lam : S)=l :=
    (DFunLike.congr_fun her (r₀.lam : S)).trans hrl
  have hrm' : constantCoeff (r.mu : S)=m :=
    (DFunLike.congr_fun her (r₀.mu : S)).trans hrm
  let p := projectors t r
  let q := ActualMovingGraph.q g e l m
  let z := ActualMovingGraph.t g e
  let B := ActualMovingGraph.basis g e l m he hl hmu
  let x := IntertwinerFormalCoordinates.family (σ:=Base)
    (ActualMovingGraph.A g e l m) (ActualMovingGraph.D g e l m) B
  let W := MovingGraphChart.movingFrame q z p
  obtain ⟨hp,hpc,hps,hpj⟩ := FormalQuadricGraph.projector_properties t r
  obtain ⟨hw,u,hu,hT,hinv,hcoord⟩ := CanonicalMovingGraph.chart (σ:=Base)
    g e l m he hl hmu p hp
    (FormalQuadricMark.mark_projectors g t ht r e l m hre hrl' hrm')
  change IsUnit W at hw
  change top W x=(u : M S) at hu
  let T := transform W x u
  have hs := ActualMovingGraph.invariant_operator p (FormalQuadricGraph.S t r) _
    hpc hps T hinv
  have hj := ActualMovingGraph.invariant_operator p (FormalQuadricGraph.J t) _
    hpc hpj T hinv
  obtain ⟨P,Q,hP,hQ,hquad,h₁,h₂,hTZ⟩ :=
    FormalQuadricGraph.transfer_equations t r T hs hj
  obtain ⟨hPm,hQm⟩ := VaryingTransferRecovery.mark_transfer (σ:=Base)
    g e he0 P Q T (r.eps : S) t.delta hre ht.delta hT
    (by simpa [hg,gamma] using hP) (by simpa [hg,gamma] using hQ) hTZ
  have hPg : Graded 1 P := grade_of_conjugation P 1 (by simpa [hg] using hP)
  have hQg : Graded 0 Q := grade_of_conjugation Q 0 (by simpa [hg] using hQ)
  let f := familyHom g P Q hPm hQm
  have hmark : constantCoeff.comp f=constantCoeff := substHom_mark _ _
  have hq := offQuad_map g d hm P Q hPm hQm hPg hQg
  have hcoeff := VaryingTransferRecovery.recovered_coefficients g t ht P Q hPm hQm hquad
  rw [ha,hb,hc] at hcoeff
  rw [hcoeff] at hq
  have hfree : ∀ i,f (offFree g d i)=X (Sum.inl (Sum.inr i)) := by
    intro i
    unfold offFree
    rw [map_sub,substHom_C]
    have hqi := congrFun hq (Fin.ofNat 5 (3+i.val))
    change f (offQuad g d (Fin.ofNat 5 (3+i.val)))=_ at hqi
    rw [QuadricRecovery.free,hqi]
    fin_cases i <;>
      simp [VaryingTransferRecovery.coefficientVector,hv3,hv4,params]
  obtain ⟨rho,hrC,hrho⟩ := recovery_substitution g d P Q hPm hQm hfree
  let W₀ := MovingGraphChart.movingFrame q z (projectors t₀ r₀)
  have hW₀ : IsUnit W₀ := by
    obtain ⟨ho,hc,hi⟩ := InvariantProjectors.marked_projectors g e l m he hl hmu
    exact MovingGraphChart.frame_unit q z _ 
      (FormalQuadricMark.mark_projectors g t₀ ht₀ r₀ e l m hr₀ hrl hrm) ho hc
  have hWmap : BlockCoefficientMap.map erase W₀=W := by
    rw [MovingTargetFunctor.map_movingFrame q z erase (substHom_C _ _)]
    congr 1
    funext i
    exact MovingTargetFunctor.map_projectors erase (substHom_C _ _) t₀ r₀ i
  let V := BlockCoefficientMap.map rho W₀
  have hV : IsUnit V := hW₀.map (BlockCoefficientMap.hom rho)
  have hVW : BlockCoefficientMap.map f V=W := by
    rw [← hWmap]
    ext i j : 1
    ext a b
    exact hrho _
  let T' := (RelativeSpectralAmbient.transferX g).map (castA (K:=K))+
    rho (r₀.eps : S) • ((RelativeSpectralAmbient.transferZ g).map (castA (K:=K))+
      QuadricOperatorFamily.scalar (rho t₀.delta))
  have hTf : T'.map f=T := by
    have ⟨hx,hz⟩ := family_transfer g P Q hPm hQm hPg hQg
    rw [Matrix.map_add,MovingTargetFunctor.map_smul,Matrix.map_add,
      MovingTargetFunctor.map_scalar,hx,hz,hrho,hrho,hTZ]
    rfl
  obtain ⟨G,hG⟩ := VaryingGraphRecovery.recover_off_shell f hmark W V x T'
    hw hV hVW u hu hTf
  let rec : Source → A (K:=K) := fun i => match i with
    | Sum.inl (Sum.inl j) => X (baseVar j)
    | Sum.inl (Sum.inr j) => offFree g d j
    | Sum.inr j => ∑ k : Fin 8 × Fin 8,
        C (IntertwinerFormalCoordinates.weight (ActualMovingGraph.A g e l m)
          (ActualMovingGraph.D g e l m) B j k)*G k.1 k.2
  refine ⟨familyVar g P Q,rec,family_centered g P Q hPm hQm,?_,?_⟩
  · intro i
    change f (rec i)=X i
    rcases i with (i|i)|i
    · change f (X (baseVar i))=_
      rw [show f (X (baseVar i))=familyVar g P Q (baseVar i) from
        substAlgHom_X (hasSubst_of_constantCoeff_zero (family_centered g P Q hPm hQm)) _]
      simp [familyVar,RelativeSpectralAmbient.indexOf_base,inBase]
    · exact hfree i
    · simp only [rec,map_sum,map_mul,substHom_C]
      have hgentry (a b : Fin 8) : f (G a b)=x a b := congrFun (congrFun hG a) b
      simp_rw [hgentry]
      exact hcoord i
  · exact family_vanishes g d P Q hPm hQm hPg hQg h₁ (by simpa [ha,hb,hc] using h₂)

end
end Brent.Paper2.Residual.RelativeMovingChart
