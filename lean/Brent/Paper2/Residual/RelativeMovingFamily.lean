import Brent.Paper2.Residual.RelativeSpectralAmbient
import Brent.Paper2.Spectral.VaryingGraphRecovery
import Mathlib.FieldTheory.AlgebraicClosure

/-! Explicit source substitution for the moving target family.
The base coordinates are the actual coordinates of the relative
hull. The other eighteen coordinates are the two common-quadric
coefficients and the sixteen invariant graph coordinates. -/
namespace Brent.Paper2.Residual.RelativeMovingFamily
open scoped BigOperators
open MvPowerSeries Brent.Formal Spectral
open RelativePivotHull (Hull HullVars)
open RelativeSpectralAmbient (Base Source Vars R baseVar transferVar indexOf xIndex zIndex)
open RelativeSpectralCoordinates (Graded)
open TransferJacobian (row col elementary)
open RationalAnchor (group grading quadRows)
open PhysicalGroupPullback (Data AtMark)
open FormalQuadricGraph (Target)
open FormalSpectralRoots (Roots)
open GraphTransport
open BlockCoefficientMap (BM)
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra Rat K]

abbrev S := MvPowerSeries Source K
abbrev A := MvPowerSeries Vars K
abbrev M (F : Type*) := Matrix (Fin 8) (Fin 8) F

def castA : R →+* A (K:=K) := MvPowerSeries.map (algebraMap Rat K)

def inBase (i : HullVars) : S (K:=K) := X (Sum.inl (Sum.inl i))
theorem inBase_zero (i : HullVars) : constantCoeff (inBase (K:=K) i)=0 :=
  constantCoeff_X _

def liftBase : Hull →+* S (K:=K) :=
  (substAlgHom (hasSubst_of_constantCoeff_zero (inBase_zero (K:=K)))).toRingHom.comp
    (MvPowerSeries.map (algebraMap Rat K))

def ambientBase : Hull →+* A (K:=K) :=
  (castA (K:=K)).comp RelativeSpectralAmbient.baseLift

def params (g : Fin 9) (i : Fin 2) : S (K:=K) :=
  C (algebraMap Rat K (QuadricPlane.Anchor.free g i))+X (Sum.inl (Sum.inr i))

def gamma : M (S (K:=K)) := VaryingTransferRecovery.gamma (σ:=Base) (K:=K)

def substHom {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → MvPowerSeries κ K) (hv : ∀ i,constantCoeff (v i)=0) :
    MvPowerSeries ι K →+* MvPowerSeries κ K :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hv)).toRingHom

theorem substHom_C {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → MvPowerSeries κ K) (hv : ∀ i,constantCoeff (v i)=0) (q : K) :
    substHom v hv (C q)=C q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hv)).commutes q

theorem substHom_mark {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → MvPowerSeries κ K) (hv : ∀ i,constantCoeff (v i)=0) :
    constantCoeff.comp (substHom v hv)=constantCoeff := by
  ext p
  have h := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hv) hv
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  change constantCoeff (substHom v hv (p-C (constantCoeff p)))=0 at h
  rw [map_sub,map_sub,substHom_C,constantCoeff_C] at h
  exact sub_eq_zero.mp h

theorem liftBase_mark (p : Hull) :
    constantCoeff (liftBase (K:=K) p)=algebraMap Rat K (constantCoeff p) := by
  unfold liftBase
  rw [RingHom.comp_apply]
  have h := DFunLike.congr_fun
    (substHom_mark (inBase (K:=K)) inBase_zero) (p.map (algebraMap Rat K))
  simpa [substHom,constantCoeff,coeff_map] using h

def eraseVar : Source → S (K:=K)
  | Sum.inl i => X (Sum.inl i)
  | Sum.inr _ => 0

theorem erase_centered (i : Source) :
    constantCoeff (eraseVar (K:=K) i)=0 := by cases i <;> simp [eraseVar]

def erase : S (K:=K) →+* S (K:=K) := substHom eraseVar erase_centered

theorem erase_base (p : Hull) : erase (liftBase (K:=K) p)=liftBase p := by
  change subst eraseVar (subst inBase (p.map (algebraMap Rat K)))=_
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero inBase_zero)
    (hasSubst_of_constantCoeff_zero erase_centered)]
  congr 1
  funext i
  exact substAlgHom_X (hasSubst_of_constantCoeff_zero erase_centered) _

theorem erase_params (g : Fin 9) (i : Fin 2) :
    erase (params (K:=K) g i)=params g i := by
  rw [params,map_add,erase,substHom_C]
  congr 1
  exact substAlgHom_X (hasSubst_of_constantCoeff_zero erase_centered) _

theorem erase_gamma : (gamma (K:=K)).map erase=gamma := by
  ext i j
  exact substHom_C eraseVar erase_centered _

/-- Lift the complete target, including its nonconstant entries.
The three selected rows are a unit automatically by the mark. -/
theorem target (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (hab : Commute d.a d.b) (hac : Commute d.a d.c) (hbc : Commute d.b d.c)
    (hpa : gamma*(d.a.map (liftBase (K:=K)))=(d.a.map liftBase)*gamma)
    (hpb : gamma*(d.b.map (liftBase (K:=K)))= -(d.b.map liftBase)*gamma)
    (hpc : gamma*(d.c.map (liftBase (K:=K)))= -(d.c.map liftBase)*gamma)
    (hspan : ∃ v : Fin 3 → S (K:=K), ∃ L : Matrix (Fin 3) (Fin 2) (S (K:=K)),
      let a := d.a.map (liftBase (K:=K))
      let b := d.b.map (liftBase (K:=K))
      let c := d.c.map (liftBase (K:=K))
      (FormalTargetPlane.base a c).mulVec v=FormalTargetPlane.rhs a ∧
      FormalTargetPlane.base a c*L=FormalTargetPlane.extra b c) :
    ∃ t : Target (σ:=Base) (K:=K), FormalQuadricMark.AtMark g t ∧
      t.a=d.a.map liftBase ∧ t.b=d.b.map liftBase ∧ t.c=d.c.map liftBase ∧
      t.gamma=gamma ∧ 2*t.eta*t.delta=params g 0 ∧
      t.eta*t.delta*t.delta-(t.k : S)=params g 1 := by
  let a := d.a.map (liftBase (K:=K))
  let b := d.b.map (liftBase (K:=K))
  let c := d.c.map (liftBase (K:=K))
  have ha : a.map constantCoeff=ActualGraphAnchor.lift (group g).a := by
    ext i j
    rw [Matrix.map_apply,Matrix.map_apply,liftBase_mark,← Matrix.map_apply,hm.a]
    rfl
  have hb : b.map constantCoeff=ActualGraphAnchor.lift (group g).b := by
    ext i j
    rw [Matrix.map_apply,Matrix.map_apply,liftBase_mark,← Matrix.map_apply,hm.b]
    rfl
  have hc : c.map constantCoeff=ActualGraphAnchor.lift (group g).c := by
    ext i j
    rw [Matrix.map_apply,Matrix.map_apply,liftBase_mark,← Matrix.map_apply,hm.c]
    rfl
  have hunit : IsUnit (FormalTargetPlane.pivot g a c).det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    have hp : (FormalTargetPlane.pivot g a c).map constantCoeff=
        (RationalAnchor.targetMinor g).map (algebraMap Rat K) := by
      rw [← QuadricPlane.Anchor.pivot_binding]
      ext i j
      fin_cases j <;> simp [FormalTargetPlane.pivot,FormalTargetPlane.base,
        FormalTargetPlane.baseWords,FormalTargetPlane.rowIndex,FormalTargetPlane.rows,
        QuadricPlane.Anchor.base,RationalAnchor.quadMatrix,RationalAnchor.quadWords,
        RationalAnchor.quadIndex,ha,hc,← Matrix.map_mul,ActualGraphAnchor.lift]
    rw [hp,← RingHom.map_det]
    exact (RationalAnchor.target_minor_nonzero g).isUnit.map (algebraMap Rat K)
  have hgg : gamma (K:=K)*gamma=1 := by
    unfold gamma VaryingTransferRecovery.gamma VaryingTransferRecovery.mat
    rw [← Matrix.map_mul,show grading*grading=1 by decide,Matrix.map_one]
  have hgm : (gamma (K:=K)).map constantCoeff=ActualGraphAnchor.gamma :=
    VaryingTransferRecovery.mark grading
  exact FormalTargetData.from_plane g a b c gamma (params g)
    (by show a*b=b*a; rw [← Matrix.map_mul,← Matrix.map_mul,hab.eq])
    (by show a*c=c*a; rw [← Matrix.map_mul,← Matrix.map_mul,hac.eq])
    (by show b*c=c*b; rw [← Matrix.map_mul,← Matrix.map_mul,hbc.eq])
    hpa hpb hpc hgg ha hb hc hgm
    (by intro i; simp [params]) hunit hspan

def familyVar (g : Fin 9) (P Q : M (S (K:=K))) (i : Vars) : S (K:=K) :=
  match indexOf i with
  | Sum.inl j => inBase j
  | Sum.inr j =>
    let l := Fin.ofNat 32 j.val
    if j.val<32 then P (row l) (col 1 l)-C (algebraMap Rat K ((group g).X (row l) (col 1 l)))
    else Q (row l) (col 0 l)-C (algebraMap Rat K ((group g).Z (row l) (col 0 l)))

theorem family_centered (g : Fin 9) (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z) (i : Vars) :
    constantCoeff (familyVar g P Q i)=0 := by
  unfold familyVar
  split
  · exact inBase_zero _
  · split <;> simp [← Matrix.map_apply,hp,hq,ActualGraphAnchor.lift]

def familyHom (g : Fin 9) (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z) :
    A (K:=K) →+* S (K:=K) :=
  substHom (familyVar g P Q) (family_centered g P Q hp hq)

theorem family_base (g : Fin 9) (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z) (p : Hull) :
    familyHom g P Q hp hq (ambientBase p)=liftBase p := by
  change subst (familyVar g P Q) ((subst RelativeSpectralAmbient.baseIn p).map
    (algebraMap Rat K))=_
  rw [map_subst (hasSubst_of_constantCoeff_zero RelativeSpectralAmbient.baseIn_zero)]
  rw [subst_comp_subst_apply]
  · congr 1
    funext i
    simp only [RelativeSpectralAmbient.baseIn,map_X]
    rw [show subst (familyVar g P Q) (X (baseVar i))=familyVar g P Q (baseVar i) from
      substAlgHom_X (hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq)) _]
    rw [familyVar,RelativeSpectralAmbient.indexOf_base]
  · exact hasSubst_of_constantCoeff_zero (by intro i; simp [RelativeSpectralAmbient.baseIn])
  · exact hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq)

/-- A parity-graded physical transfer matrix is reconstructed from
its actual thirty-two packed entries. -/
theorem family_transfer (g : Fin 9) (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z)
    (hP : Graded 1 P) (hQ : Graded 0 Q) :
    ((RelativeSpectralAmbient.transferX g).map (castA (K:=K))).map (familyHom g P Q hp hq)=P ∧
    ((RelativeSpectralAmbient.transferZ g).map (castA (K:=K))).map (familyHom g P Q hp hq)=Q := by
  let f := familyHom g P Q hp hq
  let c := (C : K →+* S).comp (algebraMap Rat K)
  have hc (q : Rat) : f (castA (C q))=c q := by
    simp [f,familyHom,castA,c,substHom_C]
  have hx (j : Fin 32) : f (castA (X (transferVar (xIndex j))))=
      (P-(group g).X.map c) (row j) (col 1 j) := by
    rw [show castA (X (transferVar (xIndex j)))=X (transferVar (xIndex j)) by
      simp [castA]]
    change subst (familyVar g P Q) (X (transferVar (xIndex j)))=_
    rw [show subst (familyVar g P Q) (X (transferVar (xIndex j)))=
      familyVar g P Q (transferVar (xIndex j)) from
      substAlgHom_X (hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq)) _]
    rw [familyVar,RelativeSpectralAmbient.indexOf_transfer]
    simp [xIndex,Fin.ofNat,Nat.mod_eq_of_lt j.isLt,j.isLt,c]
  have hz (j : Fin 32) : f (castA (X (transferVar (zIndex j))))=
      (Q-(group g).Z.map c) (row j) (col 0 j) := by
    rw [show castA (X (transferVar (zIndex j)))=X (transferVar (zIndex j)) by
      simp [castA]]
    change subst (familyVar g P Q) (X (transferVar (zIndex j)))=_
    rw [show subst (familyVar g P Q) (X (transferVar (zIndex j)))=
      familyVar g P Q (transferVar (zIndex j)) from
      substAlgHom_X (hasSubst_of_constantCoeff_zero (family_centered g P Q hp hq)) _]
    rw [familyVar,RelativeSpectralAmbient.indexOf_transfer]
    have hj : Fin.ofNat 32 (32+j.val)=j := by
      apply Fin.ext
      simp [Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
    simp [zIndex,hj,show ¬32+j.val<32 by omega,c]
  have hpx := RelativeSpectralCoordinates.graded_sub hP
    (RelativeCenteredPair.graded_map c (RelativeSpectralAmbient.anchor_X_grade g))
  have hqz := RelativeSpectralCoordinates.graded_sub hQ
    (RelativeCenteredPair.graded_map c (RelativeSpectralAmbient.anchor_Z_grade g))
  constructor
  · have he := RelativeCenteredPair.graded_expansion (1 : Fin 2) _ hpx
    unfold RelativeSpectralAmbient.transferX
    simp only [Matrix.map_add,Matrix.map_sum,RelativeSpectralAmbient.map_smul,
      RelativeSpectralAmbient.map_elementary,hx]
    have h : (((group g).X.map C).map (castA (K:=K))).map f=(group g).X.map c :=
      Matrix.ext fun i j => hc _
    rw [h,he]
    abel
  · have he := RelativeCenteredPair.graded_expansion (0 : Fin 2) _ hqz
    unfold RelativeSpectralAmbient.transferZ
    simp only [Matrix.map_add,Matrix.map_sum,RelativeSpectralAmbient.map_smul,
      RelativeSpectralAmbient.map_elementary,hz]
    have h : (((group g).Z.map C).map (castA (K:=K))).map f=(group g).Z.map c :=
      Matrix.ext fun i j => hc _
    rw [h,he]
    abel

theorem family_vanishes (g : Fin 9) (d : Data Hull)
    (P Q : M (S (K:=K)))
    (hp : P.map constantCoeff=ActualGraphAnchor.lift (group g).X)
    (hq : Q.map constantCoeff=ActualGraphAnchor.lift (group g).Z)
    (hP : Graded 1 P) (hQ : Graded 0 Q)
    (h₁ : bracket P Q=0)
    (h₂ : bracket (d.a.map (liftBase (K:=K))) Q+
      bracket P (d.c.map liftBase)+Q*(d.b.map liftBase)*P-P*(d.b.map liftBase)*Q=0) :
    ∀ i, subst (familyVar g P Q)
      (ClosureFromGraphFamilies.liftF (K:=K) (RelativeSpectralAmbient.F g d) i)=0 := by
  intro i
  let f := familyHom g P Q hp hq
  have ⟨hx,hz⟩ := family_transfer g P Q hp hq hP hQ
  have ha : (((d.a.map RelativeSpectralAmbient.baseLift).map (castA (K:=K))).map f)=
      d.a.map liftBase := Matrix.ext fun i j => family_base g P Q hp hq _
  have hb : (((d.b.map RelativeSpectralAmbient.baseLift).map (castA (K:=K))).map f)=
      d.b.map liftBase := Matrix.ext fun i j => family_base g P Q hp hq _
  have hc : (((d.c.map RelativeSpectralAmbient.baseLift).map (castA (K:=K))).map f)=
      d.c.map liftBase := Matrix.ext fun i j => family_base g P Q hp hq _
  have hfirst : (((bracket (RelativeSpectralAmbient.transferX g)
      (RelativeSpectralAmbient.transferZ g)).map (castA (K:=K))).map f)=0 := by
    simpa only [bracket,Matrix.map_sub,Matrix.map_mul,hx,hz] using h₁
  have hsecond : ((CommutatorVariation.transfer (d.a.map RelativeSpectralAmbient.baseLift)
      (d.b.map RelativeSpectralAmbient.baseLift) (d.c.map RelativeSpectralAmbient.baseLift)
      (RelativeSpectralAmbient.transferX g) (RelativeSpectralAmbient.transferZ g)).map
      (castA (K:=K))).map f=0 := by
    simpa only [CommutatorVariation.transfer,bracket,Matrix.map_add,Matrix.map_sub,
      Matrix.map_mul,ha,hb,hc,hx,hz] using h₂
  change f (castA (RelativeSpectralAmbient.F g d i))=0
  unfold RelativeSpectralAmbient.F GroupBinding.entries
  split
  · exact congrFun (congrFun hfirst _) _
  · exact congrFun (congrFun hsecond _) _

end
end Brent.Paper2.Residual.RelativeMovingFamily
