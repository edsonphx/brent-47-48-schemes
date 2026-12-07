import Brent.Paper2.Residual.RelativeGraphClosure
import Brent.Paper2.Residual.RelativeCenteredPair
import Brent.Paper2.Residual.RelativeActualTensor

/-! The actual varying-target ambient spectral equations. The
ten hull coordinates are retained as independent base coordinates.
The sixty-four transfer coordinates have precisely the ordering of
the rational Jacobian certificate; the first forty-six are normal
directions. No target entries are replaced by constants. -/
namespace Brent.Paper2.Residual.RelativeSpectralAmbient
open scoped BigOperators
open MvPowerSeries Brent.Formal Spectral
open RelativePivotHull (Hull HullVars)
open ClosureFromGraphFamilies (liftF)
open RationalAnchor (group spectralCols)
open PhysicalGroupPullback (Data AtMark entries)
open TransferJacobian (row col elementary)
open RelativeCenteredPair (graded_expansion graded_map)
open RelativeSpectralCoordinates (Graded)
open Archive.AmbientChart.SeriesJets (first first_mul first_C first_X)

abbrev Base := HullVars ⊕ Fin 2
abbrev Source := Base ⊕ Fin 16
abbrev Vars := Source ⊕ Fin 46
abbrev R := MvPowerSeries Vars Rat
abbrev M (S : Type*) := Matrix (Fin 8) (Fin 8) S

def baseVar (i : HullVars) : Vars := Sum.inl (Sum.inl (Sum.inl i))
def transferVar (i : Fin 64) : Vars :=
  if h : i.val<46 then Sum.inr ⟨i.val,h⟩
  else if h' : i.val<48 then Sum.inl (Sum.inl (Sum.inr ⟨i.val-46,by omega⟩))
  else Sum.inl (Sum.inr ⟨i.val-48,by omega⟩)

def xIndex (i : Fin 32) : Fin 64 := ⟨i.val,by omega⟩
def zIndex (i : Fin 32) : Fin 64 := ⟨32+i.val,by omega⟩

theorem transfer_normal (i : Fin 64) (j : Fin 46) :
    transferVar i=Sum.inr j ↔ i=spectralCols j := by
  unfold transferVar spectralCols ActualAnchor.spectralCols
  split <;> simp_all [Fin.ext_iff] <;> omega

theorem transfer_injective : Function.Injective transferVar := by decide

noncomputable def baseIn (i : HullVars) : R := X (baseVar i)
theorem baseIn_zero (i : HullVars) : constantCoeff (baseIn i)=0 := constantCoeff_X _
noncomputable def baseLift : Hull →+* R :=
  (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).toRingHom

theorem baseLift_mark (p : Hull) : constantCoeff (baseLift p)=constantCoeff p := by
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero baseIn_zero) baseIn_zero
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  change constantCoeff (baseLift (p-C (constantCoeff p)))=0 at h
  rw [map_sub,map_sub] at h
  have hc : baseLift (C (constantCoeff p))=C (constantCoeff p) :=
    (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).commutes _
  rw [hc,constantCoeff_C] at h
  exact sub_eq_zero.mp h

theorem baseLift_normal (p : Hull) (j : Fin 46) :
    first (Sum.inr j : Vars) (baseLift p)=0 := by
  change coeff (Finsupp.single (Sum.inr j : Vars) 1) (subst baseIn p)=0
  rw [coeff_single_subst baseIn_zero]
  apply Finset.sum_eq_zero
  intro i _
  simp [baseIn,baseVar,coeff_X,Finsupp.single_left_inj one_ne_zero]

noncomputable def transferX (g : Fin 9) : M R :=
  (group g).X.map C+∑ j : Fin 32, X (transferVar (xIndex j)) • elementary 1 j
noncomputable def transferZ (g : Fin 9) : M R :=
  (group g).Z.map C+∑ j : Fin 32, X (transferVar (zIndex j)) • elementary 0 j

def coordinate (g : Fin 9) (d : Data Hull) (i : Fin 64) : Hull :=
  let j := Fin.ofNat 32 i.val
  if i.val<32 then d.X (row j) (col 1 j)-C ((group g).X (row j) (col 1 j))
  else d.Z (row j) (col 0 j)-C ((group g).Z (row j) (col 0 j))

def indexOf : Vars → HullVars ⊕ Fin 64
  | Sum.inr i => Sum.inr (spectralCols i)
  | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i
  | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr ⟨46+i.val,by omega⟩
  | Sum.inl (Sum.inr i) => Sum.inr ⟨48+i.val,by omega⟩

theorem indexOf_transfer : ∀ i, indexOf (transferVar i)=Sum.inr i := by decide
theorem indexOf_base (i : HullVars) : indexOf (baseVar i)=Sum.inl i := rfl

noncomputable def physicalVar (g : Fin 9) (d : Data Hull) (i : Vars) : Hull :=
  Sum.elim X (coordinate g d) (indexOf i)

theorem physical_centered (g : Fin 9) (d : Data Hull)
    (hm : AtMark constantCoeff g d) (i : Vars) :
    constantCoeff (physicalVar g d i)=0 := by
  unfold physicalVar
  split
  · simp
  · unfold coordinate
    split <;> simp [Matrix.map_apply,← hm.X,← hm.Z]

noncomputable def phi (g : Fin 9) (d : Data Hull)
    (hm : AtMark constantCoeff g d) : R →+* Hull :=
  (substAlgHom (hasSubst_of_constantCoeff_zero
    (physical_centered g d hm))).toRingHom

theorem phi_C (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d) (q : Rat) :
    phi g d hm (C q)=C q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero (physical_centered g d hm))).commutes q

theorem phi_X (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d) (i : Vars) :
    phi g d hm (X i)=physicalVar g d i :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero (physical_centered g d hm)) i

theorem phi_mark (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d) :
    constantCoeff.comp (phi g d hm)=constantCoeff := by
  ext p
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero (physical_centered g d hm))
    (physical_centered g d hm)
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  change constantCoeff (phi g d hm (p-C (constantCoeff p)))=0 at h
  rw [map_sub,map_sub,phi_C,constantCoeff_C] at h
  exact sub_eq_zero.mp h

theorem phi_base (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d) (p : Hull) :
    phi g d hm (baseLift p)=p := by
  change subst (physicalVar g d) (subst baseIn p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero baseIn_zero)
    (hasSubst_of_constantCoeff_zero (physical_centered g d hm))]
  have h : (fun i : HullVars => subst (physicalVar g d) (baseIn i))=X := by
    funext i
    change phi g d hm (X (baseVar i))=X i
    rw [phi_X,physicalVar,indexOf_base]
    rfl
  rw [h,subst_self,id_eq]

theorem map_smul {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (s : S) (A : M S) :
    (s • A).map f=f s • A.map f := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem map_elementary {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (e : Nat) (j : Fin 32) :
    (elementary e j : M S).map f=elementary e j := by
  ext i k
  simp [elementary,apply_ite]

theorem anchor_X_grade (g : Fin 9) : Graded 1 (group g).X := by
  have h : ∀ i j : Fin 8, (i.val/4+j.val/4)%2≠1 → (group g).X i j=0 := by
    fin_cases g <;> decide
  exact h

theorem anchor_Z_grade (g : Fin 9) : Graded 0 (group g).Z := by
  have h : ∀ i j : Fin 8, (i.val/4+j.val/4)%2≠0 → (group g).Z i j=0 := by
    fin_cases g <;> decide
  exact h

theorem phi_transferX (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (hX : Graded 1 d.X) : (transferX g).map (phi g d hm)=d.X := by
  have hdiff := RelativeSpectralCoordinates.graded_sub hX
    (graded_map (C : Rat →+* Hull) (anchor_X_grade g))
  have he (j : Fin 32) : phi g d hm (X (transferVar (xIndex j)))=
      (d.X-(group g).X.map C) (row j) (col 1 j) := by
    rw [phi_X,physicalVar,indexOf_transfer]
    simp [coordinate,xIndex,Fin.ofNat,Nat.mod_eq_of_lt j.isLt,j.isLt]
  have hex := graded_expansion (1 : Fin 2) _ hdiff
  rw [transferX,Matrix.map_add,Matrix.map_sum]
  simp_rw [map_smul,he,map_elementary]
  have hconst : ((group g).X.map C).map (phi g d hm)=(group g).X.map C := by
    ext i j; exact phi_C g d hm _
  rw [hconst]
  change (group g).X.map C+_ = _
  rw [hex]
  abel

theorem phi_transferZ (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (hZ : Graded 0 d.Z) : (transferZ g).map (phi g d hm)=d.Z := by
  have hdiff := RelativeSpectralCoordinates.graded_sub hZ
    (graded_map (C : Rat →+* Hull) (anchor_Z_grade g))
  have he (j : Fin 32) : phi g d hm (X (transferVar (zIndex j)))=
      (d.Z-(group g).Z.map C) (row j) (col 0 j) := by
    rw [phi_X,physicalVar,indexOf_transfer]
    have hj : (Fin.ofNat 32 (32+j.val))=j := by
      apply Fin.ext
      simp [Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
    simp [coordinate,zIndex,hj,show ¬32+j.val<32 by omega]
  have hex := graded_expansion (0 : Fin 2) _ hdiff
  rw [transferZ,Matrix.map_add,Matrix.map_sum]
  simp_rw [map_smul,he,map_elementary]
  have hconst : ((group g).Z.map C).map (phi g d hm)=(group g).Z.map C := by
    ext i j; exact phi_C g d hm _
  rw [hconst]
  change (group g).Z.map C+_ = _
  rw [hex]
  abel

noncomputable def F (g : Fin 9) (d : Data Hull) : Fin 64 → R :=
  GroupBinding.entries (bracket (transferX g) (transferZ g))
    (CommutatorVariation.transfer (d.a.map baseLift) (d.b.map baseLift)
      (d.c.map baseLift) (transferX g) (transferZ g)) entries

theorem physical (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (hX : Graded 1 d.X) (hZ : Graded 0 d.Z) (i : Fin 64) :
    phi g d hm (F g d i)=PhysicalGroupPullback.f d i := by
  have ha : (d.a.map baseLift).map (phi g d hm)=d.a := by ext i j; exact phi_base g d hm _
  have hb : (d.b.map baseLift).map (phi g d hm)=d.b := by ext i j; exact phi_base g d hm _
  have hc : (d.c.map baseLift).map (phi g d hm)=d.c := by ext i j; exact phi_base g d hm _
  have hx := phi_transferX g d hm hX
  have hz := phi_transferZ g d hm hZ
  have h1 : (bracket (transferX g) (transferZ g)).map (phi g d hm)=bracket d.X d.Z := by
    rw [bracket,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,hx,hz]
    rfl
  have h2 : (CommutatorVariation.transfer (d.a.map baseLift) (d.b.map baseLift)
      (d.c.map baseLift) (transferX g) (transferZ g)).map (phi g d hm)=
      CommutatorVariation.transfer d.a d.b d.c d.X d.Z := by
    simp only [CommutatorVariation.transfer,bracket,Matrix.map_add,Matrix.map_sub,
      Matrix.map_mul,ha,hb,hc,hx,hz]
  unfold F PhysicalGroupPullback.f GroupBinding.entries
  split <;> first
    | exact congrFun (congrFun h1 _) _
    | exact congrFun (congrFun h2 _) _

/-- The explicit normal directions select precisely the archived
46 transfer columns, with the base variables held fixed. -/
def directions (K : Type*) [Field K] : Matrix Vars (Fin 46) K :=
  fun i j => if i=Sum.inr j then 1 else 0

section Derivative
def deriv (j : Fin 46) (A : M R) : M Rat :=
  fun i k => first (Sum.inr j : Vars) (A i k)

theorem deriv_add (j : Fin 46) (A B : M R) :
    deriv j (A+B)=deriv j A+deriv j B := by ext i k; simp [deriv,first]
theorem deriv_sub (j : Fin 46) (A B : M R) :
    deriv j (A-B)=deriv j A-deriv j B := by ext i k; simp [deriv,first]
theorem deriv_mul (j : Fin 46) (A B : M R) :
    deriv j (A*B)=A.map constantCoeff*deriv j B+deriv j A*B.map constantCoeff := by
  ext i k
  simp only [deriv,Matrix.mul_apply,Matrix.add_apply,Matrix.map_apply,first,map_sum,
    ← first,first_mul,Finset.sum_add_distrib]

theorem deriv_base (j : Fin 46) (A : M Hull) :
    deriv j (A.map baseLift)=0 := by
  ext i k; exact baseLift_normal _ _
theorem mark_base (A : M Hull) : (A.map baseLift).map constantCoeff=A.map constantCoeff := by
  ext i k; exact baseLift_mark _

theorem mark_X (g : Fin 9) : (transferX g).map constantCoeff=(group g).X := by
  ext i k
  simp [transferX,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum]
theorem mark_Z (g : Fin 9) : (transferZ g).map constantCoeff=(group g).Z := by
  ext i k
  simp [transferZ,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum]

theorem deriv_X (g : Fin 9) (j : Fin 46) :
    deriv j (transferX g)=if (spectralCols j).val<32 then
      elementary 1 (Fin.ofNat 32 (spectralCols j).val) else 0 := by
  ext i k
  simp only [deriv,transferX,Matrix.add_apply,Matrix.map_apply,first,map_add,first_C,
    zero_add,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum]
  have hterm (l : Fin 32) :
      coeff (Finsupp.single (Sum.inr j : Vars) 1)
        (X (transferVar (xIndex l))*elementary 1 l i k)=
      if xIndex l=spectralCols j then elementary 1 l i k else 0 := by
    by_cases h : i=row l ∧ k=col 1 l
    · simp [elementary,h,← first,first_X,eq_comm,transfer_normal]
    · simp [elementary,h]
  simp_rw [hterm]
  by_cases hj : (spectralCols j).val<32
  · rw [if_pos hj]
    let l : Fin 32 := ⟨(spectralCols j).val,hj⟩
    have he : xIndex l=spectralCols j := by apply Fin.ext; rfl
    rw [Finset.sum_eq_single l]
    · simp [he,l,Fin.ofNat,Nat.mod_eq_of_lt hj]
    · intro p _ hp
      have hn : xIndex p≠spectralCols j := by
        intro h; apply hp; apply Fin.ext; exact congrArg Fin.val h
      simp [hn]
    · simp
  · rw [if_neg hj,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    have hn : xIndex l≠spectralCols j := by
      intro h; apply hj; rw [← h]; exact l.isLt
    simp [hn]

theorem deriv_Z (g : Fin 9) (j : Fin 46) :
    deriv j (transferZ g)=if (spectralCols j).val<32 then 0 else
      elementary 0 (Fin.ofNat 32 (spectralCols j).val) := by
  ext i k
  simp only [deriv,transferZ,Matrix.add_apply,Matrix.map_apply,first,map_add,first_C,
    zero_add,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum]
  have hterm (l : Fin 32) :
      coeff (Finsupp.single (Sum.inr j : Vars) 1)
        (X (transferVar (zIndex l))*elementary 0 l i k)=
      if zIndex l=spectralCols j then elementary 0 l i k else 0 := by
    by_cases h : i=row l ∧ k=col 0 l
    · simp [elementary,h,← first,first_X,eq_comm,transfer_normal]
    · simp [elementary,h]
  simp_rw [hterm]
  by_cases hj : (spectralCols j).val<32
  · rw [if_pos hj,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    have hn : zIndex l≠spectralCols j := by
      intro h; have hv := congrArg Fin.val h
      change 32+l.val=(spectralCols j).val at hv
      omega
    simp [hn]
  · rw [if_neg hj]
    let l : Fin 32 := ⟨(spectralCols j).val-32,by have := (spectralCols j).isLt; omega⟩
    have he : zIndex l=spectralCols j := by apply Fin.ext; change 32+((spectralCols j).val-32)=_; omega
    have hl : Fin.ofNat 32 (spectralCols j).val=l := by
      apply Fin.ext
      have hlt := (spectralCols j).isLt
      change (spectralCols j).val%32=(spectralCols j).val-32
      omega
    rw [Finset.sum_eq_single l,hl]
    · simp [he]
    · intro p _ hp
      have hn : zIndex p≠spectralCols j := by
        intro h; apply hp; apply Fin.ext
        have hv := congrArg Fin.val h
        change 32+p.val=(spectralCols j).val at hv
        change p.val=(spectralCols j).val-32
        omega
      simp [hn]
    · simp

theorem deriv_first (g : Fin 9) (j : Fin 46) :
    deriv j (bracket (transferX g) (transferZ g))=
      TransferJacobian.dfirst (group g).X (group g).Z
        (deriv j (transferX g)) (deriv j (transferZ g)) := by
  simp only [bracket,deriv_sub,deriv_mul,mark_X,mark_Z,TransferJacobian.dfirst]
  abel

theorem deriv_second (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (j : Fin 46) :
    deriv j (CommutatorVariation.transfer (d.a.map baseLift) (d.b.map baseLift)
      (d.c.map baseLift) (transferX g) (transferZ g))=
      TransferJacobian.dsecond (group g).a (group g).b (group g).c
        (group g).X (group g).Z (deriv j (transferX g)) (deriv j (transferZ g)) := by
  simp only [CommutatorVariation.transfer,TransferJacobian.dsecond,bracket,
    deriv_add,deriv_sub,deriv_mul,deriv_base,mark_base,hm.a,hm.b,hm.c,
    mark_X,mark_Z,Matrix.map_mul,mul_zero,zero_mul,zero_add,add_zero,
    mul_add,add_mul]
  abel

theorem normal_jac (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d)
    (i : Fin 64) (j : Fin 46) :
    first (Sum.inr j : Vars) (F g d i)=Spectral.ActualRelativeMembership.selectedJac g i j := by
  unfold F GroupBinding.entries PhysicalGroupPullback.entries
  simp only [Spectral.ActualRelativeMembership.selectedJac,RationalAnchor.J,
    Nonlinear.Receiving.cache_eq,Matrix.submatrix_apply,id_eq,TransferJacobian.jac]
  split
  · change deriv j (bracket (transferX g) (transferZ g)) _ _ = _
    rw [deriv_first,deriv_X,deriv_Z]
  · change deriv j (CommutatorVariation.transfer (d.a.map baseLift)
      (d.b.map baseLift) (d.c.map baseLift) (transferX g) (transferZ g)) _ _ = _
    rw [deriv_second g d hm,deriv_X,deriv_Z]

theorem jacobian {K : Type*} [Field K] [Algebra Rat K]
    (g : Fin 9) (d : Data Hull) (hm : AtMark constantCoeff g d) :
    Spectral.GraphFamilyMembership.jac (liftF (K:=K) (F g d))*directions K=
      (Spectral.ActualRelativeMembership.selectedJac g).map (algebraMap Rat K) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Sum.inr j)]
  · simp [directions,Spectral.GraphFamilyMembership.jac,liftF,coeff_map,
      ← first,normal_jac g d hm]
  · intro k _ hk; simp [directions,hk]
  · simp
end Derivative

end Brent.Paper2.Residual.RelativeSpectralAmbient
