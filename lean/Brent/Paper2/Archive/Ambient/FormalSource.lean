import Brent.Paper2.Archive.Ambient.SeriesJets
import Brent.Paper2.Archive.Ambient.NormalComplement
import Brent.Paper2.Archive.Ambient.ReverseLift
import Brent.Paper2.Archive.Transport.Data

/-! The unrestricted formal source before the invertible symmetry action.
All 499 source variables are retained; the first 141 do not enter the
unacted tensor factors. The six base and 352 anchored coordinates are
the actual source parameters. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open SparseRat TransportCheck Differential MvPowerSeries
open scoped BigOperators

abbrev Source := Fin 499
abbrev Normal := Fin 1805
abbrev Params := Source ⊕ Normal
abbrev S := MvPowerSeries Params Rat

def baseIndex (i : Fin 6) : Source := ⟨141+i.val,by omega⟩
def coreIndex (i : Fin 352) : Source := ⟨147+i.val,by omega⟩

noncomputable def base (i : Fin 6) : S := 1+X (Sum.inl (baseIndex i))
noncomputable def evaluation : P 6 →+* S := MvPolynomial.eval₂Hom C base

theorem base_mark (i : Fin 6) : constantCoeff (base i)=1 := by simp [base]

theorem eval_mark_series (p : Poly) : constantCoeff (evaluation (denote p))=mark p := by
  have h : constantCoeff.comp evaluation=MvPolynomial.eval (fun _ : Fin 6 => (1 : Rat)) := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [evaluation]
    · intro j; simp [evaluation,base_mark]
  rw [← RingHom.comp_apply,h,eval_mark]

noncomputable def value (p : Poly) : S := evaluation (denote p)
noncomputable def fraction (n d : Poly) : S := value n*(value d)⁻¹

theorem value_mark (p : Poly) : constantCoeff (value p)=mark p := eval_mark_series p

theorem fraction_eq (n d : Poly) (hd : mark d≠0) :
    value d*fraction n d=value n := by
  have hu : constantCoeff (value d)≠0 := by rw [value_mark]; exact hd
  unfold fraction
  calc
    _ = value n*(value d*(value d)⁻¹) := by ring
    _ = _ := by rw [MvPowerSeries.mul_inv_cancel _ hu,mul_one]

theorem fraction_mark (n d : Poly) :
    constantCoeff (fraction n d)=fractionMark n d := by
  simp [fraction,fractionMark,div_eq_mul_inv,value_mark,constantCoeff_inv]

theorem unit_value (p : Poly) (hp : mark p≠0) : IsUnit (value p) :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by rwa [value_mark]))

noncomputable def v (m : Fin 3) (i : Fin 16) (j : Fin 8) : S :=
  fraction (emb m i j) (embDen m)
noncomputable def o (q : Fin 32) (m : Fin 3) (i : Fin 16) : S :=
  fraction (outer q m i) (outDen m)
noncomputable def target (e : Equation) : S :=
  fraction (ActualTransport.actual.tensorNum e) (ActualTransport.actual.tensorDen e)

noncomputable def core (q : Fin 16) (m : Fin 3) (i : Fin 8) : S :=
  C (coreMark q m i)+∑ j : Fin 352,
    if freeSlot j=(q,m,i) then X (Sum.inl (coreIndex j)) else 0

theorem core_mark (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    constantCoeff (core q m i)=coreMark q m i := by
  simp [core,map_sum,apply_ite constantCoeff]

noncomputable def source (s : Fin 48) (m : Fin 3) (i : Fin 16) : S :=
  match coreAt s with
  | some q => mappedCore v core q m i
  | none => o (exteriorAt s) m i

theorem source_mark (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    constantCoeff (source s m i)=sparseMark s m i := by
  unfold source sparseMark
  split <;> simp [mappedCore,map_sum,v,o,fraction_mark,core_mark,vMark,oMark]

theorem v_fraction (m : Fin 3) (i : Fin 16) (j : Fin 8) :
    value (embDen m)*v m i j=value (emb m i j) :=
  fraction_eq _ _ (embDen_mark m)

theorem o_fraction (q : Fin 32) (m : Fin 3) (i : Fin 16) :
    value (outDen m)*o q m i=value (outer q m i) :=
  fraction_eq _ _ (outDen_mark m)

theorem target_fraction (e : Equation) :
    value (ActualTransport.actual.tensorDen e)*target e=value (ActualTransport.actual.tensorNum e) :=
  fraction_eq _ _ (ActualTransport.tensor_den_mark e)

theorem offshell (i : Large) :
    ambientError evaluation v o core i=(Matrix.of (embedTensor v)).mulVec (coreError core target) i :=
  moving_offshell evaluation v o core target v_fraction
    (fun m => unit_value _ (embDen_mark m)) o_fraction
    (fun m => unit_value _ (outDen_mark m)) target_fraction
    (fun e => unit_value _ (ActualTransport.tensor_den_mark e)) i

theorem pivots_exact (m : Fin 3) (i j : Fin 8) :
    v m (pivots m i) j=if i=j then 1 else 0 :=
  pivot_fractions evaluation v v_fraction (fun m => unit_value _ (embDen_mark m)) m i j

end Brent.Paper2.Archive.AmbientChart.FormalSource
