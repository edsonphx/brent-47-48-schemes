import Brent.Paper2.Geometry.MovingCoreFrameCleared

/-! Exact polynomial replay of the moving frame. The checks refer to
the actual raw dictionary and normalized archive, not to sampled points.
All fraction equalities are cross multiplied before kernel reduction. -/
namespace Brent.Paper2.Geometry.MovingCoreFrameData
open Archive.SparseRat Archive.TransportCheck Archive.SparsePullback
open scoped BigOperators

def rawPair (s : Fin 16) (m : Fin 3) (i : Fin 8) : Fin 59 × Fin 59 :=
  ActualCore.pair (s, MarkedCoreFrameBridge.rawMode m, i)

theorem mono_product (t : Term 6) :
    mono t = MvPolynomial.C t.2 * ∏ i : Fin 6, MvPolynomial.X i ^ t.1 i := by
  rw [mono,MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  · simp [ex]
  · intro i; simp

theorem raw_dictionary_binding (i : Fin 59) :
    denote (raw i).num =
      denote (raw i).den * MvPolynomial.rename Fin.castSucc (ActualCore.poly i) := by
  fin_cases i <;>
    simp [raw,rawDictionary,denote,mono_product,ActualCore.poly,Fin.prod_univ_succ] <;>
    ring

def rawError (s : Fin 16) (m : Fin 3) (i : Fin 8) : Poly :=
  let a := raw (rawPair s m i).1
  let b := raw (rawPair s m i).2
  let v := rawVector s m
  mulN (mulN v.den a.num) b.den ++
    neg (mulN (mulN (vecNum v i) b.num) a.den)

def normError (s : Fin 16) (m : Fin 3) (i : Fin 8) : Poly :=
  let v := normVector s m
  let a := Archive.NormalizedSection.factor s m i
  mulN v.den (Archive.NormalizedSection.num a) ++
    neg (mulN (vecNum v i) (Archive.NormalizedSection.den a))

def movingError (s : Fin 16) (m : Fin 3) (i : Fin 8) : Poly :=
  let v := rawVector s m
  let w := normVector s m
  let f := frameMatrix m
  let a := weight s m
  mulN (mulN (normal (sumFin (fun j => mulN (matNum f i j) (vecNum v j))))
    w.den) a.den ++
    neg (mulN (mulN (mulN f.den v.den) a.num) (vecNum w i))

def scaleError (s : Fin 16) : Poly :=
  prodFin (fun m : Fin 3 => (weight s m).num) ++
    neg (prodFin (fun m : Fin 3 => (weight s m).den))

def inverseError (reverse : Bool) (m : Fin 3) (i j : Fin 8) : Poly :=
  let a := if reverse then inverseMatrix m else frameMatrix m
  let b := if reverse then frameMatrix m else inverseMatrix m
  normal (sumFin (fun k => mulN (matNum a i k) (matNum b k j))) ++
    neg (if i=j then mulN a.den b.den else [])

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem raw_checked : ∀ s m i, check (rawError s m i)=true := by decide +kernel
theorem norm_checked : ∀ s m i, check (normError s m i)=true := by decide +kernel
theorem moving_checked : ∀ s m i, check (movingError s m i)=true := by decide +kernel
theorem scale_checked : ∀ s, check (scaleError s)=true := by decide +kernel
/- The two inverse products are independent closed certificates. Keep
their kernel reductions in separate declarations, so neither check
needs to elaborate the complete two-direction product. -/
private theorem inverse_checked_forward : ∀ m i j,
    check (inverseError false m i j)=true := by decide +kernel

private theorem inverse_checked_reverse : ∀ m i j,
    check (inverseError true m i j)=true := by decide +kernel

theorem inverse_checked : ∀ b m i j, check (inverseError b m i j)=true := by
  intro b
  cases b
  · exact inverse_checked_forward
  · exact inverse_checked_reverse

theorem raw_den_unit : ∀ s m, mark (rawVector s m).den≠0 := by decide +kernel
theorem norm_den_unit : ∀ s m, mark (normVector s m).den≠0 := by decide +kernel
theorem frame_den_unit : ∀ m, mark (frameMatrix m).den≠0 := by decide +kernel
theorem inverse_den_unit : ∀ m, mark (inverseMatrix m).den≠0 := by decide +kernel
theorem weight_den_unit : ∀ s m, mark (weight s m).den≠0 := by decide +kernel
theorem weight_num_unit : ∀ s m, mark (weight s m).num≠0 := by decide +kernel
theorem raw_dictionary_den_unit : ∀ i, mark (raw i).den≠0 := by decide +kernel

theorem raw_identity (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    let a := raw (rawPair s m i).1
    let b := raw (rawPair s m i).2
    let v := rawVector s m
    denote v.den * denote a.num * denote b.den =
      denote (vecNum v i) * denote b.num * denote a.den := by
  have h := zero_of_check _ (raw_checked s m i)
  simp only [rawError,denote_append,denote_neg,denote_mulN,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem norm_identity (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    let v := normVector s m
    let a := Archive.NormalizedSection.factor s m i
    denote v.den * denote (Archive.NormalizedSection.num a) =
      denote (vecNum v i) * denote (Archive.NormalizedSection.den a) := by
  have h := zero_of_check _ (norm_checked s m i)
  simpa only [normError,denote_append,denote_neg,denote_mulN,← sub_eq_add_neg,
    sub_eq_zero] using h

theorem moving_identity (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    (∑ j : Fin 8, denote (matNum (frameMatrix m) i j) *
      denote (vecNum (rawVector s m) j)) *
      denote (normVector s m).den * denote (weight s m).den =
    denote (frameMatrix m).den * denote (rawVector s m).den *
      denote (weight s m).num * denote (vecNum (normVector s m) i) := by
  have h := zero_of_check _ (moving_checked s m i)
  simpa only [movingError,denote_append,denote_neg,denote_mulN,denote_normal,
    denote_sumFin,← sub_eq_add_neg,sub_eq_zero] using h

theorem scale_identity (s : Fin 16) :
    (∏ m : Fin 3, denote (weight s m).num) =
      ∏ m : Fin 3, denote (weight s m).den := by
  have h := zero_of_check _ (scale_checked s)
  simpa only [scaleError,denote_append,denote_neg,denote_prodFin,
    ← sub_eq_add_neg,sub_eq_zero] using h

theorem inverse_identity (b : Bool) (m : Fin 3) (i j : Fin 8) :
    let a := if b then inverseMatrix m else frameMatrix m
    let c := if b then frameMatrix m else inverseMatrix m
    (∑ k : Fin 8, denote (matNum a i k)*denote (matNum c k j)) =
      if i=j then denote a.den*denote c.den else 0 := by
  have h := zero_of_check _ (inverse_checked b m i j)
  by_cases hij : i=j
  · simpa only [inverseError,hij,if_true,denote_append,denote_neg,denote_normal,
      denote_sumFin,denote_mulN,← sub_eq_add_neg,sub_eq_zero] using h
  · simpa only [inverseError,hij,if_false,denote_append,denote_neg,denote_normal,
      denote_sumFin,denote_mulN,denote_nil,neg_zero,add_zero] using h

end Brent.Paper2.Geometry.MovingCoreFrameData
