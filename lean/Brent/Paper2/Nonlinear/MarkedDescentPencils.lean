import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Nonlinear.MarkedDescentField
import Brent.Paper2.Nonlinear.FinalRemainder
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsCubic

/-! Map the original source formulas, including the archived eta
correction, rather than replacing them by independently chosen matrices. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentPencils
open Receiving PhysicalReference MarkedDescentNaturality
open scoped BigOperators
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (f : F →+* G)

@[simp] theorem add_map {I J : Type*} (A B : Matrix I J F) :
    (A+B).map f=A.map f+B.map f := by
  ext i j
  exact map_add f _ _
@[simp] theorem sub_map {I J : Type*} (A B : Matrix I J F) :
    (A-B).map f=A.map f-B.map f := by
  ext i j
  exact map_sub f _ _

@[simp] theorem refR_map (b : GraphBase F) (x : F) :
    (refR b x).map f=refR (mapGraph f b) (f x) := by
  simp [refR]
@[simp] theorem weightedZ_map (b : GraphBase F) :
    (weightedZ b).map f=weightedZ (mapGraph f b) := by
  simp [weightedZ,Matrix.map_mul]
@[simp] theorem refU_map (b : GraphBase F) (x : F) :
    (refU b x).map f=refU (mapGraph f b) (f x) := by
  simp [refU,Matrix.map_mul]
@[simp] theorem refJ0_map (b : GraphBase F) (x : F) :
    (refJ0 b x).map f=refJ0 (mapGraph f b) (f x) := by
  simp [refJ0]
@[simp] theorem refA_map (b : GraphBase F) (x : F) :
    (refA b x).map f=refA (mapGraph f b) (f x) := by
  simp [refA,Matrix.map_mul]
@[simp] theorem refS_map (b : GraphBase F) (x : F) :
    f (refS b x)=refS (mapGraph f b) (f x) := by
  have h := refA_map f b x
  unfold refS
  rw [map_div₀,map_sum,map_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun h _) _
@[simp] theorem refB_map (b : GraphBase F) (x : F) :
    f (refB b x)=refB (mapGraph f b) (f x) := by
  have h := congrFun (congrFun
    (show (refS b x • refA b x-refA b x*refA b x).map f=
      f (refS b x) • (refA b x).map f-(refA b x).map f*(refA b x).map f by
        simp [Matrix.map_mul]) 0) 0
  simpa only [entry_map,refS_map,refA_map,refB] using h
@[simp] theorem refJ1_map (b : GraphBase F) (x : F) :
    (refJ1 b x).map f=refJ1 (mapGraph f b) (f x) := by
  simp [refJ1,Matrix.map_mul,Matrix.map_one]

theorem term_map {n : Nat} (x : Fin n → F) (s : String) :
    f (EtaArchive.term x s)=EtaArchive.term (f ∘ x) s := by
  simp [EtaArchive.term,map_prod,Function.comp_def]

theorem eval_map {n : Nat} (x : Fin n → F) (s : String) :
    f (EtaArchive.eval x s)=EtaArchive.eval (f ∘ x) s := by
  unfold EtaArchive.eval
  generalize s.splitOn "."=xs
  induction xs with
  | nil => simp
  | cons a xs ih => simp [term_map,ih]

theorem factors_map (A T z w : F) (i : Fin 19) :
    f (EtaArchive.factors A T z w i)=EtaArchive.factors (f A) (f T) (f z) (f w) i := by
  have hx : f ∘ (![A,T,z,w] : Fin 4 → F)=![f A,f T,f z,f w] := by
    funext i
    fin_cases i <;> rfl
  fin_cases i <;> simp only [EtaArchive.factors,Matrix.cons_val_zero,
    Matrix.cons_val_succ, map_sub,map_add,map_mul,map_ofNat,map_one,eval_map,hx]

theorem slot_map (A T z w : F) (i j : Fin 4) :
    f (EtaArchive.slot A T z w i j)=EtaArchive.slot (f A) (f T) (f z) (f w) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [EtaArchive.slot,Matrix.cons_val_zero,Matrix.cons_val_succ,
      map_div₀,map_mul,map_neg,map_pow,factors_map]

theorem denominator_map (A T s r z w : F) :
    f (EtaArchive.denominator A T s r z w)=
      EtaArchive.denominator (f A) (f T) (f s) (f r) (f z) (f w) := by
  unfold EtaArchive.denominator
  rw [eval_map]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem correction_map (b : GraphBase F) (j : Fin 3) :
    f (EtaArchive.correction b j)=EtaArchive.correction (mapGraph f b) j := by
  have hw : f b.physical.w=(mapGraph f b).physical.w :=
    congrArg PhysicalSource.Base.w (physical_map f b)
  unfold EtaArchive.correction
  rw [map_div₀,map_sum,denominator_map,hw]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,slot_map,hw]
  fin_cases i <;> simp [mapGraph]

def mapSource (s : Source F) : Source G :=
  ⟨mapGraph f s.base,f ∘ s.eta⟩

def mapInput (v : Input F) : Input G := ⟨f v.u,f v.a,f v.b⟩

theorem source_map (b : GraphBase F) :
    mapSource f (EtaArchive.actualSource b)=EtaArchive.actualSource (mapGraph f b) := by
  unfold mapSource EtaArchive.actualSource
  congr 1
  funext j
  exact correction_map f b j

theorem boundaryVector_map (b : GraphBase F) (i : Fin 3) :
    (boundaryVector b i).map f=boundaryVector (mapGraph f b) i := by
  fin_cases i <;> simp [boundaryVector,mapGraph]

theorem boundaryRow_map (b : GraphBase F) (g : Gauge F) (i : Fin 3) (j : Fin 4) :
    f (boundaryRow b g i j)=boundaryRow (mapGraph f b) (mapGauge f g) i j := by
  by_cases hi : i=1
  · simp [boundaryRow,hi]
  · let g' := mapGauge f g
    let b' := mapGraph f b
    let Y := cache (g.V*g.J*boundaryVector b i)
    let Y' := cache (g'.V*g'.J*boundaryVector b' i)
    have hY : Y.map f=Y' := by
      simp [Y,Y',g',b',mapGauge,Matrix.map_mul,boundaryVector_map]
    have hYij (a c : Fin 2) : f (Y a c)=Y' a c :=
      congrFun (congrFun hY a) c
    let beta := Y 0 1/g.B 0 1
    let beta' := Y' 0 1/g'.B 0 1
    have hbeta : f beta=beta' := by
      unfold beta beta'
      rw [map_div₀,hYij]
      rfl
    let alpha := Y 0 0-beta*g.B 0 0
    let alpha' := Y' 0 0-beta'*g'.B 0 0
    have halpha : f alpha=alpha' := by
      unfold alpha alpha'
      rw [map_sub,map_mul,hYij,hbeta]
      rfl
    let e := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
    let e' := (2*alpha'+b'.z*g'.h*beta'/(b'.z+1))/g'.lv
    have he : f e=e' := by
      simp only [e,e',map_div₀,map_add,map_mul,map_ofNat,map_one,halpha,hbeta]
      rfl
    let B := (alpha+g.h*beta) • (1 : M2)-((b.z+1)*beta) • g.Bo
    let B' := (alpha'+g'.h*beta') • (1 : M2)-((b'.z+1)*beta') • g'.Bo
    have hB : B.map f=B' := by
      simp only [B,B',sub_map,smul_map,map_add,map_mul,map_one,Matrix.map_one,halpha,hbeta]
      rfl
    let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj B-e • g.Vo))
    let Ao' := cache (inv (g'.Vo*g'.J)*(g'.lv⁻¹ • adj B'-e' • g'.Vo))
    have hAo : Ao.map f=Ao' := by
      simp only [Ao,Ao',cache_map,Matrix.map_mul,inv_map,sub_map,smul_map,
        map_inv₀,adj_map,hB,he]
      rfl
    have hAoij (a c : Fin 2) : f (Ao a c)=Ao' a c :=
      congrFun (congrFun hAo a) c
    simp only [boundaryRow,hi,if_false]
    change f ((![e,Ao 0 0,Ao 0 1,Ao 1 0] : Fin 4 → F) j)=
      (![e',Ao' 0 0,Ao' 0 1,Ao' 1 0] : Fin 4 → G) j
    fin_cases j
    · exact he
    · exact hAoij 0 0
    · exact hAoij 0 1
    · exact hAoij 1 0

theorem mixing_map (b : GraphBase F) (g : Gauge F) (eta : Fin 3 → F) (i : Fin 3) (j : Fin 4) :
    f (mixing b g eta i j)=mixing (mapGraph f b) (mapGauge f g) (f ∘ eta) i j := by
  unfold mixing
  rw [map_add,map_mul,boundaryRow_map]
  fin_cases i <;> fin_cases j <;> simp [xi,mapGraph]

@[simp] theorem S_map (s : Source F) (v : Input F) :
    (S s v).map f=S (mapSource f s) (mapInput f v) := by
  simp [S,mapSource,mapInput,actual_ruling_map,Matrix.map_one]
@[simp] theorem L_map (s : Source F) (v : Input F) :
    (L s v).map f=L (mapSource f s) (mapInput f v) := by
  simp [L,mapSource,Matrix.map_mul]
theorem L_input_u (s : Source F) (v w : Input F) (h : v.u=w.u) :
    L s v=L s w := by simp [L,S,h]
theorem mn_map (s : Source F) (v : Input F) :
    f (mn s v)=mn (mapSource f s) (mapInput f v) := by
  simp [mn,mapSource,mapInput,mapGraph,actual_ruling_map]
theorem oddMix_map (s : Source F) (v : Input F) (j : Fin 4) :
    f (oddMix s v j)=oddMix (mapSource f s) (mapInput f v) j := by
  simp [oddMix,mapSource,mapInput,mn_map,mixing_map,gauge_map]
theorem qo_map (s : Source F) (v : Input F) :
    f (qo s v)=qo (mapSource f s) (mapInput f v) := by
  simp [qo,oddMix_map]
theorem receiving_map (s : Source F) (v : Input F) (h : Fin 4) :
    (receiving s v h).map f=receiving (mapSource f s) (mapInput f v) h := by
  fin_cases h <;> simp [receiving,mapSource,mapInput,Matrix.map_mul,mn_map,oddMix_map,qo_map]

open ActualNumerators
theorem mixLeft_map (s : Source F) (l m : F) (j : Fin 4) :
    f (mixLeft s l m j)=mixLeft (mapSource f s) (f l) (f m) j := by
  simp [mixLeft,mapSource,mixing_map,gauge_map]
theorem mixRight_map (s : Source F) (l m : F) (j : Fin 4) :
    f (mixRight s l m j)=mixRight (mapSource f s) (f l) (f m) j := by
  simp [mixRight,mapSource,mixing_map,gauge_map]
theorem oddCoefficient_map (s : Source F) (v : Input F) (p : Fin 4 → F) (h : Fin 2) :
    (oddCoefficient s v p h).map f=
      oddCoefficient (mapSource f s) (mapInput f v) (f ∘ p) h := by
  fin_cases h <;> simp [oddCoefficient,mapSource,Matrix.map_mul]
theorem oddAffine_map (s : Source F) (v : Input F) (l m : F) (h : Fin 2) (k : Fin 3) :
    (oddAffine s v l m h k).map f=
      oddAffine (mapSource f s) (mapInput f v) (f l) (f m) h k := by
  have hl : f ∘ mixLeft s l m=mixLeft (mapSource f s) (f l) (f m) :=
    funext (mixLeft_map f s l m)
  have hm : f ∘ mixRight s l m=mixRight (mapSource f s) (f l) (f m) :=
    funext (mixRight_map f s l m)
  fin_cases k <;> simp [oddAffine,oddCoefficient_map,mapSource,hl,hm]
theorem oddAffine_u (s : Source F) (v w : Input F) (hu : v.u=w.u)
    (l m : F) (h : Fin 2) (k : Fin 3) :
    oddAffine s v l m h k=oddAffine s w l m h k := by
  fin_cases k <;> simp [oddAffine,oddCoefficient,L_input_u s v w hu]

theorem evenAffine_map (b : GraphBase F) (x : F) (r : Bool) (k : Fin 3) :
    (evenAffine b x r k).map f=evenAffine (mapGraph f b) (f x) r k := by
  cases r <;> fin_cases k <;> simp [evenAffine]
theorem inverseAffine_map (b : GraphBase F) (x : F) (r : Bool) (k : Fin 3) :
    (inverseAffine b x r k).map f=inverseAffine (mapGraph f b) (f x) r k := by
  cases r <;> fin_cases k <;> simp [inverseAffine]

theorem determinant_map {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    f A.det=(A.map f).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply]

theorem cubicMatrix_map (s : Source F) (v : Input F) :
    (cubicMatrix s v).map f=cubicMatrix (mapSource f s) (mapInput f v) := by
  simp [cubicMatrix,mapSource,mapInput,Matrix.map_mul]
theorem cubic_map (s : Source F) (v : Input F) :
    f (cubic s v)=cubic (mapSource f s) (mapInput f v) := by
  simp [cubic,SmallDet.det4_eq,determinant_map,block_map,cubicMatrix_map]

open ActualCubic
theorem rowDet_map (A B C : Matrix (Fin 4) (Fin 4) F) (r : Fin 4 → Fin 3) :
    f (rowDet A B C r)=rowDet (A.map f) (B.map f) (C.map f) r := by
  simp only [rowDet,SmallDet.det4_eq,determinant_map]
  congr 1
  ext i j
  by_cases hi : r i=0 <;> by_cases hj : r i=1 <;> simp [hi,hj]

theorem coeffCubic_map (A B C : Matrix (Fin 4) (Fin 4) F) :
    CubicReduction.mapCoeff f (coeff A B C)=coeff (A.map f) (B.map f) (C.map f) := by
  simp [coeff,CubicReduction.mapCoeff,rowDet_map]

theorem chartCoeff_map (b : GraphBase F) (l m : F) :
    CubicReduction.mapCoeff f (chartCoeff b l m)=
      chartCoeff (mapGraph f b) (f l) (f m) := by
  have h (A B : CubicReduction.Coeff F) :
      CubicReduction.mapCoeff f (difference A B)=
        difference (CubicReduction.mapCoeff f A) (CubicReduction.mapCoeff f B) := by
    cases A; cases B; simp [CubicReduction.mapCoeff,difference]
  unfold chartCoeff
  rw [h,coeffCubic_map,coeffCubic_map]
  simp [block_map,chartConstant,MatrixScalarMap.map_neg]

end
end Brent.Paper2.Nonlinear.MarkedDescentPencils
