import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Residual.PhysicalGroupPullback

/-! Specialize every entry of the local-ring coefficient operator
to the exact rational H matrix. The proof applies the actual
normalization, commutator and divided-reference formulas, rather
than assuming that a numerically fitted coefficient matrix is H. -/
namespace Brent.Paper2.Residual.PhysicalCoefficientMark
open scoped BigOperators
open Spectral PhysicalGroupPullback
open RationalAnchor (I group)
open LinearOperators CoefficientMatrix
variable {R : Type*} [CommRing R]

theorem map_smul_matrix (mark : R →+* Rat) (r : R) (A : M R) :
    (r • A).map mark=mark r • A.map mark := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem map_sum_matrix {ι : Type*} (mark : R →+* Rat) (s : Finset ι)
    (A : ι → M R) : (∑ i ∈ s, A i).map mark=∑ i ∈ s, (A i).map mark := by
  ext i j
  simp [Matrix.sum_apply,map_sum]

theorem map_bracket (mark : R →+* Rat) (A B : M R) :
    (bracket A B).map mark=bracket (A.map mark) (B.map mark) := by
  simp [bracket,Matrix.map_sub,Matrix.map_mul]

theorem error_basis_mark (mark : R →+* Rat) (j : Fin 84) (k : I) :
    (errorBasis (R:=R) j k).map mark=RationalAnchor.error j k := by
  ext i l
  simp [errorBasis,RationalAnchor.error,TransferJacobian.elementary,apply_ite]

theorem permuted_mark (mark : R →+* Rat) (g : Fin 9) (j : Fin 84) (k : I) :
    (permutedBasis (R:=R) g j k).map mark=
      RationalAnchor.permute (RationalAnchor.mode g) (RationalAnchor.error j) k := by
  ext i l
  unfold permutedBasis RationalAnchor.permute
  split <;> rename_i h
  · simpa [h] using congrFun (congrFun (error_basis_mark mark j k) i) l
  · split <;> rename_i hh
    · simpa [h,hh] using congrFun (congrFun (error_basis_mark mark j l) k) i
    · simpa [h,hh] using congrFun (congrFun (error_basis_mark mark j l) i) k

theorem combined_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (j : Fin 84) (k : Fin 4) :
    (combinedBasis g d.W j k).map mark=
      RationalAnchor.combine g (RationalAnchor.error j) k := by
  unfold combinedBasis RationalAnchor.combine
  rw [Nonlinear.Receiving.cache_eq,map_sum_matrix]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul_matrix,permuted_mark]
  have h := congrFun (congrFun hm.W k) i
  exact congrArg (fun x : Rat => x •
    RationalAnchor.permute (RationalAnchor.mode g) (RationalAnchor.error j) i) h

def normColumn (g : Fin 9) (j : Fin 84) (k : Fin 3) : M Rat :=
  let G := group g
  let E := RationalAnchor.combine g (RationalAnchor.error j)
  let a := (![G.a,G.b,G.c] : Fin 3 → M Rat) k
  (E k.succ-a*E 0)*G.Yinv

theorem norm_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (j : Fin 84) :
    (da g d (Pi.single j 1)).map mark=normColumn g j 0 ∧
    (db g d (Pi.single j 1)).map mark=normColumn g j 1 ∧
    (dc g d (Pi.single j 1)).map mark=normColumn g j 2 := by
  have hh (a : M R) (k : Fin 4) :
      (normalization a d.Y (errorMap g d.W k) (errorMap g d.W 0)
        (Pi.single j 1)).map mark=
      (RationalAnchor.combine g (RationalAnchor.error j) k-
        a.map mark*RationalAnchor.combine g (RationalAnchor.error j) 0)*
        (group g).Yinv := by
    change ((errorMap g d.W k (Pi.single j 1)-
      a*errorMap g d.W 0 (Pi.single j 1))*(↑d.Y⁻¹ : M R)).map mark=_
    rw [Matrix.map_mul,Matrix.map_sub,Matrix.map_mul,
      errorMap_single,errorMap_single,combined_mark mark g d hm,
      combined_mark mark g d hm,hm.Yinv]
  refine ⟨?_,?_,?_⟩
  · simpa [da,normColumn,hm.a] using hh d.a 1
  · simpa [db,normColumn,hm.b] using hh d.b 2
  · simpa [dc,normColumn,hm.c] using hh d.c 3

def N0 (g : Fin 9) (j : Fin 84) : M Rat :=
  let G := group g
  let u := normColumn g j 0
  let v := normColumn g j 1
  let w := normColumn g j 2;
  -(RationalAnchor.commDiff G.a G.c u w-
    G.X*RationalAnchor.commDiff G.b G.c v w+
    G.Z*RationalAnchor.commDiff G.b G.a v u)

def E0 (g : Fin 9) (j : Fin 84) : M Rat :=
  let G := group g
  let u := normColumn g j 0
  let v := normColumn g j 1
  let w := normColumn g j 2
  bracket u G.Z+bracket G.X w+G.Z*v*G.X-G.X*v*G.Z

theorem numerator_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (h : R) (h0 : mark h=0)
    (e : V R) (j : Fin 84) :
    (numerator g d h e (Pi.single j 1)).map mark=N0 g j := by
  obtain ⟨ha,hb,hc⟩ := norm_mark mark g d hm j
  change (-(comm d.a (d.c+h • dc g d e) (da g d) (dc g d) (Pi.single j 1))+
    d.X*comm d.b (d.c+h • dc g d e) (db g d) (dc g d) (Pi.single j 1)-
    d.Z*comm d.b (d.a+h • da g d e) (db g d) (da g d) (Pi.single j 1)).map mark=_
  rw [comm_apply,comm_apply,comm_apply]
  simp only [Matrix.map_sub,Matrix.map_add,MatrixScalarMap.map_neg,Matrix.map_mul,
    map_bracket,map_smul_matrix,h0,zero_smul,add_zero,ha,hb,hc,
    hm.a,hm.b,hm.c,hm.X,hm.Z,N0,RationalAnchor.commDiff]
  abel

theorem second_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (j : Fin 84) :
    (second g d (Pi.single j 1)).map mark=E0 g j := by
  obtain ⟨ha,hb,hc⟩ := norm_mark mark g d hm j
  rw [second,transfer_apply]
  simp only [CommutatorVariation.transferDelta,Matrix.map_add,Matrix.map_sub,
    Matrix.map_mul,map_bracket,ha,hb,hc,hm.X,hm.Z,E0]

def K0 (g : Fin 9) (j : Fin 84) := N0 g j*(group g).Cinv

def B0 (g : Fin 9) (j : Fin 84) :=
  -(K0 g j*(group g).D)-(if RationalAnchor.moving g then 0 else E0 g j)

theorem anchor_formula (g : Fin 9) (i : Fin 64) (j : Fin 84) :
    RationalAnchor.H g (group g) i j=
      RationalAnchor.entry (K0 g j) (B0 g j) i := by
  simp [RationalAnchor.H,RationalAnchor.Hcol,Nonlinear.Receiving.cache_eq,
    K0,B0,N0,E0,normColumn,Array.getD,neg_mul]

theorem first_column_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (h : R) (h0 : mark h=0)
    (e : V R) (j : Fin 84) :
    (ordinaryFirst (numerator g d h e) d.C (Pi.single j 1)).map mark=K0 g j := by
  change (numerator g d h e (Pi.single j 1)*(↑d.C⁻¹ : M R)).map mark=_
  rw [Matrix.map_mul,numerator_mark mark g d hm h h0 e j,hm.Cinv]
  rfl

theorem second_column_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (h : R) (h0 : mark h=0)
    (e : V R) (j : Fin 84) :
    ((if RationalAnchor.moving g then movingSecond h (numerator g d h e) (second g d) d.C d.D
      else ordinarySecond (numerator g d h e) (second g d) d.C d.D) (Pi.single j 1)).map mark=B0 g j := by
  by_cases hh : RationalAnchor.moving g=true
  · simp only [hh,if_true,movingSecond,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.smul_apply,right,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Matrix.map_sub,MatrixScalarMap.map_neg,Matrix.map_mul,
      first_column_mark mark g d hm h h0 e j,hm.D,map_smul_matrix,h0,zero_smul]
    simp [B0,hh]
  · simp only [hh,if_false,ordinarySecond,LinearMap.sub_apply,LinearMap.neg_apply,
      right,LinearMap.coe_mk,AddHom.coe_mk]
    rw [Matrix.map_sub,MatrixScalarMap.map_neg,Matrix.map_mul,
      second_mark mark g d hm j,first_column_mark mark g d hm h h0 e j,hm.D]
    simp [B0,hh]
    abel

/-- The entire nine-group coefficient binding is entrywise exact
over Q, including the sign and h-dependent term of moving groups. -/
theorem H_mark (mark : R →+* Rat) (g : Fin 9) (d : Data R)
    (hm : AtMark mark g d) (h : R) (h0 : mark h=0) (e : V R) :
    (H g d h e).map mark=RationalAnchor.H g (group g) := by
  ext i j
  change mark (H g d h e i j)=_
  rw [anchor_formula,H,matrix_entry]
  by_cases hi : i.val<32
  · have hh := first_column_mark mark g d hm h h0 e j
    simpa [selected,entries,hi,RationalAnchor.entry] using
      congrFun (congrFun hh (TransferJacobian.row (Fin.ofNat 32 i.val)))
        (TransferJacobian.col 1 (Fin.ofNat 32 i.val))
  · have hh := second_column_mark mark g d hm h h0 e j
    simpa [selected,entries,hi,RationalAnchor.entry] using
      congrFun (congrFun hh (TransferJacobian.row (Fin.ofNat 32 i.val)))
        (TransferJacobian.col 0 (Fin.ofNat 32 i.val))

end Brent.Paper2.Residual.PhysicalCoefficientMark
