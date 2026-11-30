import Brent.Paper2.Spectral.FormalQuadricMark
import Brent.Paper2.Spectral.QuadricPlane

/-! Concrete common-quadric coefficient construction. Work with
the actual target rows and solve the three dependent coefficients
over the formal series ring. Only the target word-span identities
are needed; neither graph existence nor transfer equations enter
the construction. -/
namespace Brent.Paper2.Spectral.FormalTargetPlane
open scoped BigOperators
open MvPowerSeries
open FormalQuadricGraph
open Residual.RationalAnchor (group quadCoeff quadRows)
open ActualGraphAnchor (lift)
variable {σ K : Type} [Field K] [CharZero K] [Algebra Rat K] [Fintype σ]

abbrev S := P (σ:=σ) (K:=K)
abbrev M := N (σ:=σ) (K:=K)

def rowIndex (i : Fin 64) : Fin 8 × Fin 8 :=
  (Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)

def baseWords (a c : M) : Fin 3 → M := ![a,1,c*c]
def extraWords (b c : M) : Fin 2 → M := ![b*c,b*b]

def base (a c : M) : Matrix (Fin 64) (Fin 3) S :=
  fun i j => baseWords a c j (rowIndex i).1 (rowIndex i).2
def extra (b c : M) : Matrix (Fin 64) (Fin 2) S :=
  fun i j => extraWords b c j (rowIndex i).1 (rowIndex i).2
def rhs (a : M) : Fin 64 → S :=
  fun i => -(a*a) (rowIndex i).1 (rowIndex i).2

def rows (g : Fin 9) : Fin 3 → Fin 64 :=
  QuadricPlane.Anchor.sel g

def pivot (g : Fin 9) (a c : M) :=
  (base a c).submatrix (rows g) id

noncomputable def solve (g : Fin 9) (a c : M) : Fin 3 → S :=
  (pivot g a c)⁻¹ |>.mulVec (rhs a ∘ rows g)
noncomputable def slopes (g : Fin 9) (a b c : M) :
    Matrix (Fin 3) (Fin 2) S :=
  (pivot g a c)⁻¹*(extra b c).submatrix (rows g) id

noncomputable def dependent (g : Fin 9) (a b c : M)
    (v : Fin 2 → S) : Fin 3 → S :=
  QuadricPlane.affine (solve g a c) (slopes g a b c) v

noncomputable def coefficients (g : Fin 9) (a b c : M)
    (v : Fin 2 → S) : Fin 5 → S :=
  ![dependent g a b c v 0,dependent g a b c v 1,
    dependent g a b c v 2,v 0,v 1]

theorem free (g : Fin 9) (a b c : M) (v : Fin 2 → S) :
    coefficients g a b c v 3=v 0 ∧ coefficients g a b c v 4=v 1 := by
  simp [coefficients]

/-- A certificate of the target-only word span supplies a solution
over every formal parameter value. The dependent coefficients are
computed from the selected minor, not chosen independently. -/
theorem span_solves (g : Fin 9) (a b c : M)
    (hu : IsUnit (pivot g a c).det)
    (hspan : ∃ d : Fin 3 → S, ∃ C : Matrix (Fin 3) (Fin 2) S,
      (base a c).mulVec d=rhs a ∧ base a c*C=extra b c)
    (v : Fin 2 → S) :
    (base a c).mulVec (dependent g a b c v)+(extra b c).mulVec v=rhs a := by
  obtain ⟨d,C,hd,hC⟩ := hspan
  have hd' : (pivot g a c).mulVec d=rhs a ∘ rows g := by
    funext i
    exact congrFun hd (rows g i)
  have hC' : pivot g a c*C=(extra b c).submatrix (rows g) id := by
    ext i j
    exact congrFun (congrFun hC (rows g i)) j
  have hs : solve g a c=d := by
    rw [solve,← hd',← Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  have hsl : slopes g a b c=C := by
    rw [slopes,← hC',← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
  rw [dependent,hs,hsl]
  exact QuadricPlane.affine_solves _ _ _ _ _ hd hC v

theorem quadric (g : Fin 9) (a b c : M)
    (hu : IsUnit (pivot g a c).det)
    (hspan : ∃ d : Fin 3 → S, ∃ C : Matrix (Fin 3) (Fin 2) S,
      (base a c).mulVec d=rhs a ∧ base a c*C=extra b c)
    (v : Fin 2 → S) :
    let q := coefficients g a b c v
    a*a+q 0 • a+q 1 • (1 : M)+q 2 • (c*c)+q 3 • (b*c)+q 4 • (b*b)=0 := by
  dsimp only
  ext i j
  let k : Fin 64 := ⟨8*i.val+j.val,by omega⟩
  have hk : rowIndex k=(i,j) := by
    apply Prod.ext
    · apply Fin.ext
      simp [rowIndex,k,Fin.ofNat]; omega
    · apply Fin.ext
      simp [rowIndex,k,Fin.ofNat]; omega
  have h := congrFun (span_solves g a b c hu hspan v) k
  simp [base,extra,rhs,baseWords,extraWords,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,hk,Pi.add_apply] at h
  simp [coefficients,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination h

/-- The marked three-row solve agrees with the original combined
five-row certificate when the two free coefficients agree. -/
theorem marked_unique (g : Fin 9) (a b c : M) (v : Fin 2 → S)
    (ha : a.map constantCoeff=lift (group g).a)
    (hb : b.map constantCoeff=lift (group g).b)
    (hc : c.map constantCoeff=lift (group g).c)
    (hv : ∀ i, constantCoeff (v i)=
      algebraMap Rat K (QuadricPlane.Anchor.free g i))
    (hu : IsUnit (pivot g a c).det)
    (hspan : ∃ d : Fin 3 → S, ∃ C : Matrix (Fin 3) (Fin 2) S,
      (base a c).mulVec d=rhs a ∧ base a c*C=extra b c) :
    ∀ i, constantCoeff (coefficients g a b c v i)=algebraMap Rat K (quadCoeff g i) := by
  have hB : (base a c).map constantCoeff=
      (QuadricPlane.Anchor.base g).map (algebraMap Rat K) := by
    ext i j
    fin_cases j <;>
      simp [base,baseWords,rowIndex,QuadricPlane.Anchor.base,
        Residual.RationalAnchor.quadMatrix,Residual.RationalAnchor.quadWords,
        Residual.RationalAnchor.quadIndex,ActualGraphAnchor.lift,
        ← Matrix.map_mul,ha,hc]
  have hE : (extra b c).map constantCoeff=
      (QuadricPlane.Anchor.extra g).map (algebraMap Rat K) := by
    ext i j
    fin_cases j <;>
      simp [extra,extraWords,rowIndex,QuadricPlane.Anchor.extra,
        Residual.RationalAnchor.quadMatrix,Residual.RationalAnchor.quadWords,
        Residual.RationalAnchor.quadIndex,ActualGraphAnchor.lift,
        ← Matrix.map_mul,hb,hc]
  have hR : (fun i => constantCoeff (rhs a i))=
      fun i => algebraMap Rat K (QuadricPlane.Anchor.rhs g i) := by
    funext i
    simp [rhs,rowIndex,QuadricPlane.Anchor.rhs,Residual.RationalAnchor.quadRhs,
      Residual.RationalAnchor.quadIndex,← Matrix.map_mul,ha,ActualGraphAnchor.lift]
  let B := (QuadricPlane.Anchor.base g).map (algebraMap Rat K)
  let E := (QuadricPlane.Anchor.extra g).map (algebraMap Rat K)
  let v₀ := fun i => algebraMap Rat K (QuadricPlane.Anchor.free g i)
  let w := fun i => constantCoeff (dependent g a b c v i)
  let w₀ := fun i : Fin 3 => algebraMap Rat K (quadCoeff g (Fin.ofNat 5 i.val))
  have h1 : B.mulVec w+E.mulVec v₀=
      fun i => algebraMap Rat K (QuadricPlane.Anchor.rhs g i) := by
    funext i
    have h := congrArg constantCoeff (congrFun (span_solves g a b c hu hspan v) i)
    simpa [B,E,w,v₀,Matrix.mulVec,dotProduct,map_sum,map_mul,
      ← hB,← hE,← hR,hv] using h
  have h2 : B.mulVec w₀+E.mulVec v₀=
      fun i => algebraMap Rat K (QuadricPlane.Anchor.rhs g i) := by
    funext i
    have h := congrArg (algebraMap Rat K)
      (congrFun (QuadricPlane.Anchor.plane g (QuadricPlane.Anchor.free g)) i)
    simpa [B,E,w₀,v₀,Matrix.mulVec,dotProduct,map_sum,map_mul,
      QuadricPlane.Anchor.marked_plane] using h
  have h3 : B.mulVec w=B.mulVec w₀ := add_right_cancel (h1.trans h2.symm)
  have h4 : IsUnit (B.submatrix (rows g) id).det := by
    change IsUnit (((QuadricPlane.Anchor.base g).submatrix (rows g) id).map
      (algebraMap Rat K)).det
    rw [rows,QuadricPlane.Anchor.pivot_binding,← RingHom.map_det]
    exact (Residual.RationalAnchor.target_minor_nonzero g).isUnit.map (algebraMap Rat K)
  have hw : w=w₀ := by
    apply sub_eq_zero.mp
    apply Closure.mulVec_zero_of_unit_det _ h4
    funext i
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr (congrFun h3 (rows g i))
  intro i
  fin_cases i
  · exact congrFun hw 0
  · exact congrFun hw 1
  · exact congrFun hw 2
  · exact hv 0
  · exact hv 1

end Brent.Paper2.Spectral.FormalTargetPlane
