import Brent.Paper2.Residual.ActualAnchorRank84
import Brent.Paper2.Nonlinear.SmallDet

/-! The five-row combined common-quadric solve at all nine actual
reference groups. The rows and coefficients are reconstructed from
the physical rank-84 anchor, including the divided references. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def quadIndex (i : Fin 128) : I × I :=
  (Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)

def quadWords (G : Group) : Fin 5 → M :=
  ![G.a,1,G.c*G.c,G.b*G.c,G.b*G.b]
def transferWords (G : Group) : Fin 5 → M :=
  ![0,0,G.Z*G.Z,G.Z,1]

def quadMatrix (g : Fin 9) : Matrix (Fin 128) (Fin 5) F :=
  let G := group g
  fun i j => let (r,c) := quadIndex i
    (if i.val<64 then quadWords G j else transferWords G j) r c

def quadRhs (g : Fin 9) (i : Fin 128) : F :=
  let G := group g
  let (r,c) := quadIndex i;
  -(if i.val<64 then G.a*G.a else G.X*G.X) r c

def quadRows (g : Fin 9) : Fin 5 → Fin 128 :=
  ![![0,9,18,64,65],![0,1,2,64,65],![0,1,2,64,65],
    ![0,1,18,64,65],![0,1,2,64,65],![2,0,3,64,65],
    ![0,9,16,64,65],![2,0,3,64,65],![0,1,16,64,65]] g

def quadCoeff (g : Fin 9) : Fin 5 → F :=
  ![![222,1242,1556,2658,1726],![3670,394,506,816,3380],
    ![479,3307,109,2560,3228],![2720,2257,2908,2574,1686],
    ![310,3394,2270,1308,3735],![982,182,799,2657,3761],
    ![305,1502,2745,1280,2441],![3453,2280,1172,2508,1663],
    ![2612,1331,1280,3697,2612]] g

def quadMinor (g : Fin 9) : Matrix (Fin 5) (Fin 5) F :=
  (quadMatrix g).submatrix (quadRows g) id

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_checks : ∀ g : Fin 9, ∀ i : Fin 128,
    (quadMatrix g).mulVec (quadCoeff g) i=quadRhs g i := by
  intro g
  -- Transport the original fields before finite arithmetic. The coefficient
  -- bindings have already certified all physical reference inversions.
  simp only [quadMatrix, quadWords, transferWords, quadRhs,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.X_binding,
    ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem quad_inverse : ∀ g : Fin 9, ∀ i j : Fin 5,
    (inverse (quadMinor g)*quadMinor g) i j=(1 : Matrix (Fin 5) (Fin 5) F) i j := by
  intro g
  simp only [quadMinor, quadMatrix, quadWords, transferWords,
    ActualAnchorSpectralData.a_binding, ActualAnchorSpectralData.b_binding,
    ActualAnchorSpectralData.c_binding, ActualAnchorSpectralData.Z_binding]
  fin_cases g <;> decide +kernel

theorem quad_minor_ne_zero (g : Fin 9) : (quadMinor g).det≠0 := by
  apply Residual.InverseReplay.det_nonzero
  rw [← inverse_eq]
  exact Matrix.ext (quad_inverse g)

def eta (g : Fin 9) := quadCoeff g 2
def delta (g : Fin 9) := quadCoeff g 3/(2*eta g)
def kappa (g : Fin 9) := eta g*(delta g)^2-quadCoeff g 4
def chi (g : Fin 9) := (quadCoeff g 0)^2/4-quadCoeff g 1

theorem quad_units : ∀ g : Fin 9, eta g≠0 ∧ kappa g≠0 ∧ chi g≠0 := by decide +kernel

end Brent.Paper2.Residual.ActualAnchor
