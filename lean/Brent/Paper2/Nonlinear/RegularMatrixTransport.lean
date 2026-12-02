import Brent.Paper2.Nonlinear.ModularRegularMatrixCore
import Brent.Paper2.Nonlinear.RegularValueTransport

/-! Matrix naturality for regular-value transport. All identities
factor through the same regular ring. The target commutative ring
may have nilpotents, and no target field structure is used. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
variable {R F E S : Type*} [CommRing R] [Field F] [Field E] [CommRing S]
variable (C : Context R F E) (f : R →+* S)
noncomputable section

def transportMatrix {I J : Type*} {A : Matrix I J F} {B : Matrix I J E}
    (h : MatAt C A B) : Matrix I J S := fun i j => transport C f (h i j)

theorem transportMatrix_of_lift {I J : Type*}
    {A : Matrix I J F} {B : Matrix I J E} (h : MatAt C A B)
    (M : Matrix I J R) (hM : M.map C.emb=A) :
    transportMatrix C f h=M.map f := by
  ext i j
  exact transport_of_lift C f (h i j) (M i j) (congrFun (congrFun hM i) j)

theorem transportMatrix_congr {I J : Type*}
    {A A' : Matrix I J F} {B B' : Matrix I J E}
    (hA : MatAt C A B) (hA' : MatAt C A' B') (h : A=A') :
    transportMatrix C f hA=transportMatrix C f hA' := by
  ext i j
  exact transport_congr C f (hA i j) (hA' i j) (congrFun (congrFun h i) j)

@[simp] theorem transportMatrix_zero {I J : Type*} :
    transportMatrix C f (matrix_zero (I:=I) (J:=J) C)=0 := by
  ext i j
  exact transport_zero C f

@[simp] theorem transportMatrix_one {I : Type*} [DecidableEq I] :
    transportMatrix C f (matrix_one (I:=I) C)=1 := by
  rw [transportMatrix_of_lift C f _ (1 : Matrix I I R)
    (Matrix.map_one C.emb (map_zero _) (map_one _))]
  exact Matrix.map_one f (map_zero _) (map_one _)

@[simp] theorem transportMatrix_add {I J : Type*}
    {A A' : Matrix I J F} {B B' : Matrix I J E}
    (hA : MatAt C A B) (hA' : MatAt C A' B') :
    transportMatrix C f (matrix_add C hA hA')=
      transportMatrix C f hA+transportMatrix C f hA' := by
  ext i j
  exact transport_add C f (hA i j) (hA' i j)

@[simp] theorem transportMatrix_sub {I J : Type*}
    {A A' : Matrix I J F} {B B' : Matrix I J E}
    (hA : MatAt C A B) (hA' : MatAt C A' B') :
    transportMatrix C f (matrix_sub C hA hA')=
      transportMatrix C f hA-transportMatrix C f hA' := by
  ext i j
  exact transport_sub C f (hA i j) (hA' i j)

@[simp] theorem transportMatrix_smul {I J : Type*}
    {x : F} {a : E} {A : Matrix I J F} {B : Matrix I J E}
    (hx : At C x a) (hA : MatAt C A B) :
    transportMatrix C f (matrix_smul C hx hA)=
      transport C f hx • transportMatrix C f hA := by
  ext i j
  exact transport_mul C f hx (hA i j)

@[simp] theorem transportMatrix_mul {I J H : Type*} [Fintype J]
    {A : Matrix I J F} {A' : Matrix J H F}
    {B : Matrix I J E} {B' : Matrix J H E}
    (hA : MatAt C A B) (hA' : MatAt C A' B') :
    transportMatrix C f (matrix_mul C hA hA')=
      transportMatrix C f hA*transportMatrix C f hA' := by
  obtain ⟨M,hM,_⟩ := matrix_lift C hA
  obtain ⟨N,hN,_⟩ := matrix_lift C hA'
  rw [transportMatrix_of_lift C f _ (M*N) (by rw [Matrix.map_mul,hM,hN]),
    transportMatrix_of_lift C f hA M hM,transportMatrix_of_lift C f hA' N hN,
    Matrix.map_mul]

@[simp] theorem transportMatrix_transpose {I J : Type*}
    {A : Matrix I J F} {B : Matrix I J E} (hA : MatAt C A B) :
    transportMatrix C f (matrix_transpose C hA)=(transportMatrix C f hA).transpose := rfl

@[simp] theorem transportMatrix_det {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I F} {B : Matrix I I E} (hA : MatAt C A B) :
    transport C f (matrix_det C hA)=(transportMatrix C f hA).det := by
  obtain ⟨M,hM,_⟩ := matrix_lift C hA
  rw [transport_of_lift C f _ M.det
    (by rw [RingHom.map_det,RingHom.mapMatrix_apply,hM]),
    transportMatrix_of_lift C f hA M hM]
  exact RingHom.map_det f M

theorem transportMatrix_det_unit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I F} {B : Matrix I I E} (hA : MatAt C A B) (hB : B.det≠0) :
    IsUnit (transportMatrix C f hA).det := by
  rw [← transportMatrix_det]
  exact transport_unit C f (matrix_det C hA) hB

/-- A generic left inverse specializes to any actual right inverse
of the transported matrix. This remains valid over rings with zero
divisors and provides the moving matrix inverse interface. -/
theorem transportMatrix_inverse_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A A' : Matrix I I F} {B B' : Matrix I I E}
    (hA : MatAt C A B) (hA' : MatAt C A' B') (hleft : A'*A=1)
    (N : Matrix I I S) (hN : transportMatrix C f hA*N=1) :
    transportMatrix C f hA'=N := by
  have hl : transportMatrix C f hA'*transportMatrix C f hA=1 := by
    rw [← transportMatrix_mul]
    rw [transportMatrix_congr C f _ (matrix_one C) hleft,transportMatrix_one]
  calc
    transportMatrix C f hA'=transportMatrix C f hA'*(transportMatrix C f hA*N) := by
      rw [hN,mul_one]
    _=(transportMatrix C f hA'*transportMatrix C f hA)*N := (mul_assoc _ _ _).symm
    _=N := by rw [hl,one_mul]

end
end Brent.Paper2.Nonlinear.ModularRegularAt
