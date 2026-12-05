import Brent.Paper2.BinaryOrbit.RankFingerprintCore

/-! Binary image sizes computed by four-bit column XOR. The original
finite-field image and every public rank fingerprint remain unchanged.
Only two fixed 16-element vector coding facts need finite verification;
the arbitrary-matrix correctness theorem is algebraic. -/
namespace Brent.Paper2.BinaryOrbit

open Brent.Paper2.BinaryScheme
open scoped BigOperators

def vectorCode (v : Vertex → ZMod 2) : Nat :=
  ∑ i : Vertex, if v i = 0 then 0 else 2^i.val

theorem vectorCode_vectorOf : ∀ v : Fin 16,
    vectorCode (vectorOf v) = v.val := by
  decide +kernel

theorem vectorCode_injective : Function.Injective vectorCode := by
  intro u v h
  obtain ⟨a,rfl⟩ := vectorOf_surjective u
  obtain ⟨b,rfl⟩ := vectorOf_surjective v
  rw [vectorCode_vectorOf,vectorCode_vectorOf] at h
  exact congrArg vectorOf (Fin.ext h)

private theorem code_add_finite : ∀ a b : Fin 16,
    vectorCode (vectorOf a + vectorOf b) =
      (vectorCode (vectorOf a) ^^^ vectorCode (vectorOf b)) := by
  decide +kernel

theorem vectorCode_add (u v : Vertex → ZMod 2) :
    vectorCode (u+v) = (vectorCode u ^^^ vectorCode v) := by
  obtain ⟨a,rfl⟩ := vectorOf_surjective u
  obtain ⟨b,rfl⟩ := vectorOf_surjective v
  exact code_add_finite a b

theorem vectorCode_zero : vectorCode (0 : Vertex → ZMod 2) = 0 := by
  decide +kernel

def selectedColumn (A : M2) (v : Fin 16) (i : Vertex) :
    Vertex → ZMod 2 :=
  if v.val.testBit i.val then fun j => A j i else 0

theorem selectedColumn_code (A : M2) (v : Fin 16) (i : Vertex) :
    vectorCode (selectedColumn A v i) =
      if v.val.testBit i.val then vectorCode (fun j => A j i) else 0 := by
  unfold selectedColumn
  split <;> simp only [vectorCode_zero]

theorem mulVec_selected (A : M2) (v : Fin 16) :
    A.mulVec (vectorOf v) =
      selectedColumn A v 0 + selectedColumn A v 1 +
        selectedColumn A v 2 + selectedColumn A v 3 := by
  funext j
  have h (i : Vertex) : A j i * vectorOf v i = selectedColumn A v i j := by
    by_cases hb : v.val.testBit i.val = true <;>
      simp [vectorOf,selectedColumn,hb]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.add_apply,h] <;> abel

def codeFromColumns (c0 c1 c2 c3 : Nat) (v : Fin 16) : Nat :=
  (((if v.val.testBit 0 then c0 else 0) ^^^
     (if v.val.testBit 1 then c1 else 0)) ^^^
     (if v.val.testBit 2 then c2 else 0)) ^^^
     (if v.val.testBit 3 then c3 else 0)

theorem codeFromColumns_eq (A : M2) (v : Fin 16) :
    codeFromColumns (vectorCode (fun j => A j 0)) (vectorCode (fun j => A j 1))
      (vectorCode (fun j => A j 2)) (vectorCode (fun j => A j 3)) v =
      vectorCode (A.mulVec (vectorOf v)) := by
  rw [mulVec_selected]
  simp only [vectorCode_add, selectedColumn_code, codeFromColumns] <;> rfl

/-- Four columns are encoded once. All sixteen vectors are then
handled using small natural-number XORs and natural equality. -/
def fastImageCard (A : M2) : Nat :=
  let c0 := vectorCode (fun j => A j 0)
  let c1 := vectorCode (fun j => A j 1)
  let c2 := vectorCode (fun j => A j 2)
  let c3 := vectorCode (fun j => A j 3)
  (Finset.univ.image (fun v : Fin 16 => codeFromColumns c0 c1 c2 c3 v)).card

theorem fastImageCard_eq (A : M2) : fastImageCard A = imageCard A := by
  have h : (Finset.univ.image (fun v : Fin 16 =>
      codeFromColumns (vectorCode (fun j => A j 0)) (vectorCode (fun j => A j 1))
        (vectorCode (fun j => A j 2)) (vectorCode (fun j => A j 3)) v)) =
      (binaryImage A).image vectorCode := by
    rw [binaryImage, Finset.image_image]
    apply congrArg (fun f : Fin 16 → Nat => Finset.univ.image f)
    funext v
    exact codeFromColumns_eq A v
  unfold fastImageCard imageCard
  rw [h, Finset.card_image_of_injective _ vectorCode_injective]

end Brent.Paper2.BinaryOrbit
