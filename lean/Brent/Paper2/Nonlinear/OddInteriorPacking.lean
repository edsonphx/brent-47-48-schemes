import Brent.Paper2.Nonlinear.OddInterior

/-! development contributor: archive-exact coefficient indexing and parity support. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows
open CrossPolynomialOperator (block)
open scoped BigOperators

def column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) : Fin 448 :=
  ⟨224*g.val+112*ch.val+16*k.val+e.val, by
    have hg := g.isLt
    have hc := ch.isLt
    have hk := k.isLt
    have he := e.isLt
    omega⟩

def grade (j : Fin 448) : Fin 2 := Fin.ofNat 2 (j.val/224)
def chartIndex (j : Fin 448) : Fin 2 := Fin.ofNat 2 (j.val/112)
def monIndex (j : Fin 448) : Fin 7 := Fin.ofNat 7 (j.val/16)
def entry (j : Fin 448) : Fin 16 := Fin.ofNat 16 j.val

@[simp] theorem grade_column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    grade (column g ch k e)=g := by
  apply Fin.ext
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have he := e.isLt
  simp [grade,column,Fin.val_ofNat] <;> omega

@[simp] theorem chart_column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    chartIndex (column g ch k e)=ch := by
  apply Fin.ext
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have he := e.isLt
  simp [chartIndex,column,Fin.val_ofNat] <;> omega

@[simp] theorem mon_column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    monIndex (column g ch k e)=k := by
  apply Fin.ext
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have he := e.isLt
  simp [monIndex,column,Fin.val_ofNat] <;> omega

@[simp] theorem entry_column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    entry (column g ch k e)=e := by
  apply Fin.ext
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have he := e.isLt
  simp [entry,column,Fin.val_ofNat] <;> omega

@[simp] theorem column_decode (j : Fin 448) :
    column (grade j) (chartIndex j) (monIndex j) (entry j)=j := by
  apply Fin.ext
  have hj := j.isLt
  simp [column,grade,chartIndex,monIndex,entry,Fin.val_ofNat] <;> omega

def columnEquiv : (Fin 2 × Fin 2 × Fin 7 × Fin 16) ≃ Fin 448 where
  toFun x := column x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun j := (grade j,chartIndex j,monIndex j,entry j)
  left_inv x := by rcases x with ⟨g,ch,k,e⟩; simp
  right_inv := column_decode

section Ring
variable {A : Type*} [CommRing A]

def pack (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A) : Fin 448 → A :=
  fun j => CrossProjectorBinding.vec
    (block (B (chartIndex j) (monIndex j)) (grade j)) (entry j)

def unpackBlock (w : Fin 448 → A) (g ch : Fin 2) (k : Fin 7) :
    Matrix (Fin 4) (Fin 4) A :=
  fun i j => w (column g ch k (Fin.ofNat 16 (4*i.val+j.val)))

theorem unpack_pack (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (g ch : Fin 2) (k : Fin 7) :
    unpackBlock (pack B) g ch k=block (B ch k) g := by
  ext i j
  simp only [unpackBlock,pack,grade_column,chart_column,mon_column,entry_column]
  fin_cases i <;> fin_cases j <;> rfl

/-- Recover all 64 entries, including the forced zero off-diagonal
blocks, from the 16 row-major entries of each even block. -/
def unpack (w : Fin 448 → A) (ch : Fin 2) (k : Fin 7) :
    Matrix (Fin 8) (Fin 8) A :=
  fun i j => if i.val/4=j.val/4 then
    unpackBlock w (Fin.ofNat 2 (i.val/4)) ch k
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else 0

theorem unpack_pack_full (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (he : ∀ ch k,CrossProjectorBinding.Even8 (B ch k)) :
    unpack (pack B)=B := by
  funext ch k
  ext i j
  by_cases hij : i.val/4=j.val/4
  · simp only [unpack,if_pos hij,unpack_pack]
    let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    have hi := i.isLt
    have hj := j.isLt
    have ei : Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 i.val).val)=i := by
      apply Fin.ext
      simp [g,Fin.val_ofNat] <;> omega
    have ej : Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 j.val).val)=j := by
      apply Fin.ext
      simp [g,Fin.val_ofNat] <;> omega
    change B ch k (Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 i.val).val))
      (Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 j.val).val))=B ch k i j
    rw [ei,ej]
  · simp [unpack,hij,he ch k i j hij]


/-- Reconstruction has even support for every vector, without a
physical or rank hypothesis. -/
theorem unpack_even (w : Fin 448 → A) (ch : Fin 2) (k : Fin 7) :
    CrossProjectorBinding.Even8 (unpack w ch k) := by
  intro i j hij
  simp [unpack,hij]

/-- The archive ordering is a genuine two-sided coordinate system:
every vector, not only vectors known to come from physical matrices,
is recovered after unpacking and packing. -/
theorem pack_unpack (w : Fin 448 → A) : pack (unpack w)=w := by
  have h (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
      pack (unpack w) (column g ch k e)=w (column g ch k e) := by
    simp only [pack,grade_column,chart_column,mon_column,entry_column]
    fin_cases g <;> fin_cases e <;> rfl
  funext j
  calc
    pack (unpack w) j =
        pack (unpack w) (column (grade j) (chartIndex j) (monIndex j) (entry j)) :=
      congrArg (pack (unpack w)) (column_decode j).symm
    _ = w (column (grade j) (chartIndex j) (monIndex j) (entry j)) := h _ _ _ _
    _ = w j := congrArg w (column_decode j)

/-- Equality of archive vectors is equivalent to equality of all
fourteen even coefficient matrices, not just of selected rows. -/
theorem pack_eq_iff_even (B C : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (hB : ∀ ch k,CrossProjectorBinding.Even8 (B ch k))
    (hC : ∀ ch k,CrossProjectorBinding.Even8 (C ch k)) :
    pack B=pack C ↔ B=C := by
  constructor
  · intro h
    have e := congrArg unpack h
    rwa [unpack_pack_full B hB,unpack_pack_full C hC] at e
  · intro h
    exact congrArg pack h


theorem pack_zero_blocks (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (h : pack B=0) (g ch : Fin 2) (k : Fin 7) : block (B ch k) g=0 := by
  rw [← unpack_pack B g ch k,h]
  rfl

theorem even_zero_of_blocks (B : Matrix (Fin 8) (Fin 8) A)
    (he : CrossProjectorBinding.Even8 B)
    (hz : ∀ g, block B g=0) : B=0 := by
  ext i j
  by_cases hij : i.val/4=j.val/4
  · let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    have h := congrFun (congrFun (hz g) (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
    have hi := i.isLt
    have hj := j.isLt
    have ei : Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 i.val).val)=i := by
      apply Fin.ext
      simp [g,Fin.val_ofNat]
      omega
    have ej : Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 j.val).val)=j := by
      apply Fin.ext
      simp [g,Fin.val_ofNat]
      omega
    simpa only [block,ei,ej] using h
  · exact he i j hij

theorem pack_injective_even (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (he : ∀ ch k, CrossProjectorBinding.Even8 (B ch k)) (hz : pack B=0) :
    B=0 := by
  have h0 : ∀ ch k,CrossProjectorBinding.Even8
      ((0 : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A) ch k) := by
    intro ch k i j hij
    rfl
  apply (pack_eq_iff_even B 0 he h0).mp
  calc
    pack B = 0 := hz
    _ = pack (0 : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A) := rfl

end Ring

section Actual
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem oddSlots_odd (s : Source K) (v : Input K) (l m : K)
    (h : Fin 2) (hd : (D s.base.physical 1).det≠0) (hs : (S s v).det≠0)
    (k : Fin 3) : PhysicalParityTransport.odd (oddAffine s v l m h k) := by
  fin_cases k
  · exact PhysicalParityTransport.receiver_odd _ _ (by fin_cases h <;> decide)
  · exact PhysicalParityTransport.oddCoefficient_odd s v _ h hd hs
  · exact PhysicalParityTransport.oddCoefficient_odd s v _ h hd hs

theorem inverseSlots_even (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (right : Bool) (hd : (D b.physical 1).det≠0)
    (hr : (PhysicalReference.refR b x).det≠0)
    (hl : (ActualAffineInverse.Lfull b x).det≠0) (k : Fin 3) :
    CubicBalance.even (inverseAffine b x right k) := by
  have h0 := CubicBalance.even_inv (SourceAffineBinding.reference_even b x) hr
  have h1 := PhysicalParityTransport.refJ1_even b u x hd hr hl
  cases right <;> fin_cases k <;>
    simp [inverseAffine] <;>
    first | exact h0 | exact h1 | intro i j h; rfl

/-- Both products contributing to each coefficient have even parity:
odd times even times odd. The eliminated coefficient and its scalar
multiple of the receiving cubic do not alter this support. -/
theorem reduced_entry_off (B J C : Fin 3 → M8 (K:=K))
    (hB : ∀ k, PhysicalParityTransport.odd (B k)) (hJ : ∀ k, CubicBalance.even (J k))
    (hC : ∀ k, PhysicalParityTransport.odd (C k))
    (q : CubicReduction.Coeff K) (ch : Nat) (k : Fin 7)
    (i j : Fin 8) (hij : i.val/4≠j.val/4) :
    CubicReduction.vector (CubicReduction.reduce (commCoeff B J C i j) q) ch k=0 := by
  have hBC (a b c : Fin 3) : (B a*J b*C c) i j=0 :=
    (PhysicalParityTransport.odd_odd (PhysicalParityTransport.odd_even (hB a) (hJ b)) (hC c)) i j hij
  have hCB (a b c : Fin 3) : (C a*J b*B c) i j=0 :=
    (PhysicalParityTransport.odd_odd (PhysicalParityTransport.odd_even (hC a) (hJ b)) (hB c)) i j hij
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.reduce,
    CubicReduction.subtractMultiple,commCoeff,ActualCubic.difference,tripleCoeff,hBC,hCB]

theorem actual_coeff_even {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (ch : Fin 2) (k : Fin 7) :
    CrossProjectorBinding.Even8 (oddMatrix b v l m ch k) := by
  let s := EtaArchive.actualSource b
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hs := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  intro i j hij
  fin_cases ch
  · change CubicReduction.vector (CubicReduction.reduce
        (commCoeff (oddAffine s v l m 0) (inverseAffine b l false)
          (oddAffine s v l m 1) i j) (chartCoeff b l m)) 0 k=0
    exact reduced_entry_off _ _ _ (oddSlots_odd s v l m 0 hd hs)
      (inverseSlots_even b o.graph.physical l false hd o.refL o.gramL)
      (oddSlots_odd s v l m 1 hd hs) _ _ _ _ _ hij
  · change CubicReduction.vector (CubicReduction.reduce
        (commCoeff (oddAffine s v l m 0) (inverseAffine b m true)
          (oddAffine s v l m 1) i j) (chartCoeff b l m)) 1 k=0
    exact reduced_entry_off _ _ _ (oddSlots_odd s v l m 0 hd hs)
      (inverseSlots_even b o.graph.physical m true hd o.refR o.gramR)
      (oddSlots_odd s v l m 1 hd hs) _ _ _ _ _ hij

def actualVector (b : GraphBase K) (v : Input K) (l m : K) : Fin 448 → K :=
  pack (oddMatrix b v l m)

theorem actual_unpack {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    unpack (actualVector b v l m)=oddMatrix b v l m :=
  unpack_pack_full _ (actual_coeff_even o)

theorem actual_unpack_numerators {A : Type*} [CommRing A] (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K} (o : OpenChart b v l m)
    (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hc : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    numerator f b v l m 0 c d =
      liftSeven f (unpack (actualVector b v l m) 0) 0 c d ∧
    numerator f b v l m 1 c d =
      liftSeven f (unpack (actualVector b v l m) 1) 1 c d := by
  rw [actual_unpack o]
  exact ⟨left_lift_odd f o hp hR hO c d hc,right_lift_odd f o hp hR hO c d hc⟩


theorem actual_coeff_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hz : actualVector b v l m=0) :
    oddMatrix b v l m=0 :=
  pack_injective_even _ (actual_coeff_even o) hz

theorem actual_numerators_zero {A : Type*} [CommRing A] (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K} (o : OpenChart b v l m)
    (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (c d : A) (hc : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0)
    (hz : actualVector b v l m=0) :
    numerator f b v l m 0 c d=0 ∧ numerator f b v l m 1 c d=0 := by
  have h := actual_coeff_zero o hz
  rw [left_lift_odd f o hp hR hO c d hc,right_lift_odd f o hp hR hO c d hc,h]
  simp [liftSeven]

end Actual
end Brent.Paper2.Nonlinear.Receiving.OddInterior
