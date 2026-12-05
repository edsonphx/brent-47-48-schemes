import Brent.Paper2.Nonlinear.DonorPackedSlice
import Mathlib.Data.List.Forall2

/-! Exact per-(z,w) L1/L-infinity envelopes for the remaining physical
variables. The executable computation propagates only two integers
per occupied slice. The proof-only exact frames retain the raw
polynomial, establishing every coefficient bound independently of
integer packing. No degree-radix collision assumption is needed here. -/

namespace Brent.Paper2.Nonlinear.DonorPackedTight
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree)
open DonorPackedSlice (formal_append formal_neg formal_rawMul coeff_product_bound)
set_option Elab.async false

abbrev Key := Nat × Nat

structure Slot (α : Type) where
  key : Key
  val : α

abbrev Frame (α : Type) := List (Slot α)

def keyAdd (a b : Key) : Key := (a.1+b.1,a.2+b.2)

def termKey (t : DonorSparseInteger.Term) : Key :=
  (t.exponent.c,t.exponent.d)

def mergeSlot (f : α → α → α) (a b : Slot α) : Slot α :=
  ⟨b.key,f a.val b.val⟩

def insert (f : α → α → α) (a : Slot α) : Frame α → Frame α
  | [] => [a]
  | b::bs => if a.key=b.key then mergeSlot f a b :: bs else b::insert f a bs

def addFrame (f : α → α → α) (a b : Frame α) : Frame α :=
  a.foldr (insert f) b

def productSlot (f : α → α → α) (a b : Slot α) : Slot α :=
  ⟨keyAdd a.key b.key,f a.val b.val⟩

def row (f g : α → α → α) (a : Slot α) (b : Frame α) : Frame α :=
  addFrame f (b.map (productSlot g a)) []

def mulFrame (f g : α → α → α) (a b : Frame α) : Frame α :=
  a.foldr (fun t r => addFrame f (row f g t b) r) []

def negSlot (a : Slot S) : Slot S := ⟨a.key,DonorSparseInteger.neg a.val⟩

def leafExact (p : S) : Frame S :=
  addFrame (· ++ ·) (p.map (fun t => ⟨termKey t,[t]⟩)) []

def exactFrame : Tree → Frame S
  | .leaf p => leafExact p
  | .add a b => addFrame (· ++ ·) (exactFrame a) (exactFrame b)
  | .sub a b => addFrame (· ++ ·) (exactFrame a) ((exactFrame b).map negSlot)
  | .mul a b => mulFrame (· ++ ·) DonorSparseInteger.rawMul (exactFrame a) (exactFrame b)

structure Bounds where
  mass : ℤ
  peak : ℤ

def Bounds.add (a b : Bounds) : Bounds :=
  ⟨a.mass+b.mass,a.peak+b.peak⟩

def Bounds.mul (a b : Bounds) : Bounds :=
  ⟨a.mass*b.mass,min (a.mass*b.peak) (a.peak*b.mass)⟩

def leafProfile (p : S) : Frame Bounds :=
  (leafExact p).map (fun a => ⟨a.key,⟨l1 a.val,DonorPackedSlice.peak a.val⟩⟩)

def profile : Tree → Frame Bounds
  | .leaf p => leafProfile p
  | .add a b | .sub a b => addFrame Bounds.add (profile a) (profile b)
  | .mul a b => mulFrame Bounds.add Bounds.mul (profile a) (profile b)

def Pure (a : Slot S) : Prop :=
  ∀ t ∈ a.val, termKey t=a.key

def Bounded (p : S) (b : Bounds) : Prop :=
  l1 p ≤ b.mass ∧ ∀ d : E, |(formal p).coeff d| ≤ b.peak

theorem Bounded.mass_nonneg {p : S} {b : Bounds} (h : Bounded p b) :
    0 ≤ b.mass := (l1_nonneg p).trans h.1

theorem Bounded.peak_nonneg {p : S} {b : Bounds} (h : Bounded p b) :
    0 ≤ b.peak := (abs_nonneg _).trans (h.2 0)

theorem bounded_append {p q : S} {a b : Bounds}
    (ha : Bounded p a) (hb : Bounded q b) :
    Bounded (p++q) (a.add b) := by
  constructor
  · rw [DonorPackedTree.l1_append]
    exact add_le_add ha.1 hb.1
  · intro d
    rw [formal_append,MvPolynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ha.2 d) (hb.2 d))

theorem bounded_neg {p : S} {a : Bounds} (ha : Bounded p a) :
    Bounded (DonorSparseInteger.neg p) a := by
  constructor
  · rw [DonorPackedTree.l1_neg]
    exact ha.1
  · intro d
    rw [formal_neg,MvPolynomial.coeff_neg,abs_neg]
    exact ha.2 d

theorem bounded_mul {p q : S} {a b : Bounds}
    (ha : Bounded p a) (hb : Bounded q b) :
    Bounded (DonorSparseInteger.rawMul p q) (a.mul b) := by
  constructor
  · rw [DonorPackedTree.l1_rawMul]
    exact mul_le_mul ha.1 hb.1 (l1_nonneg q) ha.mass_nonneg
  · intro d
    rw [formal_rawMul]
    apply le_min
    · exact (coeff_product_bound p (formal q) d b.peak hb.peak_nonneg hb.2).trans
        (mul_le_mul_of_nonneg_right ha.1 hb.peak_nonneg)
    · rw [mul_comm (formal p),mul_comm a.peak]
      exact (coeff_product_bound q (formal p) d a.peak ha.peak_nonneg ha.2).trans
        (mul_le_mul_of_nonneg_right hb.1 ha.peak_nonneg)

def Related (p : Slot S) (b : Slot Bounds) : Prop :=
  p.key=b.key ∧ Pure p ∧ Bounded p.val b.val

theorem related_merge {p q : Slot S} {a b : Slot Bounds}
    (hp : Related p a) (hq : Related q b) (hk : p.key=q.key) :
    Related (mergeSlot (· ++ ·) p q) (mergeSlot Bounds.add a b) := by
  refine ⟨hq.1,?_,bounded_append hp.2.2 hq.2.2⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact (hp.2.1 t ht).trans hk
  · exact hq.2.1 t ht

theorem related_neg {p : Slot S} {b : Slot Bounds} (h : Related p b) :
    Related (negSlot p) b := by
  refine ⟨h.1,?_,bounded_neg h.2.2⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact h.2.1 u hu

theorem related_product {p q : Slot S} {a b : Slot Bounds}
    (hp : Related p a) (hq : Related q b) :
    Related (productSlot DonorSparseInteger.rawMul p q) (productSlot Bounds.mul a b) := by
  refine ⟨by simp [productSlot,hp.1,hq.1],?_,bounded_mul hp.2.2 hq.2.2⟩
  intro t ht
  obtain ⟨u,hu,ht'⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht'
  have hu' := hp.2.1 u hu
  have hv' := hq.2.1 v hv
  change keyAdd (termKey u) (termKey v) = keyAdd p.key q.key
  rw [hu',hv']

theorem related_insert {p : Slot S} {b : Slot Bounds}
    {ps : Frame S} {bs : Frame Bounds} (hp : Related p b)
    (hs : List.Forall₂ Related ps bs) :
    List.Forall₂ Related (insert (· ++ ·) p ps) (insert Bounds.add b bs) := by
  induction hs with
  | nil => exact .cons hp .nil
  | @cons q c ps bs hq hs ih =>
    by_cases hk : p.key=q.key
    · have hk' : b.key=c.key := hp.1.symm.trans (hk.trans hq.1)
      simp only [insert,if_pos hk,if_pos hk']
      exact .cons (related_merge hp hq hk) hs
    · have hk' : b.key≠c.key := fun h => hk (hp.1.trans (h.trans hq.1.symm))
      simp only [insert,if_neg hk,if_neg hk']
      exact .cons hq ih

theorem related_add {p q : Frame S} {a b : Frame Bounds}
    (hp : List.Forall₂ Related p a) (hq : List.Forall₂ Related q b) :
    List.Forall₂ Related (addFrame (· ++ ·) p q) (addFrame Bounds.add a b) := by
  induction hp with
  | nil => exact hq
  | cons h _ ih => exact related_insert h ih

theorem related_neg_frame {p : Frame S} {b : Frame Bounds}
    (h : List.Forall₂ Related p b) :
    List.Forall₂ Related (p.map negSlot) b := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (related_neg h) ih

theorem related_map_product {p : Slot S} {a : Slot Bounds}
    {q : Frame S} {b : Frame Bounds} (hp : Related p a)
    (hq : List.Forall₂ Related q b) :
    List.Forall₂ Related (q.map (productSlot DonorSparseInteger.rawMul p))
      (b.map (productSlot Bounds.mul a)) := by
  induction hq with
  | nil => exact .nil
  | cons h _ ih => exact .cons (related_product hp h) ih

theorem related_row {p : Slot S} {a : Slot Bounds}
    {q : Frame S} {b : Frame Bounds} (hp : Related p a)
    (hq : List.Forall₂ Related q b) :
    List.Forall₂ Related (row (· ++ ·) DonorSparseInteger.rawMul p q)
      (row Bounds.add Bounds.mul a b) :=
  related_add (related_map_product hp hq) .nil

theorem related_mul {p q : Frame S} {a b : Frame Bounds}
    (hp : List.Forall₂ Related p a) (hq : List.Forall₂ Related q b) :
    List.Forall₂ Related (mulFrame (· ++ ·) DonorSparseInteger.rawMul p q)
      (mulFrame Bounds.add Bounds.mul a b) := by
  induction hp with
  | nil => exact .nil
  | cons h _ ih => exact related_add (related_row h hq) ih

theorem insert_pure {a : Slot S} {p : Frame S} (ha : Pure a)
    (hp : ∀ t ∈ p,Pure t) : ∀ t ∈ insert (· ++ ·) a p,Pure t := by
  induction p with
  | nil =>
    intro t ht
    have h : t=a := by simpa [insert] using ht
    exact h ▸ ha
  | cons b bs ih =>
    have hb := hp b (by simp)
    have hbs : ∀ t ∈ bs,Pure t := fun t ht => hp t (by simp [ht])
    by_cases hk : a.key=b.key
    · intro t ht
      simp only [insert,if_pos hk,List.mem_cons] at ht
      rcases ht with rfl | ht
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact (ha u hu).trans hk
        · exact hb u hu
      · exact hbs t ht
    · intro t ht
      simp only [insert,if_neg hk,List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hb
      · exact ih hbs t ht

theorem leafExact_pure (p : S) : ∀ t ∈ leafExact p,Pure t := by
  induction p with
  | nil => simp [leafExact,addFrame]
  | cons t p ih =>
    change ∀ u ∈ insert (· ++ ·) ⟨termKey t,[t]⟩ (leafExact p),Pure u
    apply insert_pure
    · intro u hu
      have he : u=t := by simpa using hu
      subst u
      rfl
    · exact ih

private theorem leaf_related_aux (p : Frame S)
    (hp : ∀ t ∈ p,Pure t) :
    List.Forall₂ Related p
      (p.map (fun a => ⟨a.key,⟨l1 a.val,DonorPackedSlice.peak a.val⟩⟩)) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    exact .cons ⟨rfl,hp a (by simp),le_rfl,DonorPackedSlice.coeff_le_peak a.val⟩
      (ih (fun t ht => hp t (by simp [ht])))

theorem profile_related (t : Tree) : List.Forall₂ Related (exactFrame t) (profile t) := by
  induction t with
  | leaf p => exact leaf_related_aux (leafExact p) (leafExact_pure p)
  | add a b ha hb => exact related_add ha hb
  | sub a b ha hb => exact related_add ha (related_neg_frame hb)
  | mul a b ha hb => exact related_mul ha hb

noncomputable def denote (p : Frame S) : P :=
  (p.map (fun a => formal a.val)).sum

@[simp] theorem denote_nil : denote [] = 0 := rfl
@[simp] theorem denote_cons (a : Slot S) (p : Frame S) :
    denote (a::p) = formal a.val + denote p := rfl

theorem denote_insert (a : Slot S) (p : Frame S) :
    denote (insert (· ++ ·) a p) = formal a.val + denote p := by
  induction p with
  | nil => simp [insert]
  | cons b p ih =>
    by_cases h : a.key=b.key
    · simp [insert,h,mergeSlot,formal_append,add_assoc]
    · simp only [insert,if_neg h,denote_cons,ih]
      abel

theorem denote_add (p q : Frame S) :
    denote (addFrame (· ++ ·) p q) = denote p + denote q := by
  induction p with
  | nil => simp [addFrame]
  | cons a p ih =>
    change denote (insert (· ++ ·) a (addFrame (· ++ ·) p q)) = _
    rw [denote_insert,ih,denote_cons,add_assoc]

theorem denote_neg (p : Frame S) : denote (p.map negSlot) = -denote p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,denote_cons,negSlot,formal_neg,ih,neg_add]

theorem denote_map_product (a : Slot S) (p : Frame S) :
    denote (p.map (productSlot DonorSparseInteger.rawMul a)) =
      formal a.val * denote p := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [List.map_cons,denote_cons,productSlot,formal_rawMul,ih,mul_add]

theorem denote_row (a : Slot S) (p : Frame S) :
    denote (row (· ++ ·) DonorSparseInteger.rawMul a p) =
      formal a.val * denote p := by
  simp [row,denote_add,denote_map_product]

theorem denote_mul (p q : Frame S) :
    denote (mulFrame (· ++ ·) DonorSparseInteger.rawMul p q) = denote p * denote q := by
  induction p with
  | nil => simp [mulFrame]
  | cons a p ih =>
    change denote (addFrame (· ++ ·) (row (· ++ ·) DonorSparseInteger.rawMul a q)
      (mulFrame (· ++ ·) DonorSparseInteger.rawMul p q)) = _
    rw [denote_add,denote_row,ih,denote_cons,add_mul]

theorem denote_leaf (p : S) : denote (leafExact p) = formal p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change denote (insert (· ++ ·) ⟨termKey t,[t]⟩ (leafExact p)) = _
    rw [denote_insert,ih,formal_cons]
    simp

theorem exact_sound (t : Tree) : denote (exactFrame t) = formal (DonorPackedTree.raw t) := by
  induction t with
  | leaf p => exact denote_leaf p
  | add a b ha hb => simp only [exactFrame,DonorPackedTree.raw,denote_add,formal_append,ha,hb]
  | sub a b ha hb =>
    simp only [exactFrame,DonorPackedTree.raw,denote_add,denote_neg,formal_append,formal_neg,ha,hb]
  | mul a b ha hb =>
    simp only [exactFrame,DonorPackedTree.raw,denote_mul,formal_rawMul,ha,hb]

def indexKey (d : E) : Key := (d 2,d 3)

theorem coeff_zero_of_wrong_slice (p : Slot S) (hp : Pure p)
    (d : E) (h : p.key≠indexKey d) : (formal p.val).coeff d=0 := by
  by_contra hn
  obtain ⟨t,ht,he⟩ := support_has_term p.val d (MvPolynomial.mem_support_iff.mpr hn)
  have hk := hp t ht
  have hi : indexKey d = termKey t := by
    rw [← he]
    simp [indexKey,termKey,vector]
  exact h (hk.symm.trans hi.symm)

def boundAt (k : Key) : Frame Bounds → ℤ
  | [] => 0
  | b::bs => (if b.key=k then b.val.peak else 0)+boundAt k bs

theorem coeff_le_boundAt {p : Frame S} {b : Frame Bounds}
    (h : List.Forall₂ Related p b) (d : E) :
    |(denote p).coeff d| ≤ boundAt (indexKey d) b := by
  induction h with
  | nil => simp [boundAt]
  | @cons u v p b huv hrest ih =>
    rw [denote_cons,MvPolynomial.coeff_add,boundAt]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    by_cases hk : v.key=indexKey d
    · rw [if_pos hk]
      exact huv.2.2.2 d
    · rw [if_neg hk,coeff_zero_of_wrong_slice u huv.2.1 d
        (fun h => hk (huv.1.symm.trans h)),abs_zero]
      <;> exact le_rfl

def peakOn (p : Frame Bounds) : Frame Bounds → ℤ
  | [] => 0
  | t::ts => max (boundAt t.key p) (peakOn p ts)

def peak (p : Frame Bounds) : ℤ := peakOn p p

theorem peakOn_nonneg (p q : Frame Bounds) : 0 ≤ peakOn p q := by
  induction q with
  | nil => simp [peakOn]
  | cons t q ih => exact ih.trans (le_max_right _ _)

theorem boundAt_le_peakOn (p q : Frame Bounds) (t : Slot Bounds) (h : t ∈ q) :
    boundAt t.key p ≤ peakOn p q := by
  induction q with
  | nil => simp at h
  | cons u q ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem boundAt_zero (p : Frame Bounds) (k : Key)
    (h : ∀ t ∈ p,t.key≠k) : boundAt k p=0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [boundAt,if_neg (h t (by simp)),zero_add]
    exact ih (fun u hu => h u (by simp [hu]))

theorem boundAt_le_peak (p : Frame Bounds) (k : Key) : boundAt k p ≤ peak p := by
  by_cases h : ∃ t ∈ p,t.key=k
  · obtain ⟨t,ht,rfl⟩ := h
    exact boundAt_le_peakOn p p t ht
  · rw [boundAt_zero p k (fun t ht he => h ⟨t,ht,he⟩)]
    exact peakOn_nonneg p p

theorem bound_sound (t : Tree) (d : E) :
    |(formal (DonorPackedTree.raw t)).coeff d| ≤ peak (profile t) := by
  have h := coeff_le_boundAt (profile_related t) d
  rw [exact_sound] at h
  exact h.trans (boundAt_le_peak (profile t) (indexKey d))

end Brent.Paper2.Nonlinear.DonorPackedTight
