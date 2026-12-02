import Brent.Paper2.Nonlinear.Agent91LeftSymmetryPureQuadratic

/-! Exact source parity transport. The 332 archived eta-denominator
monomials are all odd in the simultaneous sign of s and r. Their
numerator is also odd, so the actual eta correction is invariant.
This provides the source symmetry needed to relate the first
diagonal entry of the two parity blocks; it is not a proof of
their vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent91LeftSymmetry
open PhysicalSource Receiving
open scoped BigOperators

section Eta
open EtaArchive
variable {L : Type*} [Field L]

def flipGraph (b : GraphBase L) : GraphBase L :=
  {b with s := -b.s, r := -b.r}

theorem physical_flip (b : GraphBase L) :
    (flipGraph b).physical=PhysicalSource.flip b.physical := rfl

theorem gauge_flip [DecidableEq L] (b : GraphBase L) :
    gauge (flipGraph b)=gauge b := rfl

def oddTerm (t : String) : Prop :=
  (digit (t.toList.getD 0 '0')+digit (t.toList.getD 1 '0'))%2=1

instance (t : String) : Decidable (oddTerm t) := by
  unfold oddTerm
  infer_instance

theorem archive_terms_odd :
    ((denomData.splitOn ".").all (fun t => decide (oddTerm t)))=true := by
  decide

theorem oddTerm_of_mem (t : String) (ht : t∈denomData.splitOn ".") :
    oddTerm t := by
  have h := List.all_eq_true.mp archive_terms_odd t ht
  exact of_decide_eq_true h

theorem negative_powers (s r : L) (a b : Nat) (h : (a+b)%2=1) :
    (-s)^a*(-r)^b= -(s^a*r^b) := by
  have hp : (-1 : L)^(a+b)= -1 := by
    have he : a+b=2*((a+b)/2)+1 := by omega
    conv_lhs => rw [he,pow_succ,pow_mul]
    norm_num
  calc
    _ = ((-1 : L)^a*(-1 : L)^b)*(s^a*r^b) := by
      rw [show -s=(-1 : L)*s by ring,show -r=(-1 : L)*r by ring,
        mul_pow,mul_pow]
      ring
    _ = _ := by rw [← pow_add,hp]; ring

theorem term_flip (A T s r z w : L) (t : String) (h : oddTerm t) :
    term (![ -s,-r,A,T,z,w] : Fin 6 → L) t=
      -term (![s,r,A,T,z,w] : Fin 6 → L) t := by
  let e (i : Fin 6) := digit (t.toList.getD i.val '0')
  let q := (signed (unsigned (t.toList.drop 6)) : L)
  let tail := A^e 2*T^e 3*z^e 4*w^e 5
  have hpair : (-s)^e 0*(-r)^e 1= -(s^e 0*r^e 1) :=
    negative_powers s r _ _ h
  calc
    _ = q*((-s)^e 0*(-r)^e 1)*tail := by
      simp [term,q,tail,e,Fin.prod_univ_succ] <;> ring
    _ = -(q*(s^e 0*r^e 1)*tail) := by rw [hpair]; ring
    _ = _ := by simp [term,q,tail,e,Fin.prod_univ_succ] <;> ring

theorem terms_flip (A T s r z w : L) (ts : List String)
    (h : ∀ t∈ts, oddTerm t) :
    (ts.map (term (![ -s,-r,A,T,z,w] : Fin 6 → L))).sum=
      -(ts.map (term (![s,r,A,T,z,w] : Fin 6 → L))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [term_flip A T s r z w t (h t (by simp)),
      ih (fun v hv => h v (by simp [hv]))]
    ring

theorem denominator_flip (A T s r z w : L) :
    denominator A T (-s) (-r) z w= -denominator A T s r z w :=
  terms_flip A T s r z w _ oddTerm_of_mem

theorem correction_flip (b : GraphBase L) :
    correction (flipGraph b)=correction b := by
  funext j
  let w := b.physical.w
  change
    (∑ i : Fin 4, (![ -b.r,-b.s,(-b.s)*(-b.r)^2,(-b.s)^2*(-b.r)] :
      Fin 4 → L) i*slot b.A b.T b.z w i (Fin.ofNat 4 j.val)) /
      denominator b.A b.T (-b.s) (-b.r) b.z w =
    (∑ i : Fin 4, (![b.r,b.s,b.s*b.r^2,b.s^2*b.r] : Fin 4 → L) i*
      slot b.A b.T b.z w i (Fin.ofNat 4 j.val)) /
      denominator b.A b.T b.s b.r b.z w
  rw [denominator_flip]
  have hn :
      (∑ i : Fin 4, (![ -b.r,-b.s,(-b.s)*(-b.r)^2,(-b.s)^2*(-b.r)] :
        Fin 4 → L) i*slot b.A b.T b.z w i (Fin.ofNat 4 j.val)) =
      -(∑ i : Fin 4, (![b.r,b.s,b.s*b.r^2,b.s^2*b.r] : Fin 4 → L) i*
        slot b.A b.T b.z w i (Fin.ofNat 4 j.val)) := by
    simp [Fin.sum_univ_succ] <;> ring
  rw [hn]
  simp

theorem mixing_flip [DecidableEq L] (b : GraphBase L) :
    mixing (flipGraph b) (gauge (flipGraph b)) (correction (flipGraph b))=
      mixing b (gauge b) (correction b) := by
  rw [gauge_flip,correction_flip]
  rfl

end Eta

section Matrices
variable {L : Type*} [Field L]

def paritySwap (i : Fin 8) : Fin 8 := Fin.ofNat 8 (i.val+4)

theorem paritySwap_twice : Function.Involutive paritySwap := by decide

def parityEquiv : Fin 8 ≃ Fin 8 :=
  ⟨paritySwap,paritySwap,paritySwap_twice,paritySwap_twice⟩

def swapMatrix (M : M8 (K:=L)) : M8 :=
  fun i j => M (paritySwap i) (paritySwap j)

theorem swap_mul (M N : M8 (K:=L)) :
    swapMatrix (M*N)=swapMatrix M*swapMatrix N := by
  ext i j
  change (∑ k : Fin 8,M (paritySwap i) k*N k (paritySwap j))=
    ∑ k : Fin 8,M (paritySwap i) (paritySwap k)*N (paritySwap k) (paritySwap j)
  exact (Equiv.sum_comp parityEquiv
    (fun k => M (paritySwap i) k*N k (paritySwap j))).symm

theorem swap_one : swapMatrix (1 : M8 (K:=L))=1 := by
  ext i j
  simp [swapMatrix,Matrix.one_apply,paritySwap_twice.injective.eq_iff]

theorem swap_inv [DecidableEq L] (M : M8 (K:=L)) (h : M.det≠0) :
    Receiving.inv (swapMatrix M)=swapMatrix (Receiving.inv M) := by
  apply Receiving.inv_of_left
  rw [← swap_mul,Receiving.inv_left _ h,swap_one]

theorem graded_flip (b : Base L) (h : Fin 4)
    (B : Base L → Fin 4 → M4 (K:=L)) :
    graded (PhysicalSource.flip b) h B=swapMatrix (graded b h B) := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases h <;>
    simp [graded,swapMatrix,paritySwap,PhysicalSource.flip]

theorem R_flip (b : GraphBase L) (h : Fin 4) :
    R (flipGraph b).physical h=swapMatrix (R b.physical h) :=
  graded_flip b.physical h receiver

theorem D_flip (b : GraphBase L) (h : Fin 4) :
    D (flipGraph b).physical h=swapMatrix (D b.physical h) :=
  graded_flip b.physical h donor

theorem omega_flip (b : GraphBase L) :
    Om (flipGraph b).physical=swapMatrix (Om b.physical) :=
  graded_flip b.physical 0 (fun x _ => omega x)

end Matrices
end Brent.Paper2.Nonlinear.Agent91LeftSymmetry
