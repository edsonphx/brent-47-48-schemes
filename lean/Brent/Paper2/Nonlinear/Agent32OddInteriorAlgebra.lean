import Brent.Paper2.Nonlinear.Agent32OddInteriorPacking

/-! Agent32: the actual root swap, centralizers and trace powers.
The identities below do not cancel any scalar in the quotient.
In particular the archived 104 unweighted rows suffice. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent32OddInterior
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows
open CrossPolynomialOperator (block kron)
open CrossProjectorBinding (Even8 vec)
open scoped BigOperators

section Algebra
variable {S : Type*} [Ring S]

/-- The cross equation itself, rather than just its normalized
commutation consequence, supplies the unweighted swap. -/
theorem swap_factor (Hm Jl Jm N r : S)
    (hcross : CommutatorIdentities.cross Hm Jl N=0)
    (hinv : Hm*Jm=r) (hr : ∀ x : S, Commute r x) :
    (Hm*Jl)*N*Jm=r*(N*Jl) := by
  have h : Hm*Jl*N=N*Jl*Hm := sub_eq_zero.mp hcross
  calc
    _ = N*Jl*Hm*Jm := by rw [h]
    _ = (N*Jl)*(Hm*Jm) := by noncomm_ring
    _ = _ := by rw [hinv, (hr (N*Jl)).eq]

theorem odd_swap_exact (Hm Jl Jm N2 N3 r : S)
    (h2 : CommutatorIdentities.cross Hm Jl N2=0)
    (h3 : CommutatorIdentities.cross Hm Jl N3=0)
    (hinv : Hm*Jm=r) (hr : ∀ x : S, Commute r x) :
    r*CommutatorIdentities.odd N2 N3 Jl =
      (Hm*Jl)*CommutatorIdentities.odd N2 N3 Jm := by
  symm
  unfold CommutatorIdentities.odd
  rw [mul_sub,mul_sub]
  calc
    _ = ((Hm*Jl)*N2*Jm)*N3-((Hm*Jl)*N3*Jm)*N2 := by noncomm_ring
    _ = _ := by rw [swap_factor _ _ _ _ _ h2 hinv hr,
      swap_factor _ _ _ _ _ h3 hinv hr]; noncomm_ring

theorem normalized_cross_commute (H J N : S)
    (h : CommutatorIdentities.cross H J N=0) : Commute (H*J) (N*J) := by
  have e := CommutatorIdentities.cross_normalized H J N
  rw [h,zero_mul] at e
  exact sub_eq_zero.mp e.symm

theorem odd_centralizer (H J N2 N3 : S)
    (h2 : CommutatorIdentities.cross H J N2=0)
    (h3 : CommutatorIdentities.cross H J N3=0) :
    Commute (H*J) (CommutatorIdentities.odd N2 N3 J*J) := by
  rw [CommutatorIdentities.odd_normalized]
  exact CommutatorIdentities.commutes_bracket _ _ _
    (normalized_cross_commute H J N2 h2) (normalized_cross_commute H J N3 h3)

end Algebra

section Matrix
variable {A : Type*} [CommRing A]
abbrev B8 := Matrix (Fin 8) (Fin 8) A
abbrev B4 := Matrix (Fin 4) (Fin 4) A

theorem swap_scalar (Hm Jl Jm N2 N3 : B8 (A:=A)) (r : A)
    (h2 : CommutatorIdentities.cross Hm Jl N2=0)
    (h3 : CommutatorIdentities.cross Hm Jl N3=0)
    (hinv : Hm*Jm=r • (1 : B8 (A:=A))) :
    r • CommutatorIdentities.odd N2 N3 Jl =
      (Hm*Jl)*CommutatorIdentities.odd N2 N3 Jm := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using
    odd_swap_exact Hm Jl Jm N2 N3 (r • (1 : B8 (A:=A)))
      h2 h3 hinv (CrossProjectorBinding.scalar_central r)

theorem odd_trace (H J N2 N3 : B8 (A:=A)) (i : Nat)
    (h2 : CommutatorIdentities.cross H J N2=0) :
    Matrix.trace ((J*(H*J)^i)*CommutatorIdentities.odd N2 N3 J)=0 := by
  calc
    _ = Matrix.trace (((H*J)^i*CommutatorIdentities.odd N2 N3 J)*J) := by
      rw [mul_assoc,Matrix.trace_mul_comm J,← mul_assoc]
    _ = _ := by
      rw [mul_assoc,CommutatorIdentities.odd_normalized]
      exact CommutatorIdentities.trace_row _ _ _ (normalized_cross_commute H J N2 h2) i

def comm16 (a : B4 (A:=A)) := kron a 1-kron 1 a.transpose

theorem comm16_action (a x : B4 (A:=A)) :
    (comm16 a).mulVec (vec x)=vec (a*x-x*a) := by
  rw [comm16,Matrix.sub_mulVec,CrossProjectorBinding.left_action,
    CrossProjectorBinding.right_action,CrossProjectorBinding.vec_sub]

theorem centralizer_action (a j p : B4 (A:=A)) (h : Commute a (p*j)) :
    (comm16 a*kron 1 j.transpose).mulVec (vec p)=0 := by
  rw [← Matrix.mulVec_mulVec,CrossProjectorBinding.right_action,comm16_action,
    h.eq,sub_self,CrossProjectorBinding.vec_zero]

theorem block_left_even (a p : B8 (A:=A)) (ha : Even8 a) (g : Fin 2) :
    block (a*p) g=block a g*block p g :=
  CrossProjectorBinding.blockAt8_left a p ha g g

theorem block_right_even (p a : B8 (A:=A)) (ha : Even8 a) (g : Fin 2) :
    block (p*a) g=block p g*block a g :=
  CrossProjectorBinding.blockAt8_right p a ha g g

theorem swap_block_action (a p ps : B8 (A:=A)) (r : A)
    (ha : Even8 a) (h : r • p=a*ps) (g : Fin 2) :
    r • vec (block p g)-(kron (block a g) 1).mulVec (vec (block ps g))=0 := by
  have hb := congrArg (fun M : B8 (A:=A) => block M g) h
  change r • block p g=block (a*ps) g at hb
  rw [block_left_even _ _ ha] at hb
  rw [CrossProjectorBinding.left_action,← hb,CrossProjectorBinding.vec_smul,sub_self]

theorem centralizer_block_action (a j p : B8 (A:=A))
    (ha : Even8 a) (hj : Even8 j) (h : Commute a (p*j)) (g : Fin 2) :
    (comm16 (block a g)*kron 1 (block j g).transpose).mulVec (vec (block p g))=0 := by
  apply centralizer_action
  have hb := congrArg (fun M : B8 (A:=A) => block M g) h.eq
  simp only [block_left_even a (p*j) ha g,block_right_even (p*j) a ha g,
    block_right_even p j hj g] at hb
  exact hb

/-- The trace rows are four per chart, summed over both even
blocks. The archived transpose places the (j,i) entry of the
left trace factor at the column for p(i,j). -/
theorem trace_entry (a p : B8 (A:=A)) :
    Matrix.trace (a*p)=∑ i : Fin 8,∑ j : Fin 8, a.transpose i j*p i j := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem trace_blocks (a p : B8 (A:=A)) (hp : Even8 p) :
    Matrix.trace (a*p)=
      ∑ g : Fin 2,∑ e : Fin 16,vec (block a.transpose g) e*vec (block p g) e := by
  rw [trace_entry]
  norm_num [Fin.sum_univ_succ,vec,block,Matrix.transpose_apply,hp] <;> ring

/-- The exact sample matrices in both archived odd operators,
now over an arbitrary commutative ring. -/
def interiorSample (Hl Hm Jl Jm : B8 (A:=A)) (qm c d : A) :
    OddJetCoefficient.Sample A :=
  let a := Hm*Jl
  let as := Hl*Jm
  ⟨fun g => kron (block a g) 1,
    fun g => comm16 (block a g)*kron 1 (block Jl g).transpose,
    fun g => comm16 (block as g)*kron 1 (block Jm g).transpose,
    fun ch i => (if ch=0 then Jl*a^i.val else Jm*as^i.val).transpose,
    qm,c,d⟩

def asRulingSample (s : OddJetCoefficient.Sample A) : OddRulingCoefficient.Sample A :=
  ⟨s.K,s.T,s.Ts,fun ch i => s.traceRows (Fin.ofNat 2 ch) (Fin.ofNat 4 i),
    s.qm,s.c,s.d⟩

/-- The sample row equation at the matrix level; no rank or
specialization premise occurs here. -/
theorem interior_identities (Hl Hm Jl Jm N2 N3 : B8 (A:=A)) (qm : A)
    (hHm : Even8 Hm) (hHl : Even8 Hl) (hJl : Even8 Jl) (hJm : Even8 Jm)
    (hinv : Hm*Jm=qm • (1 : B8 (A:=A)))
    (h2 : CommutatorIdentities.cross Hm Jl N2=0)
    (h3 : CommutatorIdentities.cross Hm Jl N3=0)
    (hs2 : CommutatorIdentities.cross Hl Jm N2=0)
    (hs3 : CommutatorIdentities.cross Hl Jm N3=0) :
    let p := CommutatorIdentities.odd N2 N3 Jl
    let ps := CommutatorIdentities.odd N2 N3 Jm
    (∀ g : Fin 2,
      qm • vec (block p g)-(kron (block (Hm*Jl) g) 1).mulVec (vec (block ps g))=0 ∧
      (comm16 (block (Hm*Jl) g)*kron 1 (block Jl g).transpose).mulVec (vec (block p g))=0 ∧
      (comm16 (block (Hl*Jm) g)*kron 1 (block Jm g).transpose).mulVec (vec (block ps g))=0) ∧
    (∀ i : Fin 4, Matrix.trace ((Jl*(Hm*Jl)^i.val)*p)=0 ∧
      Matrix.trace ((Jm*(Hl*Jm)^i.val)*ps)=0) := by
  dsimp only
  constructor
  · intro g
    exact ⟨swap_block_action _ _ _ qm (CrossProjectorBinding.even8_mul hHm hJl)
      (swap_scalar Hm Jl Jm N2 N3 qm h2 h3 hinv) g,
      centralizer_block_action _ _ _ (CrossProjectorBinding.even8_mul hHm hJl) hJl
        (odd_centralizer Hm Jl N2 N3 h2 h3) g,
      centralizer_block_action _ _ _ (CrossProjectorBinding.even8_mul hHl hJm) hJm
        (odd_centralizer Hl Jm N2 N3 hs2 hs3) g⟩
  · intro i
    exact ⟨odd_trace Hm Jl N2 N3 i.val h2,odd_trace Hl Jm N2 N3 i.val hs2⟩

end Matrix
end Brent.Paper2.Nonlinear.Receiving.Agent32OddInterior
