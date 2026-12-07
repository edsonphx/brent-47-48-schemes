import Brent.Paper2.Nonlinear.DonorPackedGlobal
import Brent.Paper2.Nonlinear.DonorPackedFrame
import Brent.Paper2.Nonlinear.DonorPackedSourceDag

/-! Batch the actual reflected source coefficients across all entries.
Every requested slot, including a missing slot, and every remaining
coefficient is checked. The shared DAG is independent of the symbolic
reification: the existing source-frame soundness proves the binding. -/

namespace Brent.Paper2.Nonlinear.DonorPackedBatch
open Brent.Paper2.Archive
open DonorPackedTree (Tree)
open DonorPackedFrame (Frame)
open SparseExpression (Expression)
set_option Elab.async false

def slotTrees : List (Nat × Nat) → Frame → List Tree
  | [], p => p.map (·.coeff)
  | (s,r)::ss, p =>
    let ex := DonorPackedFrame.extract s r p
    ex.1 :: slotTrees ss ex.2

theorem frame_zero_of_roots {R : Type*} [CommRing R] (x : Fin 6 → R)
    (p : Frame)
    (h : ∀ t ∈ p.map (·.coeff), DonorPackedTree.evaluate x t = 0) :
    DonorPackedFrame.evaluate x p = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t.coeff (by simp)
    have hs := ih (fun u hu => h u (by simp [hu]))
    simp only [DonorPackedFrame.evaluate_cons, DonorPackedFrame.evaluateTerm,
      ht, zero_mul, hs, add_zero]

theorem slots_zero_of_roots {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ss : List (Nat × Nat)) (p : Frame)
    (h : ∀ t ∈ slotTrees ss p, DonorPackedTree.evaluate x t = 0) :
    DonorPackedFrame.evaluate x p = 0 := by
  induction ss generalizing p with
  | nil => exact frame_zero_of_roots x p h
  | cons sr ss ih =>
    rcases sr with ⟨s,r⟩
    have ht := h (DonorPackedFrame.extract s r p).1 (by simp [slotTrees])
    have hs := ih (DonorPackedFrame.extract s r p).2
      (fun u hu => h u (by simp [slotTrees,hu]))
    rw [DonorPackedFrame.evaluate_extract x s r p, ht, hs]
    simp

structure Job where
  slots : List (Nat × Nat)
  left : Expression 6
  right : Expression 6

def Job.expression (j : Job) : Expression 6 :=
  .subtract j.left j.right

def Job.roots (j : Job) : List Tree :=
  slotTrees j.slots (DonorPackedSourceDag.compileOne j.expression)

def roots (jobs : List Job) : List Tree :=
  jobs.flatMap Job.roots

def rootsFromFrames : List Job → List Frame → Option (List Tree)
  | [],[] => some []
  | j::js,p::ps => do
    let tail ← rootsFromFrames js ps
    pure (slotTrees j.slots p ++ tail)
  | _,_ => none

theorem rootsFromFrames_exact (jobs : List Job) :
    rootsFromFrames jobs
      ((jobs.map Job.expression).map DonorPackedSourceDag.compileOne) =
        some (roots jobs) := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
    simp [rootsFromFrames,List.map_cons,roots,Job.roots,ih]

def prepare (jobs : List Job) : Option (List Tree) := do
  let ps ← DonorPackedSourceDag.compile (jobs.map Job.expression)
  rootsFromFrames jobs ps

theorem prepare_sound (jobs : List Job) (ts : List Tree)
    (h : prepare jobs = some ts) : ts = roots jobs := by
  cases he : DonorPackedSourceDag.compile (jobs.map Job.expression) with
  | none => simp [prepare,he] at h
  | some ps =>
    have hp := DonorPackedSourceDag.compile_sound _ ps he
    have hh : rootsFromFrames jobs ps = some ts := by
      simpa [prepare,he] using h
    rw [hp,rootsFromFrames_exact] at hh
    exact (Option.some.inj hh).symm

def check (jobs : List Job) : Bool :=
  match prepare jobs with
  | none => false
  | some ts => DonorPackedGlobal.checkForest ts

theorem equal_of_check {R : Type*} [CommRing R] (x : Fin 6 → R)
    (jobs : List Job) (j : Job) (hj : j ∈ jobs)
    (h : check jobs = true) :
    SparseExpression.evaluate x j.left = SparseExpression.evaluate x j.right := by
  have hcheck : DonorPackedGlobal.checkForest (roots jobs) = true := by
    cases he : prepare jobs with
    | none => simp [check,he] at h
    | some ts =>
      have hs := prepare_sound jobs ts he
      simpa [check,he,hs] using h
  have hzero := DonorPackedGlobal.checkForest_sound x (roots jobs) hcheck
  have hframe := slots_zero_of_roots x j.slots
    (DonorPackedSourceDag.compileOne j.expression)
    (fun t ht => hzero t (List.mem_flatMap.mpr ⟨j,hj,ht⟩))
  rw [DonorPackedSourceDag.compileOne_sound] at hframe
  exact sub_eq_zero.mp hframe

theorem equal_of_check_get {R : Type*} [CommRing R] (x : Fin 6 → R)
    (jobs : List Job) (i : Fin jobs.length) (h : check jobs = true) :
    SparseExpression.evaluate x (jobs[i.val]).left =
      SparseExpression.evaluate x (jobs[i.val]).right :=
  equal_of_check x jobs jobs[i.val] (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩) h

def statistics (jobs : List Job) : Option DonorPackedGlobal.Statistics :=
  (prepare jobs).map DonorPackedGlobal.statistics

def sourceNodeCount (jobs : List Job) : Nat :=
  (DonorPackedSourceDag.topology (jobs.map Job.expression)).2.size

end Brent.Paper2.Nonlinear.DonorPackedBatch
