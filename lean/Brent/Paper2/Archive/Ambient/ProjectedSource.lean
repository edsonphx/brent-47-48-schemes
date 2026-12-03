import Brent.Paper2.Archive.Ambient.Residual
import Brent.Paper2.Archive.Transport.SourceReader
import Brent.Paper2.Archive.SparseExponentTable

import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

/-! Reusable projected target values, certified against the unchanged archive.
The 512 fraction records select 218 numerator and 47 denominator expansions.
Each distinct expansion is kernel-checked once; each coordinate only checks
its original parsed scalar and factor lists. No sampled or replacement target
is introduced: `original_eq_values` starts at the original `projectedCheck`. -/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedSource
open SparseRat SparsePullback TransportCheck ActualTransport
open scoped AmbientChart

set_option Elab.async false

def readLine (i : Nat) : List Nat := TransportLineData.lineList.getD i []

def readerData : Data := SourceReader.fromReader readLine

theorem actual_eq_readerData : actual = readerData :=
  SourceReader.actual_eq_reader

def targetNum (a b c : Fin 8) : S :=
  SourceReader.numeratorAt readLine (SourceReader.tensorAt readLine (a,b,c))

def targetDen (a b c : Fin 8) : S :=
  SourceReader.denominatorAt readLine (SourceReader.tensorAt readLine (a,b,c))

private def numerator000 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator001 : S := []

private def numerator002 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator003 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator004 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator005 : S :=
  [
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator006 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator007 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,3,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator008 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator009 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator010 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator011 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator012 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator013 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator014 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,1,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator015 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator016 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator017 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator018 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator019 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator020 : S :=
  [
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator021 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator022 : S :=
  [
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator023 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator024 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator025 : S :=
  [
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator026 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator027 : S :=
  [
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator028 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator029 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator030 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator031 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator032 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,1,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([2,0,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator033 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator034 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator035 : S :=
  [
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator036 : S :=
  [
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator037 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator038 : S :=
  [
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,0,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([1,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,1,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,0,2] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator039 : S :=
  [
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator040 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator041 : S :=
  [
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,0,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([1,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator042 : S :=
  [
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator043 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator044 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator045 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator046 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator047 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator048 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator049 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator050 : S :=
  [
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator051 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator052 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator053 : S :=
  [
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator054 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator055 : S :=
  [
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator056 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator057 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator058 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator059 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator060 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator061 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator062 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,3,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,2] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator063 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator064 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator065 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator066 : S :=
  [
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator067 : S :=
  [
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator068 : S :=
  [
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator069 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator070 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator071 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator072 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator073 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator074 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator075 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator076 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator077 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator078 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator079 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator080 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator081 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator082 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator083 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator084 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator085 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator086 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator087 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator088 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator089 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator090 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-12 : Rat))]

private def numerator091 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator092 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator093 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator094 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator095 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,1,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,2,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator096 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator097 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator098 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator099 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator100 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator101 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator102 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator103 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator104 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator105 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator106 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator107 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator108 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator109 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator110 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator111 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator112 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator113 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator114 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator115 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator116 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator117 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator118 : S :=
  [
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator119 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator120 : S :=
  [
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator121 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator122 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,3,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,2,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,0,2] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator123 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator124 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator125 : S :=
  [
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,3,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator126 : S :=
  [
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator127 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator128 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator129 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator130 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator131 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator132 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator133 : S :=
  [
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator134 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator135 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator136 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator137 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator138 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator139 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator140 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,2,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,2,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,2,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator141 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator142 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator143 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator144 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator145 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator146 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator147 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator148 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator149 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,2,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator150 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator151 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator152 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,1,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator153 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator154 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator155 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator156 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator157 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator158 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,3,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,3,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,3,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator159 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator160 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator161 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator162 : S :=
  [
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator163 : S :=
  [
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator164 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator165 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,2,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,2,1,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,2,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,2] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,2] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,2,0,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,2] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator166 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator167 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator168 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,2,1,0,2,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([1,1,1,0,1,1] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,2,1,0,1,1] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,2,0,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,2,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,1,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator169 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator170 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator171 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator172 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator173 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-24 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-24 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator174 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator175 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator176 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator177 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,3,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,3,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,3,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,3,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,3,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,3,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,2,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,3,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,3,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,3,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,2,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,3,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator178 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator179 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator180 : S :=
  [
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator181 : S :=
  [
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,2,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,3,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,3,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,3,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (28 : Rat)),
    (fun i => ([1,1,1,1,0,0] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([0,1,2,1,0,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,2,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,2,2,1,0,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,3,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,2,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,3,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,3,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,2,3,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([1,1,1,1,1,0] : List Nat).getD i.val 0, (20 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (20 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([1,1,2,1,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,2,2,1,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,2,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,2,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,3,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,3,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,2,3,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (28 : Rat)),
    (fun i => ([1,1,1,1,0,1] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (-20 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([1,1,2,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,2,2,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,1,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,3,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,3,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,3,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator182 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator183 : S :=
  [
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator184 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (16 : Rat))]

private def numerator185 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,0,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([2,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([1,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,2] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,2] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([2,0,0,2,0,2] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,2] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,2,0,2] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator186 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator187 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator188 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator189 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator190 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator191 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator192 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator193 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat))]

private def numerator194 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator195 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator196 : S :=
  [
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator197 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-12 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator198 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (16 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (-16 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,3,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,3,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,3,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,3,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,3,1,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator199 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator200 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator201 : S :=
  [
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator202 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator203 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator204 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator205 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator206 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator207 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator208 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator209 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator210 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator211 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (-8 : Rat))]

private def numerator212 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (12 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,0,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,1,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,0,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,1,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,1,0,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator213 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator214 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator215 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (4 : Rat))]

private def numerator216 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-4 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (4 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,2,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,3,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,1,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,3,1,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,1,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,1,2,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,1,2,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,0,3,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,0,3,2,0] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,0,3,2,0] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([1,0,1,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([2,0,1,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,1,1,2,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([0,2,1,2,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([1,0,0,3,1,1] : List Nat).getD i.val 0, (8 : Rat)),
    (fun i => ([2,0,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,1,0,3,1,1] : List Nat).getD i.val 0, (-8 : Rat)),
    (fun i => ([0,2,0,3,1,1] : List Nat).getD i.val 0, (8 : Rat))]

private def numerator217 : S :=
  [
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-8 : Rat))]

private def denominator00 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator01 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator02 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator03 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator04 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator05 : S :=
  [
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator06 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator07 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator08 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator09 : S :=
  [
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator10 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,0,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,0,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,1,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator11 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator12 : S :=
  [
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,2,0,0] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator13 : S :=
  [
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator14 : S :=
  [
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator15 : S :=
  [
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,2,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator16 : S :=
  [
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator17 : S :=
  [
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator18 : S :=
  [
    (fun i => ([1,0,0,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator19 : S :=
  [
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator20 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator21 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,2,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator22 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator23 : S :=
  [
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,0,2] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator24 : S :=
  [
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator25 : S :=
  [
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator26 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator27 : S :=
  [
    (fun i => ([0,0,0,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator28 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator29 : S :=
  [
    (fun i => ([0,0,0,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator30 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator31 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator32 : S :=
  [
    (fun i => ([0,0,1,0,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator33 : S :=
  [
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator34 : S :=
  [
    (fun i => ([0,0,1,0,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,0,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator35 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator36 : S :=
  [
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator37 : S :=
  [
    (fun i => ([0,0,0,0,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,0,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,0,2,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,2,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,0,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,0,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator38 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator39 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator40 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat))]

private def denominator41 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,2,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,2,1,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,2,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,2,1,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,2,1,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,2,1,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,2,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,2,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,2,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,2,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator42 : S :=
  [
    (fun i => ([0,0,1,1,0,0] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,0,0] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator43 : S :=
  [
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,2,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,1,1,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,1,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,1,1,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,0,2,1,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,0,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,0,2,1,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,0,1,1,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([1,0,1,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,1,1,1,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([0,0,0,2,0,2] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,2,0,2] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,2,0,2] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator44 : S :=
  [
    (fun i => ([0,0,0,1,0,1] : List Nat).getD i.val 0, (-1 : Rat)),
    (fun i => ([1,0,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat)),
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator45 : S :=
  [
    (fun i => ([0,1,0,1,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def denominator46 : S :=
  [
    (fun i => ([0,1,0,0,0,1] : List Nat).getD i.val 0, (1 : Rat))]

private def numeratorScalar : Fin 218 → Rat :=
  ![(4 : Rat),
    (0 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-8 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (-8 : Rat),
    (4 : Rat),
    (-8 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-8 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-8 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-4 : Rat),
    (4 : Rat),
    (8 : Rat),
    (4 : Rat),
    (4 : Rat),
    (-4 : Rat),
    (-8 : Rat)]

private def numeratorFactors : Fin 218 → List Nat :=
  ![[0],
    [],
    [3,4],
    [4,7],
    [8],
    [3,9,4],
    [10],
    [11],
    [2,4,12],
    [9,10,10],
    [10,10],
    [14],
    [15,9,16],
    [17],
    [18],
    [19],
    [15,2],
    [20],
    [2],
    [8,10],
    [15,21],
    [22],
    [23],
    [24],
    [8,10],
    [15,21],
    [25],
    [26],
    [10],
    [24],
    [27],
    [28],
    [9,29],
    [10,9],
    [15],
    [15,30,8],
    [15,9,31],
    [15,33],
    [15,34],
    [9,8,8],
    [15,8],
    [15,9,35],
    [8,9],
    [15,8,10],
    [15,2,12],
    [15,3],
    [15,7],
    [15,36],
    [2],
    [15,37],
    [15,38],
    [15],
    [15,8,10],
    [15,39],
    [15,40],
    [15,41],
    [30],
    [15,3,9],
    [42,30,6],
    [15,10,9],
    [43],
    [44],
    [45],
    [],
    [46],
    [30,3,6],
    [3,8,9],
    [9,47],
    [2,9],
    [30,10,6],
    [48],
    [49],
    [50],
    [51],
    [30,52,6],
    [15,10,9],
    [43],
    [53],
    [54],
    [30,6],
    [15,3,10],
    [3],
    [55],
    [56],
    [8],
    [30,10,6],
    [15,10],
    [10,57],
    [30],
    [30,58,6],
    [59],
    [3,9],
    [9,60],
    [42,6],
    [],
    [3,61],
    [],
    [3,6],
    [3,9,57],
    [10,6],
    [2,62],
    [3,6],
    [52,6],
    [15,3,9],
    [63],
    [3,9],
    [3,64],
    [2,6],
    [15,3,3],
    [3,3],
    [3,65],
    [3,2],
    [66],
    [10,6],
    [67],
    [3,10],
    [68],
    [58,6],
    [3,9,69],
    [42,8,6],
    [15,2,9],
    [70],
    [71],
    [46],
    [3,8,6],
    [9,72],
    [2,9],
    [8,10,6],
    [73],
    [49],
    [74],
    [51],
    [8,52,6],
    [15,2,9],
    [75],
    [53],
    [76],
    [8,6],
    [15,3,2],
    [3],
    [77],
    [78],
    [2,12],
    [8,10,6],
    [15,2],
    [10,79],
    [80],
    [8,58,6],
    [81],
    [9,82],
    [83],
    [84],
    [85],
    [15,10],
    [86],
    [15,3],
    [3,57],
    [10,86],
    [87],
    [10,86],
    [15,3,8],
    [88],
    [89],
    [15,9,90],
    [15,33],
    [91],
    [92],
    [15,8],
    [9,93],
    [9],
    [15,94],
    [15,3,12],
    [95],
    [3,96],
    [10,95],
    [15,97],
    [15,37],
    [98],
    [10,95],
    [15,99],
    [15,40],
    [100],
    [8,101],
    [9,69],
    [102],
    [103],
    [104],
    [105],
    [8,106],
    [9,107],
    [8,10,108],
    [109],
    [110],
    [111],
    [10],
    [8,112],
    [15,2,9],
    [113],
    [114],
    [115],
    [8,108],
    [15,2],
    [3,108],
    [116],
    [2],
    [117,21],
    [118],
    [119],
    [120],
    [8,10,108],
    [117,21],
    [121],
    [122],
    [10],
    [120],
    [8,123],
    [9,124],
    [2,9]]

private def denominatorFactors : Fin 47 → List Nat :=
  ![[1,2],
    [],
    [1,5,6],
    [1],
    [1,2,5,6],
    [2,13],
    [2],
    [6],
    [2,6],
    [13],
    [1,9,5,6],
    [9,6],
    [1,2,4],
    [32,13,6],
    [1,5,13,6],
    [32,1,5,13,6],
    [13,6],
    [32,2,13],
    [1,4],
    [32,13],
    [32],
    [32,1,5,6],
    [32,6],
    [2,5,13],
    [32,2,5,13],
    [32,1,2,5,13],
    [5],
    [1,5],
    [2,5],
    [1,2,5],
    [32,5],
    [9],
    [32,1,5],
    [32,5,13],
    [32,1,5,13],
    [9,5],
    [1,2,5,13],
    [1,9,5],
    [32,1,2,5],
    [32,2],
    [32,2,5],
    [32,1,2,5,6],
    [32,2,6],
    [1,2,5,13,6],
    [2,13,6],
    [15,2,13],
    [15,13]]

private def numeratorBasisValue : Fin 218 → S :=
  ![numerator000,
    numerator001,
    numerator002,
    numerator003,
    numerator004,
    numerator005,
    numerator006,
    numerator007,
    numerator008,
    numerator009,
    numerator010,
    numerator011,
    numerator012,
    numerator013,
    numerator014,
    numerator015,
    numerator016,
    numerator017,
    numerator018,
    numerator019,
    numerator020,
    numerator021,
    numerator022,
    numerator023,
    numerator024,
    numerator025,
    numerator026,
    numerator027,
    numerator028,
    numerator029,
    numerator030,
    numerator031,
    numerator032,
    numerator033,
    numerator034,
    numerator035,
    numerator036,
    numerator037,
    numerator038,
    numerator039,
    numerator040,
    numerator041,
    numerator042,
    numerator043,
    numerator044,
    numerator045,
    numerator046,
    numerator047,
    numerator048,
    numerator049,
    numerator050,
    numerator051,
    numerator052,
    numerator053,
    numerator054,
    numerator055,
    numerator056,
    numerator057,
    numerator058,
    numerator059,
    numerator060,
    numerator061,
    numerator062,
    numerator063,
    numerator064,
    numerator065,
    numerator066,
    numerator067,
    numerator068,
    numerator069,
    numerator070,
    numerator071,
    numerator072,
    numerator073,
    numerator074,
    numerator075,
    numerator076,
    numerator077,
    numerator078,
    numerator079,
    numerator080,
    numerator081,
    numerator082,
    numerator083,
    numerator084,
    numerator085,
    numerator086,
    numerator087,
    numerator088,
    numerator089,
    numerator090,
    numerator091,
    numerator092,
    numerator093,
    numerator094,
    numerator095,
    numerator096,
    numerator097,
    numerator098,
    numerator099,
    numerator100,
    numerator101,
    numerator102,
    numerator103,
    numerator104,
    numerator105,
    numerator106,
    numerator107,
    numerator108,
    numerator109,
    numerator110,
    numerator111,
    numerator112,
    numerator113,
    numerator114,
    numerator115,
    numerator116,
    numerator117,
    numerator118,
    numerator119,
    numerator120,
    numerator121,
    numerator122,
    numerator123,
    numerator124,
    numerator125,
    numerator126,
    numerator127,
    numerator128,
    numerator129,
    numerator130,
    numerator131,
    numerator132,
    numerator133,
    numerator134,
    numerator135,
    numerator136,
    numerator137,
    numerator138,
    numerator139,
    numerator140,
    numerator141,
    numerator142,
    numerator143,
    numerator144,
    numerator145,
    numerator146,
    numerator147,
    numerator148,
    numerator149,
    numerator150,
    numerator151,
    numerator152,
    numerator153,
    numerator154,
    numerator155,
    numerator156,
    numerator157,
    numerator158,
    numerator159,
    numerator160,
    numerator161,
    numerator162,
    numerator163,
    numerator164,
    numerator165,
    numerator166,
    numerator167,
    numerator168,
    numerator169,
    numerator170,
    numerator171,
    numerator172,
    numerator173,
    numerator174,
    numerator175,
    numerator176,
    numerator177,
    numerator178,
    numerator179,
    numerator180,
    numerator181,
    numerator182,
    numerator183,
    numerator184,
    numerator185,
    numerator186,
    numerator187,
    numerator188,
    numerator189,
    numerator190,
    numerator191,
    numerator192,
    numerator193,
    numerator194,
    numerator195,
    numerator196,
    numerator197,
    numerator198,
    numerator199,
    numerator200,
    numerator201,
    numerator202,
    numerator203,
    numerator204,
    numerator205,
    numerator206,
    numerator207,
    numerator208,
    numerator209,
    numerator210,
    numerator211,
    numerator212,
    numerator213,
    numerator214,
    numerator215,
    numerator216,
    numerator217]

private def denominatorBasisValue : Fin 47 → S :=
  ![denominator00,
    denominator01,
    denominator02,
    denominator03,
    denominator04,
    denominator05,
    denominator06,
    denominator07,
    denominator08,
    denominator09,
    denominator10,
    denominator11,
    denominator12,
    denominator13,
    denominator14,
    denominator15,
    denominator16,
    denominator17,
    denominator18,
    denominator19,
    denominator20,
    denominator21,
    denominator22,
    denominator23,
    denominator24,
    denominator25,
    denominator26,
    denominator27,
    denominator28,
    denominator29,
    denominator30,
    denominator31,
    denominator32,
    denominator33,
    denominator34,
    denominator35,
    denominator36,
    denominator37,
    denominator38,
    denominator39,
    denominator40,
    denominator41,
    denominator42,
    denominator43,
    denominator44,
    denominator45,
    denominator46]

private def numeratorIndex : Fin 8 → Fin 8 → Fin 8 → Fin 218 :=
  ![![![0,1,2,1,3,1,1,1],
      ![4,1,2,1,5,1,1,1],
      ![6,1,7,1,8,9,10,1],
      ![11,12,13,1,14,9,15,1],
      ![4,16,2,1,17,18,1,1],
      ![19,20,21,1,22,6,23,1],
      ![24,25,26,1,27,28,29,1],
      ![30,12,31,1,32,33,34,1]],
    ![![35,36,37,1,38,1,34,39],
      ![40,36,37,1,41,1,34,42],
      ![43,1,16,1,44,1,1,1],
      ![43,1,45,1,46,1,1,1],
      ![40,16,45,1,47,1,1,48],
      ![43,20,49,1,50,1,51,4],
      ![52,53,54,1,55,1,34,56],
      ![40,1,45,1,57,1,1,1]],
    ![![58,59,60,61,62,63,6,64],
      ![65,59,60,66,67,1,6,68],
      ![69,1,70,71,72,73,6,63],
      ![74,75,76,77,78,73,28,63],
      ![79,80,1,81,82,18,1,18],
      ![69,1,28,48,83,6,6,84],
      ![85,86,6,6,87,28,28,88],
      ![89,75,90,91,92,68,28,1]],
    ![![93,57,94,91,95,1,96,1],
      ![97,57,94,91,98,1,96,1],
      ![99,1,100,68,101,1,18,1],
      ![102,103,104,105,106,1,63,1],
      ![107,108,81,109,110,1,1,1],
      ![99,1,100,111,112,1,18,1],
      ![113,45,114,115,116,1,48,1],
      ![117,103,104,105,118,1,63,1]],
    ![![119,120,121,77,122,96,28,123],
      ![124,120,121,91,125,1,28,126],
      ![127,1,128,129,130,131,28,96],
      ![132,133,134,135,136,131,6,96],
      ![137,138,139,1,140,48,1,48],
      ![127,1,141,1,142,28,28,4],
      ![143,144,145,1,146,6,6,56],
      ![147,133,148,105,149,126,6,1]],
    ![![150,57,1,151,152,96,1,63],
      ![144,57,1,91,98,1,1,1],
      ![153,1,1,1,45,1,1,1],
      ![153,1,1,1,45,1,1,1],
      ![154,155,1,81,156,96,1,96],
      ![157,45,1,48,158,6,1,84],
      ![159,160,1,6,161,28,1,88],
      ![144,1,1,1,1,1,1,1]],
    ![![162,163,164,151,165,96,51,166],
      ![167,163,164,91,168,1,51,169],
      ![52,1,144,1,170,1,1,1],
      ![52,1,155,1,171,1,1,1],
      ![172,155,155,81,173,96,1,96],
      ![174,175,176,48,177,6,34,84],
      ![178,179,180,6,181,28,51,88],
      ![167,1,155,1,103,1,1,1]],
    ![![182,183,184,77,185,96,186,187],
      ![188,183,184,91,189,1,186,183],
      ![190,1,191,129,192,193,194,96],
      ![195,196,197,135,198,193,199,96],
      ![200,201,202,1,203,204,1,1],
      ![190,205,206,1,207,194,208,1],
      ![209,210,211,1,212,213,214,1],
      ![215,196,197,105,216,217,6,1]]]

private def denominatorIndex : Fin 8 → Fin 8 → Fin 8 → Fin 47 :=
  ![![![0,1,2,1,2,1,1,1],
      ![3,1,2,1,2,1,1,1],
      ![0,1,4,1,2,5,6,1],
      ![0,7,4,1,2,5,8,1],
      ![3,1,2,1,2,9,1,1],
      ![0,7,10,1,2,9,11,1],
      ![0,7,10,1,2,9,11,1],
      ![3,7,2,1,2,9,7,1]],
    ![![12,13,14,1,15,1,16,17],
      ![18,13,14,1,15,1,16,19],
      ![12,1,2,1,2,1,1,1],
      ![12,1,2,1,2,1,1,1],
      ![18,20,2,1,21,1,1,20],
      ![12,7,10,1,2,1,11,20],
      ![12,22,10,1,21,1,11,20],
      ![18,1,2,1,2,1,1,1]],
    ![![12,19,23,24,25,9,5,19],
      ![12,19,23,24,24,1,5,19],
      ![12,1,26,26,27,9,1,1],
      ![12,1,28,28,29,9,6,1],
      ![18,20,1,30,30,9,1,20],
      ![12,1,31,30,32,9,31,20],
      ![12,20,31,30,30,9,31,20],
      ![12,1,28,28,28,9,6,1]],
    ![![18,19,9,33,34,1,9,1],
      ![18,19,9,33,33,1,9,1],
      ![18,1,26,26,3,1,1,1],
      ![18,1,26,26,3,1,1,1],
      ![18,20,26,30,30,1,1,1],
      ![18,1,35,30,32,1,31,1],
      ![18,20,35,30,30,1,31,1],
      ![18,1,26,26,1,1,1,1]],
    ![![12,19,36,23,25,9,5,19],
      ![12,19,36,23,25,1,5,19],
      ![12,1,27,26,27,9,1,1],
      ![12,1,29,28,29,9,6,1],
      ![18,20,27,1,32,9,1,20],
      ![12,1,37,1,27,9,31,20],
      ![12,20,37,1,32,9,31,20],
      ![12,1,29,28,29,9,6,1]],
    ![![18,19,1,33,34,9,1,9],
      ![18,19,1,33,33,1,1,1],
      ![18,1,1,1,3,1,1,1],
      ![18,1,1,1,3,1,1,1],
      ![18,20,1,30,30,9,1,1],
      ![12,6,1,30,38,5,1,6],
      ![12,39,1,30,40,5,1,6],
      ![18,1,1,1,1,1,1,1]],
    ![![12,13,14,33,15,9,16,5],
      ![18,13,14,33,15,1,16,9],
      ![12,1,2,1,2,1,1,1],
      ![12,1,2,1,2,1,1,1],
      ![18,20,2,30,21,9,1,1],
      ![12,8,10,30,41,5,11,6],
      ![12,42,10,30,41,5,11,6],
      ![18,1,2,1,2,1,1,1]],
    ![![12,16,43,23,43,9,44,45],
      ![12,16,43,23,43,1,44,46],
      ![12,1,2,26,2,9,1,1],
      ![12,1,4,28,4,9,6,1],
      ![18,1,2,1,2,9,1,1],
      ![12,7,10,1,2,9,11,1],
      ![12,7,10,1,2,9,11,1],
      ![12,1,4,28,4,9,6,1]]]


private def fractionValue (a b c : Fin 8) : Factored :=
  ⟨numeratorScalar (numeratorIndex a b c),
    numeratorFactors (numeratorIndex a b c),
    denominatorFactors (denominatorIndex a b c)⟩

def targetNumValue (a b c : Fin 8) : S :=
  numeratorBasisValue (numeratorIndex a b c)

def targetDenValue (a b c : Fin 8) : S :=
  denominatorBasisValue (denominatorIndex a b c)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem numerator_basis_binding (i : Fin 218) :
    SourceReader.expandAt readLine (numeratorScalar i) (numeratorFactors i) =
      numeratorBasisValue i := by
  fin_cases i <;> apply eq_of_tableExponents <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem denominator_basis_binding (i : Fin 47) :
    SourceReader.expandAt readLine 1 (denominatorFactors i) =
      denominatorBasisValue i := by
  fin_cases i <;> apply eq_of_tableExponents <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding0 (b c : Fin 8) :
    SourceReader.tensorAt readLine (0,b,c) = fractionValue 0 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding1 (b c : Fin 8) :
    SourceReader.tensorAt readLine (1,b,c) = fractionValue 1 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding2 (b c : Fin 8) :
    SourceReader.tensorAt readLine (2,b,c) = fractionValue 2 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding3 (b c : Fin 8) :
    SourceReader.tensorAt readLine (3,b,c) = fractionValue 3 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding4 (b c : Fin 8) :
    SourceReader.tensorAt readLine (4,b,c) = fractionValue 4 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding5 (b c : Fin 8) :
    SourceReader.tensorAt readLine (5,b,c) = fractionValue 5 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding6 (b c : Fin 8) :
    SourceReader.tensorAt readLine (6,b,c) = fractionValue 6 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem fraction_binding7 (b c : Fin 8) :
    SourceReader.tensorAt readLine (7,b,c) = fractionValue 7 b c := by
  fin_cases b <;> fin_cases c <;> kernel_rfl

private theorem fraction_binding (a b c : Fin 8) :
    SourceReader.tensorAt readLine (a,b,c) = fractionValue a b c := by
  fin_cases a

  · exact fraction_binding0 b c

  · exact fraction_binding1 b c

  · exact fraction_binding2 b c

  · exact fraction_binding3 b c

  · exact fraction_binding4 b c

  · exact fraction_binding5 b c

  · exact fraction_binding6 b c

  · exact fraction_binding7 b c


theorem targetNum_binding (a b c : Fin 8) :
    targetNum a b c = targetNumValue a b c := by
  change SourceReader.expandAt readLine
    (SourceReader.tensorAt readLine (a,b,c)).scalar
    (SourceReader.tensorAt readLine (a,b,c)).numerator = _
  simp only [fraction_binding a b c, fractionValue]
  exact numerator_basis_binding (numeratorIndex a b c)

theorem targetDen_binding (a b c : Fin 8) :
    targetDen a b c = targetDenValue a b c := by
  change SourceReader.expandAt readLine 1
    (SourceReader.tensorAt readLine (a,b,c)).denominator = _
  simp only [fraction_binding a b c, fractionValue]
  exact denominator_basis_binding (denominatorIndex a b c)

theorem actual_targetNum_binding (a b c : Fin 8) :
    actual.tensorNum (a,b,c) = targetNumValue a b c :=
  (congrArg (fun d : Data => d.tensorNum (a,b,c)) actual_eq_readerData).trans
    (targetNum_binding a b c)

theorem actual_targetDen_binding (a b c : Fin 8) :
    actual.tensorDen (a,b,c) = targetDenValue a b c :=
  (congrArg (fun d : Data => d.tensorDen (a,b,c)) actual_eq_readerData).trans
    (targetDen_binding a b c)

def readerCheck (a b c : Fin 8) : Bool :=
  eqCheck (targetDen a b c * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
    (denominator * targetNum a b c)

/-- Transport the two source fields before applying the checker. Keeping
`Data` out of the checker congruence prevents reduction of the full archived
data record while Lean matches the endpoints of the equality. -/
theorem original_eq_reader (a b c : Fin 8) :
    AmbientChart.projectedCheck a b c = readerCheck a b c := by
  have hden : actual.tensorDen (a,b,c) = targetDen a b c :=
    congrArg (fun d : Data => d.tensorDen (a,b,c)) actual_eq_readerData
  have hnum : actual.tensorNum (a,b,c) = targetNum a b c :=
    congrArg (fun d : Data => d.tensorNum (a,b,c)) actual_eq_readerData
  unfold AmbientChart.projectedCheck readerCheck
  exact congrArg₂
    (fun den num : S =>
      eqCheck (den * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * num)) hden hnum

theorem original_eq_values (a b c : Fin 8) :
    AmbientChart.projectedCheck a b c =
      eqCheck (targetDenValue a b c * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * targetNumValue a b c) := by
  unfold AmbientChart.projectedCheck
  exact congrArg₂
    (fun den num : S =>
      eqCheck (den * residual (pivots 0 a) (pivots 1 b) (pivots 2 c))
        (denominator * num))
    (actual_targetDen_binding a b c) (actual_targetNum_binding a b c)

end Brent.Paper2.Archive.AmbientChart.ProjectedSource
