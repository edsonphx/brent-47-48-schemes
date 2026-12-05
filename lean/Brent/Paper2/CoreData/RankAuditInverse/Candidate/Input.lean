import Brent.Paper2.CoreData.RankAudit
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data0
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data1
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data2
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data3
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data4
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data5
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data6
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Data7

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

def candidateCertRows (i : Fin 384) : SparseRow.Row :=
  match i.val / 64 with
  | 0 => candidateCertRows0.getD (i.val % 64) []
  | 1 => candidateCertRows1.getD (i.val % 64) []
  | 2 => candidateCertRows2.getD (i.val % 64) []
  | 3 => candidateCertRows3.getD (i.val % 64) []
  | 4 => candidateCertRows4.getD (i.val % 64) []
  | 5 => candidateCertRows5.getD (i.val % 64) []
  | _ => []
def candidateCertPacked (i : Fin 384) : Row :=
  match i.val / 64 with
  | 0 => candidateCertPacked0.getD (i.val % 64) zero
  | 1 => candidateCertPacked1.getD (i.val % 64) zero
  | 2 => candidateCertPacked2.getD (i.val % 64) zero
  | 3 => candidateCertPacked3.getD (i.val % 64) zero
  | 4 => candidateCertPacked4.getD (i.val % 64) zero
  | 5 => candidateCertPacked5.getD (i.val % 64) zero
  | _ => zero
def candidateCertCoeff (i : Fin 384) : SparseRow.Row :=
  match i.val / 64 with
  | 0 => candidateCertCoeff0.getD (i.val % 64) []
  | 1 => candidateCertCoeff1.getD (i.val % 64) []
  | 2 => candidateCertCoeff2.getD (i.val % 64) []
  | 3 => candidateCertCoeff3.getD (i.val % 64) []
  | 4 => candidateCertCoeff4.getD (i.val % 64) []
  | 5 => candidateCertCoeff5.getD (i.val % 64) []
  | _ => []
def candidateCertSelect (i : Fin 348) : Nat :=
  match i.val / 64 with
  | 0 => candidateCertSelect0.getD (i.val % 64) 0
  | 1 => candidateCertSelect1.getD (i.val % 64) 0
  | 2 => candidateCertSelect2.getD (i.val % 64) 0
  | 3 => candidateCertSelect3.getD (i.val % 64) 0
  | 4 => candidateCertSelect4.getD (i.val % 64) 0
  | 5 => candidateCertSelect5.getD (i.val % 64) 0
  | _ => 0
def candidateCertInverse (i : Fin 512) : Row :=
  match i.val / 64 with
  | 0 => candidateCertInverse0.getD (i.val % 64) zero
  | 1 => candidateCertInverse1.getD (i.val % 64) zero
  | 2 => candidateCertInverse2.getD (i.val % 64) zero
  | 3 => candidateCertInverse3.getD (i.val % 64) zero
  | 4 => candidateCertInverse4.getD (i.val % 64) zero
  | 5 => candidateCertInverse5.getD (i.val % 64) zero
  | 6 => candidateCertInverse6.getD (i.val % 64) zero
  | 7 => candidateCertInverse7.getD (i.val % 64) zero
  | _ => zero

def candidateCertWitness : RightInverse.Witness 384 512 348 :=
  ⟨fun i => Fin.ofNat 384 (candidateCertSelect i),candidateCertInverse⟩

def candidateCertBinding (i : Fin 384) : Bool :=
  decide (original candidate i = candidateCertRows i ∧ candidateCertPacked i = pack 3 (candidateCertRows i))

end Brent.Paper2.ActualCore.RankAudit
