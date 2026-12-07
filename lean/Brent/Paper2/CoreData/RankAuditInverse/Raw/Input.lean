import Brent.Paper2.CoreData.RankAudit
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data0
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data1
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data2
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data3
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data4
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data5
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data6
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Data7

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

def rawCertRows (i : Fin 384) : SparseRow.Row :=
  match i.val / 64 with
  | 0 => rawCertRows0.getD (i.val % 64) []
  | 1 => rawCertRows1.getD (i.val % 64) []
  | 2 => rawCertRows2.getD (i.val % 64) []
  | 3 => rawCertRows3.getD (i.val % 64) []
  | 4 => rawCertRows4.getD (i.val % 64) []
  | 5 => rawCertRows5.getD (i.val % 64) []
  | _ => []
def rawCertPacked (i : Fin 384) : Row :=
  match i.val / 64 with
  | 0 => rawCertPacked0.getD (i.val % 64) zero
  | 1 => rawCertPacked1.getD (i.val % 64) zero
  | 2 => rawCertPacked2.getD (i.val % 64) zero
  | 3 => rawCertPacked3.getD (i.val % 64) zero
  | 4 => rawCertPacked4.getD (i.val % 64) zero
  | 5 => rawCertPacked5.getD (i.val % 64) zero
  | _ => zero
def rawCertCoeff (i : Fin 384) : SparseRow.Row :=
  match i.val / 64 with
  | 0 => rawCertCoeff0.getD (i.val % 64) []
  | 1 => rawCertCoeff1.getD (i.val % 64) []
  | 2 => rawCertCoeff2.getD (i.val % 64) []
  | 3 => rawCertCoeff3.getD (i.val % 64) []
  | 4 => rawCertCoeff4.getD (i.val % 64) []
  | 5 => rawCertCoeff5.getD (i.val % 64) []
  | _ => []
def rawCertSelect (i : Fin 350) : Nat :=
  match i.val / 64 with
  | 0 => rawCertSelect0.getD (i.val % 64) 0
  | 1 => rawCertSelect1.getD (i.val % 64) 0
  | 2 => rawCertSelect2.getD (i.val % 64) 0
  | 3 => rawCertSelect3.getD (i.val % 64) 0
  | 4 => rawCertSelect4.getD (i.val % 64) 0
  | 5 => rawCertSelect5.getD (i.val % 64) 0
  | _ => 0
def rawCertInverse (i : Fin 512) : Row :=
  match i.val / 64 with
  | 0 => rawCertInverse0.getD (i.val % 64) zero
  | 1 => rawCertInverse1.getD (i.val % 64) zero
  | 2 => rawCertInverse2.getD (i.val % 64) zero
  | 3 => rawCertInverse3.getD (i.val % 64) zero
  | 4 => rawCertInverse4.getD (i.val % 64) zero
  | 5 => rawCertInverse5.getD (i.val % 64) zero
  | 6 => rawCertInverse6.getD (i.val % 64) zero
  | 7 => rawCertInverse7.getD (i.val % 64) zero
  | _ => zero

def rawCertWitness : RightInverse.Witness 384 512 350 :=
  ⟨fun i => Fin.ofNat 384 (rawCertSelect i),rawCertInverse⟩

def rawCertBinding (i : Fin 384) : Bool :=
  decide (original raw i = rawCertRows i ∧ rawCertPacked i = pack 3 (rawCertRows i))

end Brent.Paper2.ActualCore.RankAudit
