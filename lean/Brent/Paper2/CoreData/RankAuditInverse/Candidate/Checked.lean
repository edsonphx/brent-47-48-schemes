import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind0
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind1
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind2
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind3
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind4
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Bind5
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower0
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower1
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower2
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower3
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower4
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Lower5
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper0
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper1
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper2
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper3
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper4
import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Upper5

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

theorem candidateCertBindChecked : ∀ i : Fin 384, (candidateCertBinding) i = true := by
  apply RightInverse.all_of_blocks8 _ 48 (by decide)
  intro b
  fin_cases b
  · exact candidateCertBind0
  · exact candidateCertBind1
  · exact candidateCertBind2
  · exact candidateCertBind3
  · exact candidateCertBind4
  · exact candidateCertBind5
  · exact candidateCertBind6
  · exact candidateCertBind7
  · exact candidateCertBind8
  · exact candidateCertBind9
  · exact candidateCertBind10
  · exact candidateCertBind11
  · exact candidateCertBind12
  · exact candidateCertBind13
  · exact candidateCertBind14
  · exact candidateCertBind15
  · exact candidateCertBind16
  · exact candidateCertBind17
  · exact candidateCertBind18
  · exact candidateCertBind19
  · exact candidateCertBind20
  · exact candidateCertBind21
  · exact candidateCertBind22
  · exact candidateCertBind23
  · exact candidateCertBind24
  · exact candidateCertBind25
  · exact candidateCertBind26
  · exact candidateCertBind27
  · exact candidateCertBind28
  · exact candidateCertBind29
  · exact candidateCertBind30
  · exact candidateCertBind31
  · exact candidateCertBind32
  · exact candidateCertBind33
  · exact candidateCertBind34
  · exact candidateCertBind35
  · exact candidateCertBind36
  · exact candidateCertBind37
  · exact candidateCertBind38
  · exact candidateCertBind39
  · exact candidateCertBind40
  · exact candidateCertBind41
  · exact candidateCertBind42
  · exact candidateCertBind43
  · exact candidateCertBind44
  · exact candidateCertBind45
  · exact candidateCertBind46
  · exact candidateCertBind47

theorem candidateCertLowerChecked : ∀ i : Fin 348, (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) i = true := by
  apply RightInverse.all_of_blocks8 _ 44 (by decide)
  intro b
  fin_cases b
  · exact candidateCertLower0
  · exact candidateCertLower1
  · exact candidateCertLower2
  · exact candidateCertLower3
  · exact candidateCertLower4
  · exact candidateCertLower5
  · exact candidateCertLower6
  · exact candidateCertLower7
  · exact candidateCertLower8
  · exact candidateCertLower9
  · exact candidateCertLower10
  · exact candidateCertLower11
  · exact candidateCertLower12
  · exact candidateCertLower13
  · exact candidateCertLower14
  · exact candidateCertLower15
  · exact candidateCertLower16
  · exact candidateCertLower17
  · exact candidateCertLower18
  · exact candidateCertLower19
  · exact candidateCertLower20
  · exact candidateCertLower21
  · exact candidateCertLower22
  · exact candidateCertLower23
  · exact candidateCertLower24
  · exact candidateCertLower25
  · exact candidateCertLower26
  · exact candidateCertLower27
  · exact candidateCertLower28
  · exact candidateCertLower29
  · exact candidateCertLower30
  · exact candidateCertLower31
  · exact candidateCertLower32
  · exact candidateCertLower33
  · exact candidateCertLower34
  · exact candidateCertLower35
  · exact candidateCertLower36
  · exact candidateCertLower37
  · exact candidateCertLower38
  · exact candidateCertLower39
  · exact candidateCertLower40
  · exact candidateCertLower41
  · exact candidateCertLower42
  · exact candidateCertLower43

theorem candidateCertUpperChecked : ∀ i : Fin 384, (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) i = true := by
  apply RightInverse.all_of_blocks8 _ 48 (by decide)
  intro b
  fin_cases b
  · exact candidateCertUpper0
  · exact candidateCertUpper1
  · exact candidateCertUpper2
  · exact candidateCertUpper3
  · exact candidateCertUpper4
  · exact candidateCertUpper5
  · exact candidateCertUpper6
  · exact candidateCertUpper7
  · exact candidateCertUpper8
  · exact candidateCertUpper9
  · exact candidateCertUpper10
  · exact candidateCertUpper11
  · exact candidateCertUpper12
  · exact candidateCertUpper13
  · exact candidateCertUpper14
  · exact candidateCertUpper15
  · exact candidateCertUpper16
  · exact candidateCertUpper17
  · exact candidateCertUpper18
  · exact candidateCertUpper19
  · exact candidateCertUpper20
  · exact candidateCertUpper21
  · exact candidateCertUpper22
  · exact candidateCertUpper23
  · exact candidateCertUpper24
  · exact candidateCertUpper25
  · exact candidateCertUpper26
  · exact candidateCertUpper27
  · exact candidateCertUpper28
  · exact candidateCertUpper29
  · exact candidateCertUpper30
  · exact candidateCertUpper31
  · exact candidateCertUpper32
  · exact candidateCertUpper33
  · exact candidateCertUpper34
  · exact candidateCertUpper35
  · exact candidateCertUpper36
  · exact candidateCertUpper37
  · exact candidateCertUpper38
  · exact candidateCertUpper39
  · exact candidateCertUpper40
  · exact candidateCertUpper41
  · exact candidateCertUpper42
  · exact candidateCertUpper43
  · exact candidateCertUpper44
  · exact candidateCertUpper45
  · exact candidateCertUpper46
  · exact candidateCertUpper47

theorem candidateCertOriginal (i : Fin 384) : original candidate i = candidateCertRows i :=
  (of_decide_eq_true (candidateCertBindChecked i)).1

theorem candidateCertPacked_eq (i : Fin 384) : candidateCertPacked i = pack 3 (candidateCertRows i) :=
  (of_decide_eq_true (candidateCertBindChecked i)).2

end Brent.Paper2.ActualCore.RankAudit
