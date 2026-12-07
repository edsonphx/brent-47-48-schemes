import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind0
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind1
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind2
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind3
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind4
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Bind5
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower0
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower1
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower2
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower3
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower4
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Lower5
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper0
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper1
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper2
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper3
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper4
import Brent.Paper2.CoreData.RankAuditInverse.Raw.Upper5

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

theorem rawCertBindChecked : ∀ i : Fin 384, (rawCertBinding) i = true := by
  apply RightInverse.all_of_blocks8 _ 48 (by decide)
  intro b
  fin_cases b
  · exact rawCertBind0
  · exact rawCertBind1
  · exact rawCertBind2
  · exact rawCertBind3
  · exact rawCertBind4
  · exact rawCertBind5
  · exact rawCertBind6
  · exact rawCertBind7
  · exact rawCertBind8
  · exact rawCertBind9
  · exact rawCertBind10
  · exact rawCertBind11
  · exact rawCertBind12
  · exact rawCertBind13
  · exact rawCertBind14
  · exact rawCertBind15
  · exact rawCertBind16
  · exact rawCertBind17
  · exact rawCertBind18
  · exact rawCertBind19
  · exact rawCertBind20
  · exact rawCertBind21
  · exact rawCertBind22
  · exact rawCertBind23
  · exact rawCertBind24
  · exact rawCertBind25
  · exact rawCertBind26
  · exact rawCertBind27
  · exact rawCertBind28
  · exact rawCertBind29
  · exact rawCertBind30
  · exact rawCertBind31
  · exact rawCertBind32
  · exact rawCertBind33
  · exact rawCertBind34
  · exact rawCertBind35
  · exact rawCertBind36
  · exact rawCertBind37
  · exact rawCertBind38
  · exact rawCertBind39
  · exact rawCertBind40
  · exact rawCertBind41
  · exact rawCertBind42
  · exact rawCertBind43
  · exact rawCertBind44
  · exact rawCertBind45
  · exact rawCertBind46
  · exact rawCertBind47

theorem rawCertLowerChecked : ∀ i : Fin 350, (RightInverse.checkRow 3 rawCertRows rawCertWitness) i = true := by
  apply RightInverse.all_of_blocks8 _ 44 (by decide)
  intro b
  fin_cases b
  · exact rawCertLower0
  · exact rawCertLower1
  · exact rawCertLower2
  · exact rawCertLower3
  · exact rawCertLower4
  · exact rawCertLower5
  · exact rawCertLower6
  · exact rawCertLower7
  · exact rawCertLower8
  · exact rawCertLower9
  · exact rawCertLower10
  · exact rawCertLower11
  · exact rawCertLower12
  · exact rawCertLower13
  · exact rawCertLower14
  · exact rawCertLower15
  · exact rawCertLower16
  · exact rawCertLower17
  · exact rawCertLower18
  · exact rawCertLower19
  · exact rawCertLower20
  · exact rawCertLower21
  · exact rawCertLower22
  · exact rawCertLower23
  · exact rawCertLower24
  · exact rawCertLower25
  · exact rawCertLower26
  · exact rawCertLower27
  · exact rawCertLower28
  · exact rawCertLower29
  · exact rawCertLower30
  · exact rawCertLower31
  · exact rawCertLower32
  · exact rawCertLower33
  · exact rawCertLower34
  · exact rawCertLower35
  · exact rawCertLower36
  · exact rawCertLower37
  · exact rawCertLower38
  · exact rawCertLower39
  · exact rawCertLower40
  · exact rawCertLower41
  · exact rawCertLower42
  · exact rawCertLower43

theorem rawCertUpperChecked : ∀ i : Fin 384, (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) i = true := by
  apply RightInverse.all_of_blocks8 _ 48 (by decide)
  intro b
  fin_cases b
  · exact rawCertUpper0
  · exact rawCertUpper1
  · exact rawCertUpper2
  · exact rawCertUpper3
  · exact rawCertUpper4
  · exact rawCertUpper5
  · exact rawCertUpper6
  · exact rawCertUpper7
  · exact rawCertUpper8
  · exact rawCertUpper9
  · exact rawCertUpper10
  · exact rawCertUpper11
  · exact rawCertUpper12
  · exact rawCertUpper13
  · exact rawCertUpper14
  · exact rawCertUpper15
  · exact rawCertUpper16
  · exact rawCertUpper17
  · exact rawCertUpper18
  · exact rawCertUpper19
  · exact rawCertUpper20
  · exact rawCertUpper21
  · exact rawCertUpper22
  · exact rawCertUpper23
  · exact rawCertUpper24
  · exact rawCertUpper25
  · exact rawCertUpper26
  · exact rawCertUpper27
  · exact rawCertUpper28
  · exact rawCertUpper29
  · exact rawCertUpper30
  · exact rawCertUpper31
  · exact rawCertUpper32
  · exact rawCertUpper33
  · exact rawCertUpper34
  · exact rawCertUpper35
  · exact rawCertUpper36
  · exact rawCertUpper37
  · exact rawCertUpper38
  · exact rawCertUpper39
  · exact rawCertUpper40
  · exact rawCertUpper41
  · exact rawCertUpper42
  · exact rawCertUpper43
  · exact rawCertUpper44
  · exact rawCertUpper45
  · exact rawCertUpper46
  · exact rawCertUpper47

theorem rawCertOriginal (i : Fin 384) : original raw i = rawCertRows i :=
  (of_decide_eq_true (rawCertBindChecked i)).1

theorem rawCertPacked_eq (i : Fin 384) : rawCertPacked i = pack 3 (rawCertRows i) :=
  (of_decide_eq_true (rawCertBindChecked i)).2

end Brent.Paper2.ActualCore.RankAudit
