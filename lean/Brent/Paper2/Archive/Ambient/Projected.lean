import Brent.Paper2.Archive.Ambient.Projected.Coordinates00
import Brent.Paper2.Archive.Ambient.Projected.Coordinates01
import Brent.Paper2.Archive.Ambient.Projected.Coordinates02
import Brent.Paper2.Archive.Ambient.Projected.Coordinates03
import Brent.Paper2.Archive.Ambient.Projected.Coordinates04
import Brent.Paper2.Archive.Ambient.Projected.Coordinates05
import Brent.Paper2.Archive.Ambient.Projected.Coordinates06
import Brent.Paper2.Archive.Ambient.Projected.Coordinates07
import Brent.Paper2.Archive.Ambient.Projected.Coordinates10
import Brent.Paper2.Archive.Ambient.Projected.Coordinates11
import Brent.Paper2.Archive.Ambient.Projected.Coordinates12
import Brent.Paper2.Archive.Ambient.Projected.Coordinates13
import Brent.Paper2.Archive.Ambient.Projected.Coordinates14
import Brent.Paper2.Archive.Ambient.Projected.Coordinates15
import Brent.Paper2.Archive.Ambient.Projected.Coordinates16
import Brent.Paper2.Archive.Ambient.Projected.Coordinates17
import Brent.Paper2.Archive.Ambient.Projected.Coordinates20
import Brent.Paper2.Archive.Ambient.Projected.Coordinates21
import Brent.Paper2.Archive.Ambient.Projected.Coordinates22
import Brent.Paper2.Archive.Ambient.Projected.Coordinates23
import Brent.Paper2.Archive.Ambient.Projected.Coordinates24
import Brent.Paper2.Archive.Ambient.Projected.Coordinates25
import Brent.Paper2.Archive.Ambient.Projected.Coordinates26
import Brent.Paper2.Archive.Ambient.Projected.Coordinates27
import Brent.Paper2.Archive.Ambient.Projected.Coordinates30
import Brent.Paper2.Archive.Ambient.Projected.Coordinates31
import Brent.Paper2.Archive.Ambient.Projected.Coordinates32
import Brent.Paper2.Archive.Ambient.Projected.Coordinates33
import Brent.Paper2.Archive.Ambient.Projected.Coordinates34
import Brent.Paper2.Archive.Ambient.Projected.Coordinates35
import Brent.Paper2.Archive.Ambient.Projected.Coordinates36
import Brent.Paper2.Archive.Ambient.Projected.Coordinates37
import Brent.Paper2.Archive.Ambient.Projected.Coordinates40
import Brent.Paper2.Archive.Ambient.Projected.Coordinates41
import Brent.Paper2.Archive.Ambient.Projected.Coordinates42
import Brent.Paper2.Archive.Ambient.Projected.Coordinates43
import Brent.Paper2.Archive.Ambient.Projected.Coordinates44
import Brent.Paper2.Archive.Ambient.Projected.Coordinates45
import Brent.Paper2.Archive.Ambient.Projected.Coordinates46
import Brent.Paper2.Archive.Ambient.Projected.Coordinates47
import Brent.Paper2.Archive.Ambient.Projected.Coordinates50
import Brent.Paper2.Archive.Ambient.Projected.Coordinates51
import Brent.Paper2.Archive.Ambient.Projected.Coordinates52
import Brent.Paper2.Archive.Ambient.Projected.Coordinates53
import Brent.Paper2.Archive.Ambient.Projected.Coordinates54
import Brent.Paper2.Archive.Ambient.Projected.Coordinates55
import Brent.Paper2.Archive.Ambient.Projected.Coordinates56
import Brent.Paper2.Archive.Ambient.Projected.Coordinates57
import Brent.Paper2.Archive.Ambient.Projected.Coordinates60
import Brent.Paper2.Archive.Ambient.Projected.Coordinates61
import Brent.Paper2.Archive.Ambient.Projected.Coordinates62
import Brent.Paper2.Archive.Ambient.Projected.Coordinates63
import Brent.Paper2.Archive.Ambient.Projected.Coordinates64
import Brent.Paper2.Archive.Ambient.Projected.Coordinates65
import Brent.Paper2.Archive.Ambient.Projected.Coordinates66
import Brent.Paper2.Archive.Ambient.Projected.Coordinates67
import Brent.Paper2.Archive.Ambient.Projected.Coordinates70
import Brent.Paper2.Archive.Ambient.Projected.Coordinates71
import Brent.Paper2.Archive.Ambient.Projected.Coordinates72
import Brent.Paper2.Archive.Ambient.Projected.Coordinates73
import Brent.Paper2.Archive.Ambient.Projected.Coordinates74
import Brent.Paper2.Archive.Ambient.Projected.Coordinates75
import Brent.Paper2.Archive.Ambient.Projected.Coordinates76
import Brent.Paper2.Archive.Ambient.Projected.Coordinates77

namespace Brent.Paper2.Archive.AmbientChart
open ProjectedCertificates

/-! All 512 projected entries are compared with the original six-parameter
target. Each coordinate uses an opaque kernel certificate over shared,
source-bound literal polynomials. This final module only assembles the
8 × 8 × 8 finite coverage; it does not evaluate the polynomial checker. -/

private theorem projected0 (b c : Fin 8) : projectedCheck 0 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 0 b c = true) row00 row01 row02 row03 row04 row05 row06 row07 b c

private theorem projected1 (b c : Fin 8) : projectedCheck 1 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 1 b c = true) row10 row11 row12 row13 row14 row15 row16 row17 b c

private theorem projected2 (b c : Fin 8) : projectedCheck 2 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 2 b c = true) row20 row21 row22 row23 row24 row25 row26 row27 b c

private theorem projected3 (b c : Fin 8) : projectedCheck 3 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 3 b c = true) row30 row31 row32 row33 row34 row35 row36 row37 b c

private theorem projected4 (b c : Fin 8) : projectedCheck 4 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 4 b c = true) row40 row41 row42 row43 row44 row45 row46 row47 b c

private theorem projected5 (b c : Fin 8) : projectedCheck 5 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 5 b c = true) row50 row51 row52 row53 row54 row55 row56 row57 b c

private theorem projected6 (b c : Fin 8) : projectedCheck 6 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 6 b c = true) row60 row61 row62 row63 row64 row65 row66 row67 b c

private theorem projected7 (b c : Fin 8) : projectedCheck 7 b c = true :=
  allFin8 (P := fun b => ∀ c, projectedCheck 7 b c = true) row70 row71 row72 row73 row74 row75 row76 row77 b c

theorem projected_checks (a b c : Fin 8) : projectedCheck a b c=true := by
  fin_cases a
  · exact projected0 b c
  · exact projected1 b c
  · exact projected2 b c
  · exact projected3 b c
  · exact projected4 b c
  · exact projected5 b c
  · exact projected6 b c
  · exact projected7 b c

end Brent.Paper2.Archive.AmbientChart
