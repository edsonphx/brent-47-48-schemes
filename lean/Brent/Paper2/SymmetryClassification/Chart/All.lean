import Brent.Paper2.SymmetryClassification.Classification
import Brent.Paper2.SymmetryClassification.Chart.DpsQuarter
import Brent.Paper2.SymmetryClassification.Chart.LwhOne
import Brent.Paper2.SymmetryClassification.Chart.AgarwalTwo
import Brent.Paper2.SymmetryClassification.Chart.ReplacementHalf
import Brent.Paper2.SymmetryClassification.Chart.ReplacementThreeHalf

namespace Brent.Paper2.SymmetryClassification.Chart
open Brent.Paper2.Early.RationalFamilies

def chartT : Fin 4 → Rat := ![1/4,1,2,2]
def chartH : Fin 4 → Rat := ![0,0,0,-1/2]

theorem representative_on_surface (k : Fin 4) :
    FullEquivalent (cyc (Surface1.surface (chartT k) (chartH k)))
      (representative k) := by
  fin_cases k
  · exact FullEquivalent.gauge DpsQuarter.surface_equivalence
  · exact FullEquivalent.gauge LwhOne.surface_equivalence
  · exact FullEquivalent.gauge AgarwalTwo.surface_equivalence
  · exact FullEquivalent.gauge ReplacementHalf.surface_equivalence

theorem presentation_on_surface (p : Presentation) :
    FullEquivalent (cyc (Surface1.surface (chartT (classCode p))
      (chartH (classCode p)))) (presentationTable p) :=
  FullEquivalent.trans (representative_on_surface (classCode p)) (presentation_toRep p)

theorem replacement_second_parameter :
    FullEquivalent (cyc (Surface1.surface (2 : Rat) (-3/2))) (representative 3) :=
  FullEquivalent.gauge ReplacementThreeHalf.surface_equivalence

end Brent.Paper2.SymmetryClassification.Chart
