import Brent.Paper2.Nonlinear.OddRulingReferenceStructure
import Mathlib.Tactic.FinCases

/-! Exact blocks and scalars of the original odd rank-witness references.

The equalities are checked against the original reference definitions,
including their original Gaussian inverses. No replacement reference or
assumed inverse is introduced. The affine blocks are assembled after the
constant certificates so later determinant proofs decode each entry once.
-/
namespace Brent.Paper2.Nonlinear.OddRulingReferenceBlocks
open OddRuling

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem block_add (a b : M 8) (g : Nat) :
    block (a+b) g=block a g+block b g := rfl

theorem block_sub (a b : M 8) (g : Nat) :
    block (a-b) g=block a g-block b g := rfl

theorem block_smul (s : F) (a : M 8) (g : Nat) :
    block (s • a) g=s • block a g := rfl

theorem left_r_even :
    block leftRef.r 0 =
    !![325, 714, 625, 795;
      497, 866, 763, 565;
      729, 624, 709, 992;
      767, 152, 104, 833] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_r_odd :
    block leftRef.r 1 =
    !![876, 792, 138, 109;
      106, 905, 125, 222;
      818, 312, 748, 697;
      890, 618, 727, 371] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_u_even :
    block leftRef.u 0 =
    !![889, 819, 666, 748;
      70, 785, 122, 869;
      682, 874, 195, 331;
      264, 229, 754, 533] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_u_odd :
    block leftRef.u 1 =
    !![201, 52, 805, 437;
      323, 192, 125, 194;
      731, 239, 250, 430;
      5, 975, 860, 176] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_r_even :
    block rightRef.r 0 =
    !![181, 635, 440, 795;
      86, 895, 837, 565;
      846, 663, 375, 80;
      690, 668, 509, 557] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_r_odd :
    block rightRef.r 1 =
    !![958, 769, 397, 109;
      144, 240, 88, 222;
      374, 838, 289, 461;
      345, 530, 216, 95] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_u_even :
    block rightRef.u 0 =
    !![737, 967, 529, 352;
      61, 627, 353, 498;
      441, 997, 335, 799;
      988, 107, 552, 642] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_u_odd :
    block rightRef.u 1 =
    !![306, 587, 957, 697;
      236, 484, 759, 893;
      567, 993, 768, 768;
      466, 50, 107, 354] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_scalars : leftRef.s=551 ∧ leftRef.b=568 := by
  decide +kernel

theorem right_scalars : rightRef.s=734 ∧ rightRef.b=876 := by
  decide +kernel

theorem boundary_scalars : OddRuling.el=359 ∧ OddRuling.em=955 := by
  decide +kernel

/-- The original even block of the odd reference difference. -/
theorem difference_even (c d : F) :
    block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 0 =
    !![181+d*737-(325+c*889), 635+d*967-(714+c*819), 440+d*529-(625+c*666), 795+d*352-(795+c*748);
      86+d*61-(497+c*70), 895+d*627-(866+c*785), 837+d*353-(763+c*122), 565+d*498-(565+c*869);
      846+d*441-(729+c*682), 663+d*997-(624+c*874), 375+d*335-(709+c*195), 80+d*799-(992+c*331);
      690+d*988-(767+c*264), 668+d*107-(152+c*229), 509+d*552-(104+c*754), 557+d*642-(833+c*533)] := by
  simp only [block_sub,block_add,block_smul,
    right_r_even,right_u_even,left_r_even,left_u_even]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The original odd block of the odd reference difference. -/
theorem difference_odd (c d : F) :
    block (rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)) 1 =
    !![958+d*306-(876+c*201), 769+d*587-(792+c*52), 397+d*957-(138+c*805), 109+d*697-(109+c*437);
      144+d*236-(106+c*323), 240+d*484-(905+c*192), 88+d*759-(125+c*125), 222+d*893-(222+c*194);
      374+d*567-(818+c*731), 838+d*993-(312+c*239), 289+d*768-(748+c*250), 461+d*768-(697+c*430);
      345+d*466-(890+c*5), 530+d*50-(618+c*975), 216+d*107-(727+c*860), 95+d*354-(371+c*176)] := by
  simp only [block_sub,block_add,block_smul,
    right_r_odd,right_u_odd,left_r_odd,left_u_odd]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

end Brent.Paper2.Nonlinear.OddRulingReferenceBlocks
