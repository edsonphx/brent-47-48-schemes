import Brent.Paper2.Nonlinear.CrossRankReferenceData
import Mathlib.Tactic.FinCases

/-! Exact parity blocks of the unchanged graph-rank reference tables.

Each block equality is a finite entrywise identity. The affine difference
is assembled only after these identities, so determinant proofs do not
repeatedly decode the original eight-dimensional matrix indices.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingReferenceBlocks
open CrossRuling

theorem block_add (a b : M 8) (g : Fin 2) :
    block (a+b) g=block a g+block b g := rfl

theorem block_sub (a b : M 8) (g : Fin 2) :
    block (a-b) g=block a g-block b g := rfl

theorem block_smul (s : F) (a : M 8) (g : Fin 2) :
    block (s • a) g=s • block a g := rfl

theorem reference837_r_even :
    block reference837.r 0 =
    !![843, 988, 44, 123;
      751, 596, 595, 868;
      782, 320, 990, 3;
      130, 42, 801, 403] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference837_r_odd :
    block reference837.r 1 =
    !![591, 623, 551, 449;
      399, 616, 213, 10;
      278, 160, 983, 337;
      65, 263, 968, 9] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference837_u_even :
    block reference837.u 0 =
    !![985, 571, 600, 285;
      495, 980, 781, 791;
      268, 94, 270, 505;
      102, 944, 63, 463] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference837_u_odd :
    block reference837.u 1 =
    !![426, 49, 181, 368;
      800, 603, 120, 322;
      171, 47, 453, 233;
      51, 709, 948, 845] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference849_r_even :
    block reference849.r 0 =
    !![1003, 590, 707, 123;
      49, 363, 534, 868;
      460, 109, 720, 506;
      617, 595, 1001, 66] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference849_r_odd :
    block reference849.r 1 =
    !![74, 456, 848, 449;
      245, 306, 754, 10;
      644, 565, 1002, 77;
      819, 833, 253, 693] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference849_u_even :
    block reference849.u 0 =
    !![338, 687, 600, 851;
      173, 860, 781, 585;
      103, 364, 284, 828;
      824, 788, 617, 771] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reference849_u_odd :
    block reference849.u 1 =
    !![767, 839, 181, 85;
      865, 117, 120, 202;
      961, 182, 467, 126;
      412, 899, 414, 776] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The original even block written entrywise as an affine matrix. -/
theorem difference_even (c d : F) :
    block (reference849.r+d • reference849.u-
      (reference837.r+c • reference837.u)) 0 =
    !![1003+d*338-(843+c*985), 590+d*687-(988+c*571), 707+d*600-(44+c*600), 123+d*851-(123+c*285);
      49+d*173-(751+c*495), 363+d*860-(596+c*980), 534+d*781-(595+c*781), 868+d*585-(868+c*791);
      460+d*103-(782+c*268), 109+d*364-(320+c*94), 720+d*284-(990+c*270), 506+d*828-(3+c*505);
      617+d*824-(130+c*102), 595+d*788-(42+c*944), 1001+d*617-(801+c*63), 66+d*771-(403+c*463)] := by
  simp only [block_sub,block_add,block_smul,
    reference849_r_even,reference849_u_even,
    reference837_r_even,reference837_u_even]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The original odd block written entrywise as an affine matrix. -/
theorem difference_odd (c d : F) :
    block (reference849.r+d • reference849.u-
      (reference837.r+c • reference837.u)) 1 =
    !![74+d*767-(591+c*426), 456+d*839-(623+c*49), 848+d*181-(551+c*181), 449+d*85-(449+c*368);
      245+d*865-(399+c*800), 306+d*117-(616+c*603), 754+d*120-(213+c*120), 10+d*202-(10+c*322);
      644+d*961-(278+c*171), 565+d*182-(160+c*47), 1002+d*467-(983+c*453), 77+d*126-(337+c*233);
      819+d*412-(65+c*51), 833+d*899-(263+c*709), 253+d*414-(968+c*948), 693+d*776-(9+c*845)] := by
  simp only [block_sub,block_add,block_smul,
    reference849_r_odd,reference849_u_odd,
    reference837_r_odd,reference837_u_odd]
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

end Brent.Paper2.Nonlinear.CrossRulingReferenceBlocks
