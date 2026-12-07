import Brent.Paper2.Nonlinear.OddRulingAlternativeMinor

/-! Certified small-matrix staging for the alternative odd minor.
The literal residues below are untrusted computational witnesses derived
from OddRulingData.raw modulo 1013. Each matrix entry and scalar is checked
against the ORIGINAL reference/sample definitions by decide +kernel.
The expensive original inverses are not re-evaluated in the 448-column
binding certificates. No original operator or public theorem is changed. -/
namespace Brent.Paper2.Nonlinear.OddRuling
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

private theorem ref_eq_of_fields (a b : Ref)
    (hr : a.r = b.r) (hu : a.u = b.u)
    (hj0 : a.j0 = b.j0) (hj1 : a.j1 = b.j1)
    (hs : a.s = b.s) (hb : a.b = b.b) : a = b := by
  cases a
  cases b
  simp_all

private theorem sample_eq_of_fields (a b : Sample)
    (hJ : a.J = b.J) (hJs : a.Js = b.Js)
    (hAA : a.AA = b.AA) (hAS : a.AS = b.AS)
    (hqm : a.qm = b.qm) (hc : a.c = b.c) (hd : a.d = b.d) : a = b := by
  cases a
  cases b
  simp_all

private def leftLiteral : Ref :=
  ⟨!![325,714,625,795,0,0,0,0;
    497,866,763,565,0,0,0,0;
    729,624,709,992,0,0,0,0;
    767,152,104,833,0,0,0,0;
    0,0,0,0,876,792,138,109;
    0,0,0,0,106,905,125,222;
    0,0,0,0,818,312,748,697;
    0,0,0,0,890,618,727,371],
   !![889,819,666,748,0,0,0,0;
    70,785,122,869,0,0,0,0;
    682,874,195,331,0,0,0,0;
    264,229,754,533,0,0,0,0;
    0,0,0,0,201,52,805,437;
    0,0,0,0,323,192,125,194;
    0,0,0,0,731,239,250,430;
    0,0,0,0,5,975,860,176],
   !![553,45,257,916,0,0,0,0;
    56,89,269,878,0,0,0,0;
    255,946,1001,726,0,0,0,0;
    238,594,398,635,0,0,0,0;
    0,0,0,0,16,358,188,75;
    0,0,0,0,232,706,474,208;
    0,0,0,0,418,697,389,29;
    0,0,0,0,965,209,45,154],
   !![542,226,14,529,0,0,0,0;
    442,269,352,969,0,0,0,0;
    356,279,585,961,0,0,0,0;
    625,43,128,128,0,0,0,0;
    0,0,0,0,711,76,183,242;
    0,0,0,0,158,183,837,872;
    0,0,0,0,701,646,930,369;
    0,0,0,0,819,668,748,350],
   551,
   568⟩

private def rightLiteral : Ref :=
  ⟨!![181,635,440,795,0,0,0,0;
    86,895,837,565,0,0,0,0;
    846,663,375,80,0,0,0,0;
    690,668,509,557,0,0,0,0;
    0,0,0,0,958,769,397,109;
    0,0,0,0,144,240,88,222;
    0,0,0,0,374,838,289,461;
    0,0,0,0,345,530,216,95],
   !![737,967,529,352,0,0,0,0;
    61,627,353,498,0,0,0,0;
    441,997,335,799,0,0,0,0;
    988,107,552,642,0,0,0,0;
    0,0,0,0,306,587,957,697;
    0,0,0,0,236,484,759,893;
    0,0,0,0,567,993,768,768;
    0,0,0,0,466,50,107,354],
   !![514,816,913,419,0,0,0,0;
    612,11,687,919,0,0,0,0;
    430,405,375,111,0,0,0,0;
    266,119,254,247,0,0,0,0;
    0,0,0,0,702,168,687,128;
    0,0,0,0,124,407,550,343;
    0,0,0,0,563,466,24,985;
    0,0,0,0,821,293,812,479],
   !![303,837,918,390,0,0,0,0;
    386,350,573,55,0,0,0,0;
    345,922,782,363,0,0,0,0;
    880,174,172,956,0,0,0,0;
    0,0,0,0,531,853,133,818;
    0,0,0,0,1012,964,220,936;
    0,0,0,0,483,461,920,669;
    0,0,0,0,440,41,586,912],
   734,
   876⟩

private theorem left_r : ∀ i j : Fin 8, (leftRef).r i j = (leftLiteral).r i j := by
  decide +kernel

private theorem left_u : ∀ i j : Fin 8, (leftRef).u i j = (leftLiteral).u i j := by
  decide +kernel

private theorem left_j0 : ∀ i j : Fin 8, (leftRef).j0 i j = (leftLiteral).j0 i j := by
  decide +kernel

private theorem left_j1 : ∀ i j : Fin 8, (leftRef).j1 i j = (leftLiteral).j1 i j := by
  decide +kernel

private theorem left_s : (leftRef).s = (leftLiteral).s := by
  decide +kernel

private theorem left_b : (leftRef).b = (leftLiteral).b := by
  decide +kernel

private theorem left_ref_eq : leftRef = leftLiteral :=
  ref_eq_of_fields _ _ (Matrix.ext left_r) (Matrix.ext left_u) (Matrix.ext left_j0) (Matrix.ext left_j1) left_s left_b

private theorem right_r : ∀ i j : Fin 8, (rightRef).r i j = (rightLiteral).r i j := by
  decide +kernel

private theorem right_u : ∀ i j : Fin 8, (rightRef).u i j = (rightLiteral).u i j := by
  decide +kernel

private theorem right_j0 : ∀ i j : Fin 8, (rightRef).j0 i j = (rightLiteral).j0 i j := by
  decide +kernel

private theorem right_j1 : ∀ i j : Fin 8, (rightRef).j1 i j = (rightLiteral).j1 i j := by
  decide +kernel

private theorem right_s : (rightRef).s = (rightLiteral).s := by
  decide +kernel

private theorem right_b : (rightRef).b = (rightLiteral).b := by
  decide +kernel

private theorem right_ref_eq : rightRef = rightLiteral :=
  ref_eq_of_fields _ _ (Matrix.ext right_r) (Matrix.ext right_u) (Matrix.ext right_j0) (Matrix.ext right_j1) right_s right_b

private def sampleFrom (i : Fin 12) : Sample :=
  let (c,d) := points i
  let a := leftLiteral
  let b := rightLiteral
  let J := cache (a.j0+c • a.j1)
  let Js := cache (b.j0+d • b.j1)
  ⟨J,Js,cache ((b.r+d • b.u)*J),cache ((a.r+c • a.u)*Js),
    1+b.s*d+b.b*d*d,c,d⟩

private theorem sample_eq_from (i : Fin 12) : sample i = sampleFrom i := by
  simp only [sample,sampleFrom,left_ref_eq,right_ref_eq]

private def sampleLiteral0 : Sample :=
  ⟨!![366,53,383,612,0,0,0,0;
    995,484,398,482,0,0,0,0;
    420,418,188,258,0,0,0,0;
    798,981,537,774,0,0,0,0;
    0,0,0,0,337,29,822,227;
    0,0,0,0,641,327,916,965;
    0,0,0,0,649,433,655,311;
    0,0,0,0,232,143,699,265],
   !![702,212,610,330,0,0,0,0;
    233,61,190,348,0,0,0,0;
    624,392,342,597,0,0,0,0;
    247,578,568,673,0,0,0,0;
    0,0,0,0,199,724,706,679;
    0,0,0,0,558,400,292,332;
    0,0,0,0,632,966,879,357;
    0,0,0,0,305,733,751,754],
   !![345,424,355,141,0,0,0,0;
    366,468,713,634,0,0,0,0;
    521,312,237,589,0,0,0,0;
    493,175,263,205,0,0,0,0;
    0,0,0,0,767,565,341,772;
    0,0,0,0,653,47,550,940;
    0,0,0,0,409,179,0,385;
    0,0,0,0,910,448,250,441],
   !![36,446,239,291,0,0,0,0;
    335,501,622,826,0,0,0,0;
    616,649,981,962,0,0,0,0;
    33,632,650,29,0,0,0,0;
    0,0,0,0,689,751,448,135;
    0,0,0,0,659,139,506,874;
    0,0,0,0,313,821,461,210;
    0,0,0,0,814,19,549,258],
   930,
   9,
   579⟩

private def sampleLiteral1 : Sample :=
  ⟨!![366,53,383,612,0,0,0,0;
    995,484,398,482,0,0,0,0;
    420,418,188,258,0,0,0,0;
    798,981,537,774,0,0,0,0;
    0,0,0,0,337,29,822,227;
    0,0,0,0,641,327,916,965;
    0,0,0,0,649,433,655,311;
    0,0,0,0,232,143,699,265],
   !![395,56,733,998,0,0,0,0;
    437,141,813,650,0,0,0,0;
    124,979,897,159,0,0,0,0;
    14,502,260,139,0,0,0,0;
    0,0,0,0,2,398,939,345;
    0,0,0,0,442,794,487,517;
    0,0,0,0,945,753,221,973;
    0,0,0,0,695,424,856,181],
   !![598,1002,899,992,0,0,0,0;
    293,976,635,136,0,0,0,0;
    737,207,857,184,0,0,0,0;
    475,131,173,854,0,0,0,0;
    0,0,0,0,388,872,448,980;
    0,0,0,0,696,43,288,32;
    0,0,0,0,385,345,66,112;
    0,0,0,0,688,434,581,762],
   !![625,540,348,266,0,0,0,0;
    528,514,931,103,0,0,0,0;
    677,510,770,639,0,0,0,0;
    433,521,370,434,0,0,0,0;
    0,0,0,0,620,391,870,183;
    0,0,0,0,99,458,414,218;
    0,0,0,0,368,842,985,894;
    0,0,0,0,196,810,590,280],
   392,
   9,
   695⟩

private def sampleLiteral2 : Sample :=
  ⟨!![908,279,397,128,0,0,0,0;
    424,753,750,438,0,0,0,0;
    776,697,773,206,0,0,0,0;
    410,11,665,902,0,0,0,0;
    0,0,0,0,35,105,1005,469;
    0,0,0,0,799,510,740,824;
    0,0,0,0,337,66,572,680;
    0,0,0,0,38,811,434,615],
   !![695,644,659,662,0,0,0,0;
    759,307,257,213,0,0,0,0;
    606,247,909,719,0,0,0,0;
    113,243,330,905,0,0,0,0;
    0,0,0,0,277,380,840,513;
    0,0,0,0,100,244,765,521;
    0,0,0,0,1012,387,831,833;
    0,0,0,0,238,264,694,81],
   !![250,516,255,584,0,0,0,0;
    619,955,759,771,0,0,0,0;
    923,526,271,158,0,0,0,0;
    211,165,299,761,0,0,0,0;
    0,0,0,0,807,231,280,919;
    0,0,0,0,635,571,749,268;
    0,0,0,0,197,837,430,612;
    0,0,0,0,308,265,385,429],
   !![784,74,510,731,0,0,0,0;
    462,68,340,704,0,0,0,0;
    866,342,68,885,0,0,0,0;
    475,255,867,408,0,0,0,0;
    0,0,0,0,930,1011,377,522;
    0,0,0,0,692,613,814,905;
    0,0,0,0,114,966,272,259;
    0,0,0,0,1008,541,411,526],
   498,
   10,
   24⟩

private def sampleLiteral3 : Sample :=
  ⟨!![908,279,397,128,0,0,0,0;
    424,753,750,438,0,0,0,0;
    776,697,773,206,0,0,0,0;
    410,11,665,902,0,0,0,0;
    0,0,0,0,35,105,1005,469;
    0,0,0,0,799,510,740,824;
    0,0,0,0,337,66,572,680;
    0,0,0,0,38,811,434,615],
   !![49,715,116,332,0,0,0,0;
    822,868,941,634,0,0,0,0;
    392,324,559,256,0,0,0,0;
    771,875,652,174,0,0,0,0;
    0,0,0,0,529,905,182,678;
    0,0,0,0,958,753,423,742;
    0,0,0,0,915,932,598,189;
    0,0,0,0,567,541,354,634],
   !![278,630,197,923,0,0,0,0;
    935,347,97,749,0,0,0,0;
    251,436,781,924,0,0,0,0;
    693,732,842,440,0,0,0,0;
    0,0,0,0,658,799,808,851;
    0,0,0,0,92,286,787,61;
    0,0,0,0,718,951,223,579;
    0,0,0,0,421,934,213,679],
   !![124,419,483,211,0,0,0,0;
    913,727,673,172,0,0,0,0;
    821,319,106,611,0,0,0,0;
    53,497,447,323,0,0,0,0;
    0,0,0,0,753,907,173,531;
    0,0,0,0,828,960,227,698;
    0,0,0,0,557,921,208,662;
    0,0,0,0,417,994,940,372],
   422,
   10,
   179⟩

private def sampleLiteral4 : Sample :=
  ⟨!![979,731,425,173,0,0,0,0;
    295,278,441,350,0,0,0,0;
    475,242,930,102,0,0,0,0;
    647,97,921,145,0,0,0,0;
    0,0,0,0,444,257,358,953;
    0,0,0,0,102,876,388,542;
    0,0,0,0,726,345,406,405;
    0,0,0,0,663,121,917,302],
   !![757,725,225,471,0,0,0,0;
    731,733,966,251,0,0,0,0;
    476,663,952,362,0,0,0,0;
    721,750,412,442,0,0,0,0;
    0,0,0,0,165,822,232,102;
    0,0,0,0,394,468,917,873;
    0,0,0,0,830,595,822,669;
    0,0,0,0,542,366,620,398],
   !![297,765,853,498,0,0,0,0;
    782,756,883,864,0,0,0,0;
    615,812,386,689,0,0,0,0;
    860,736,146,920,0,0,0,0;
    0,0,0,0,632,604,898,308;
    0,0,0,0,398,648,568,475;
    0,0,0,0,427,833,52,834;
    0,0,0,0,792,863,321,14],
   !![761,735,675,23,0,0,0,0;
    384,266,624,687,0,0,0,0;
    1009,338,453,985,0,0,0,0;
    942,773,487,891,0,0,0,0;
    0,0,0,0,376,289,711,275;
    0,0,0,0,530,534,179,513;
    0,0,0,0,565,558,23,552;
    0,0,0,0,613,456,24,425],
   236,
   12,
   743⟩

private def sampleLiteral5 : Sample :=
  ⟨!![979,731,425,173,0,0,0,0;
    295,278,441,350,0,0,0,0;
    475,242,930,102,0,0,0,0;
    647,97,921,145,0,0,0,0;
    0,0,0,0,444,257,358,953;
    0,0,0,0,102,876,388,542;
    0,0,0,0,726,345,406,405;
    0,0,0,0,663,121,917,302],
   !![893,870,286,967,0,0,0,0;
    931,295,822,269,0,0,0,0;
    681,7,66,886,0,0,0,0;
    1009,457,984,276,0,0,0,0;
    0,0,0,0,965,125,957,867;
    0,0,0,0,320,894,989,240;
    0,0,0,0,104,267,18,538;
    0,0,0,0,686,361,425,15],
   !![8,235,54,520,0,0,0,0;
    1012,422,463,879,0,0,0,0;
    227,1012,455,209,0,0,0,0;
    801,184,497,997,0,0,0,0;
    0,0,0,0,796,304,246,240;
    0,0,0,0,596,379,5,196;
    0,0,0,0,283,654,207,374;
    0,0,0,0,513,815,250,500],
   !![715,752,678,91,0,0,0,0;
    717,416,457,653,0,0,0,0;
    807,278,803,263,0,0,0,0;
    97,543,512,621,0,0,0,0;
    0,0,0,0,460,518,625,539;
    0,0,0,0,710,441,566,157;
    0,0,0,0,261,931,395,515;
    0,0,0,0,793,762,680,246],
   539,
   12,
   817⟩

private def sampleLiteral6 : Sample :=
  ⟨!![508,957,439,702,0,0,0,0;
    737,547,793,306,0,0,0,0;
    831,521,502,50,0,0,0,0;
    259,140,36,273,0,0,0,0;
    0,0,0,0,142,333,541,182;
    0,0,0,0,260,46,212,401;
    0,0,0,0,414,991,323,774;
    0,0,0,0,469,789,652,652],
   !![126,15,590,732,0,0,0,0;
    101,188,204,93,0,0,0,0;
    590,906,400,940,0,0,0,0;
    219,508,231,661,0,0,0,0;
    0,0,0,0,684,637,734,478;
    0,0,0,0,931,443,285,689;
    0,0,0,0,787,210,113,18;
    0,0,0,0,291,635,981,946],
   !![445,528,170,585,0,0,0,0;
    217,247,204,373,0,0,0,0;
    372,553,510,188,0,0,0,0;
    539,614,985,673,0,0,0,0;
    0,0,0,0,27,672,393,599;
    0,0,0,0,746,714,435,132;
    0,0,0,0,544,913,962,76;
    0,0,0,0,514,898,607,172],
   !![441,955,577,898,0,0,0,0;
    398,931,483,993,0,0,0,0;
    635,218,569,106,0,0,0,0;
    868,34,307,473,0,0,0,0;
    0,0,0,0,770,478,945,268;
    0,0,0,0,365,267,705,209;
    0,0,0,0,297,104,688,814;
    0,0,0,0,193,945,90,689],
   143,
   13,
   206⟩

private def sampleLiteral7 : Sample :=
  ⟨!![508,957,439,702,0,0,0,0;
    737,547,793,306,0,0,0,0;
    831,521,502,50,0,0,0,0;
    259,140,36,273,0,0,0,0;
    0,0,0,0,142,333,541,182;
    0,0,0,0,260,46,212,401;
    0,0,0,0,414,991,323,774;
    0,0,0,0,469,789,652,652],
   !![509,401,948,222,0,0,0,0;
    843,42,156,99,0,0,0,0;
    996,12,780,777,0,0,0,0;
    315,748,84,268,0,0,0,0;
    0,0,0,0,613,67,638,733;
    0,0,0,0,231,585,309,478;
    0,0,0,0,545,776,858,312;
    0,0,0,0,339,971,916,143],
   !![417,267,506,288,0,0,0,0;
    272,734,966,904,0,0,0,0;
    421,170,749,277,0,0,0,0;
    91,38,833,407,0,0,0,0;
    0,0,0,0,86,1004,672,65;
    0,0,0,0,666,63,999,705;
    0,0,0,0,668,321,739,378;
    0,0,0,0,103,311,290,406],
   !![928,789,231,505,0,0,0,0;
    216,727,971,282,0,0,0,0;
    799,436,70,233,0,0,0,0;
    173,745,598,726,0,0,0,0;
    0,0,0,0,166,811,415,347;
    0,0,0,0,442,597,247,237;
    0,0,0,0,125,49,463,392;
    0,0,0,0,49,794,792,212],
   88,
   13,
   906⟩

private def sampleLiteral8 : Sample :=
  ⟨!![579,396,467,747,0,0,0,0;
    608,72,484,218,0,0,0,0;
    530,66,659,959,0,0,0,0;
    496,226,292,529,0,0,0,0;
    0,0,0,0,551,485,907,666;
    0,0,0,0,576,412,873,119;
    0,0,0,0,803,257,157,499;
    0,0,0,0,81,99,122,339],
   !![17,85,340,692,0,0,0,0;
    477,256,379,451,0,0,0,0;
    165,240,112,669,0,0,0,0;
    882,646,577,511,0,0,0,0;
    0,0,0,0,162,56,71,498;
    0,0,0,0,22,474,704,593;
    0,0,0,0,192,890,668,339;
    0,0,0,0,116,423,817,307],
   !![688,5,616,571,0,0,0,0;
    1007,178,56,573,0,0,0,0;
    621,870,135,121,0,0,0,0;
    818,365,71,716,0,0,0,0;
    0,0,0,0,556,720,219,77;
    0,0,0,0,956,149,968,835;
    0,0,0,0,849,833,841,597;
    0,0,0,0,460,963,153,171],
   !![428,230,511,912,0,0,0,0;
    968,568,882,591,0,0,0,0;
    528,151,500,770,0,0,0,0;
    895,34,943,274,0,0,0,0;
    0,0,0,0,304,447,412,762;
    0,0,0,0,701,765,319,143;
    0,0,0,0,941,84,412,121;
    0,0,0,0,980,510,435,289],
   863,
   15,
   102⟩

private def sampleLiteral9 : Sample :=
  ⟨!![579,396,467,747,0,0,0,0;
    608,72,484,218,0,0,0,0;
    530,66,659,959,0,0,0,0;
    496,226,292,529,0,0,0,0;
    0,0,0,0,551,485,907,666;
    0,0,0,0,576,412,873,119;
    0,0,0,0,803,257,157,499;
    0,0,0,0,81,99,122,339],
   !![345,971,70,41,0,0,0,0;
    721,451,568,554,0,0,0,0;
    719,88,895,741,0,0,0,0;
    504,714,586,349,0,0,0,0;
    0,0,0,0,125,401,449,317;
    0,0,0,0,499,548,103,854;
    0,0,0,0,765,814,457,321;
    0,0,0,0,940,113,883,873],
   !![640,114,501,275,0,0,0,0;
    138,323,209,228,0,0,0,0;
    100,411,342,912,0,0,0,0;
    257,655,382,768,0,0,0,0;
    0,0,0,0,986,316,720,255;
    0,0,0,0,648,485,552,615;
    0,0,0,0,779,645,20,254;
    0,0,0,0,214,490,229,582],
   !![316,716,554,98,0,0,0,0;
    953,839,124,100,0,0,0,0;
    593,584,792,97,0,0,0,0;
    492,845,167,692,0,0,0,0;
    0,0,0,0,315,850,1002,965;
    0,0,0,0,74,928,667,144;
    0,0,0,0,402,130,944,197;
    0,0,0,0,621,881,829,452],
   909,
   15,
   638⟩

private def sampleLiteral10 : Sample :=
  ⟨!![721,287,523,837,0,0,0,0;
    350,135,879,42,0,0,0,0;
    941,169,973,751,0,0,0,0;
    970,398,804,28,0,0,0,0;
    0,0,0,0,356,789,626,621;
    0,0,0,0,195,131,169,568;
    0,0,0,0,568,815,838,962;
    0,0,0,0,318,745,75,726],
   !![863,406,496,798,0,0,0,0;
    291,481,675,414,0,0,0,0;
    25,688,470,830,0,0,0,0;
    290,179,977,402,0,0,0,0;
    0,0,0,0,431,532,663,445;
    0,0,0,0,962,949,556,37;
    0,0,0,0,1009,101,970,552;
    0,0,0,0,833,377,36,25],
   !![809,224,535,284,0,0,0,0;
    707,18,419,469,0,0,0,0;
    696,532,399,371,0,0,0,0;
    850,554,934,67,0,0,0,0;
    0,0,0,0,296,907,350,215;
    0,0,0,0,610,20,13,403;
    0,0,0,0,806,794,423,242;
    0,0,0,0,386,160,76,554],
   !![893,302,926,978,0,0,0,0;
    335,400,685,605,0,0,0,0;
    212,320,843,751,0,0,0,0;
    983,12,652,512,0,0,0,0;
    0,0,0,0,297,591,669,779;
    0,0,0,0,704,678,744,525;
    0,0,0,0,767,244,997,671;
    0,0,0,0,823,94,155,676],
   21,
   19,
   175⟩

private def sampleLiteral11 : Sample :=
  ⟨!![721,287,523,837,0,0,0,0;
    350,135,879,42,0,0,0,0;
    941,169,973,751,0,0,0,0;
    970,398,804,28,0,0,0,0;
    0,0,0,0,356,789,626,621;
    0,0,0,0,195,131,169,568;
    0,0,0,0,568,815,838,962;
    0,0,0,0,318,745,75,726],
   !![566,67,549,847,0,0,0,0;
    33,499,334,330,0,0,0,0;
    419,35,215,73,0,0,0,0;
    972,871,1009,839,0,0,0,0;
    0,0,0,0,412,408,994,927;
    0,0,0,0,632,987,220,965;
    0,0,0,0,345,281,670,488;
    0,0,0,0,161,738,946,124],
   !![526,832,950,629,0,0,0,0;
    744,681,88,514,0,0,0,0;
    225,107,182,495,0,0,0,0;
    556,13,333,940,0,0,0,0;
    0,0,0,0,119,491,337,1006;
    0,0,0,0,825,571,900,256;
    0,0,0,0,830,109,279,312;
    0,0,0,0,436,627,790,347],
   !![503,838,476,876,0,0,0,0;
    144,280,861,447,0,0,0,0;
    770,575,791,505,0,0,0,0;
    861,882,185,574,0,0,0,0;
    0,0,0,0,48,707,564,429;
    0,0,0,0,224,176,749,982;
    0,0,0,0,1007,883,34,471;
    0,0,0,0,728,161,377,877],
   871,
   19,
   505⟩

private theorem sample0_J : ∀ i j : Fin 8, (sampleFrom 0).J i j = (sampleLiteral0).J i j := by
  decide +kernel

private theorem sample0_Js : ∀ i j : Fin 8, (sampleFrom 0).Js i j = (sampleLiteral0).Js i j := by
  decide +kernel

private theorem sample0_AA : ∀ i j : Fin 8, (sampleFrom 0).AA i j = (sampleLiteral0).AA i j := by
  decide +kernel

private theorem sample0_AS : ∀ i j : Fin 8, (sampleFrom 0).AS i j = (sampleLiteral0).AS i j := by
  decide +kernel

private theorem sample0_qm : (sampleFrom 0).qm = (sampleLiteral0).qm := by
  decide +kernel

private theorem sample0_c : (sampleFrom 0).c = (sampleLiteral0).c := by
  decide +kernel

private theorem sample0_d : (sampleFrom 0).d = (sampleLiteral0).d := by
  decide +kernel

private theorem sample_eq_0 : sampleFrom 0 = sampleLiteral0 :=
  sample_eq_of_fields _ _ (Matrix.ext sample0_J) (Matrix.ext sample0_Js) (Matrix.ext sample0_AA) (Matrix.ext sample0_AS) sample0_qm sample0_c sample0_d

private theorem sample1_J : ∀ i j : Fin 8, (sampleFrom 1).J i j = (sampleLiteral1).J i j := by
  decide +kernel

private theorem sample1_Js : ∀ i j : Fin 8, (sampleFrom 1).Js i j = (sampleLiteral1).Js i j := by
  decide +kernel

private theorem sample1_AA : ∀ i j : Fin 8, (sampleFrom 1).AA i j = (sampleLiteral1).AA i j := by
  decide +kernel

private theorem sample1_AS : ∀ i j : Fin 8, (sampleFrom 1).AS i j = (sampleLiteral1).AS i j := by
  decide +kernel

private theorem sample1_qm : (sampleFrom 1).qm = (sampleLiteral1).qm := by
  decide +kernel

private theorem sample1_c : (sampleFrom 1).c = (sampleLiteral1).c := by
  decide +kernel

private theorem sample1_d : (sampleFrom 1).d = (sampleLiteral1).d := by
  decide +kernel

private theorem sample_eq_1 : sampleFrom 1 = sampleLiteral1 :=
  sample_eq_of_fields _ _ (Matrix.ext sample1_J) (Matrix.ext sample1_Js) (Matrix.ext sample1_AA) (Matrix.ext sample1_AS) sample1_qm sample1_c sample1_d

private theorem sample2_J : ∀ i j : Fin 8, (sampleFrom 2).J i j = (sampleLiteral2).J i j := by
  decide +kernel

private theorem sample2_Js : ∀ i j : Fin 8, (sampleFrom 2).Js i j = (sampleLiteral2).Js i j := by
  decide +kernel

private theorem sample2_AA : ∀ i j : Fin 8, (sampleFrom 2).AA i j = (sampleLiteral2).AA i j := by
  decide +kernel

private theorem sample2_AS : ∀ i j : Fin 8, (sampleFrom 2).AS i j = (sampleLiteral2).AS i j := by
  decide +kernel

private theorem sample2_qm : (sampleFrom 2).qm = (sampleLiteral2).qm := by
  decide +kernel

private theorem sample2_c : (sampleFrom 2).c = (sampleLiteral2).c := by
  decide +kernel

private theorem sample2_d : (sampleFrom 2).d = (sampleLiteral2).d := by
  decide +kernel

private theorem sample_eq_2 : sampleFrom 2 = sampleLiteral2 :=
  sample_eq_of_fields _ _ (Matrix.ext sample2_J) (Matrix.ext sample2_Js) (Matrix.ext sample2_AA) (Matrix.ext sample2_AS) sample2_qm sample2_c sample2_d

private theorem sample3_J : ∀ i j : Fin 8, (sampleFrom 3).J i j = (sampleLiteral3).J i j := by
  decide +kernel

private theorem sample3_Js : ∀ i j : Fin 8, (sampleFrom 3).Js i j = (sampleLiteral3).Js i j := by
  decide +kernel

private theorem sample3_AA : ∀ i j : Fin 8, (sampleFrom 3).AA i j = (sampleLiteral3).AA i j := by
  decide +kernel

private theorem sample3_AS : ∀ i j : Fin 8, (sampleFrom 3).AS i j = (sampleLiteral3).AS i j := by
  decide +kernel

private theorem sample3_qm : (sampleFrom 3).qm = (sampleLiteral3).qm := by
  decide +kernel

private theorem sample3_c : (sampleFrom 3).c = (sampleLiteral3).c := by
  decide +kernel

private theorem sample3_d : (sampleFrom 3).d = (sampleLiteral3).d := by
  decide +kernel

private theorem sample_eq_3 : sampleFrom 3 = sampleLiteral3 :=
  sample_eq_of_fields _ _ (Matrix.ext sample3_J) (Matrix.ext sample3_Js) (Matrix.ext sample3_AA) (Matrix.ext sample3_AS) sample3_qm sample3_c sample3_d

private theorem sample4_J : ∀ i j : Fin 8, (sampleFrom 4).J i j = (sampleLiteral4).J i j := by
  decide +kernel

private theorem sample4_Js : ∀ i j : Fin 8, (sampleFrom 4).Js i j = (sampleLiteral4).Js i j := by
  decide +kernel

private theorem sample4_AA : ∀ i j : Fin 8, (sampleFrom 4).AA i j = (sampleLiteral4).AA i j := by
  decide +kernel

private theorem sample4_AS : ∀ i j : Fin 8, (sampleFrom 4).AS i j = (sampleLiteral4).AS i j := by
  decide +kernel

private theorem sample4_qm : (sampleFrom 4).qm = (sampleLiteral4).qm := by
  decide +kernel

private theorem sample4_c : (sampleFrom 4).c = (sampleLiteral4).c := by
  decide +kernel

private theorem sample4_d : (sampleFrom 4).d = (sampleLiteral4).d := by
  decide +kernel

private theorem sample_eq_4 : sampleFrom 4 = sampleLiteral4 :=
  sample_eq_of_fields _ _ (Matrix.ext sample4_J) (Matrix.ext sample4_Js) (Matrix.ext sample4_AA) (Matrix.ext sample4_AS) sample4_qm sample4_c sample4_d

private theorem sample5_J : ∀ i j : Fin 8, (sampleFrom 5).J i j = (sampleLiteral5).J i j := by
  decide +kernel

private theorem sample5_Js : ∀ i j : Fin 8, (sampleFrom 5).Js i j = (sampleLiteral5).Js i j := by
  decide +kernel

private theorem sample5_AA : ∀ i j : Fin 8, (sampleFrom 5).AA i j = (sampleLiteral5).AA i j := by
  decide +kernel

private theorem sample5_AS : ∀ i j : Fin 8, (sampleFrom 5).AS i j = (sampleLiteral5).AS i j := by
  decide +kernel

private theorem sample5_qm : (sampleFrom 5).qm = (sampleLiteral5).qm := by
  decide +kernel

private theorem sample5_c : (sampleFrom 5).c = (sampleLiteral5).c := by
  decide +kernel

private theorem sample5_d : (sampleFrom 5).d = (sampleLiteral5).d := by
  decide +kernel

private theorem sample_eq_5 : sampleFrom 5 = sampleLiteral5 :=
  sample_eq_of_fields _ _ (Matrix.ext sample5_J) (Matrix.ext sample5_Js) (Matrix.ext sample5_AA) (Matrix.ext sample5_AS) sample5_qm sample5_c sample5_d

private theorem sample6_J : ∀ i j : Fin 8, (sampleFrom 6).J i j = (sampleLiteral6).J i j := by
  decide +kernel

private theorem sample6_Js : ∀ i j : Fin 8, (sampleFrom 6).Js i j = (sampleLiteral6).Js i j := by
  decide +kernel

private theorem sample6_AA : ∀ i j : Fin 8, (sampleFrom 6).AA i j = (sampleLiteral6).AA i j := by
  decide +kernel

private theorem sample6_AS : ∀ i j : Fin 8, (sampleFrom 6).AS i j = (sampleLiteral6).AS i j := by
  decide +kernel

private theorem sample6_qm : (sampleFrom 6).qm = (sampleLiteral6).qm := by
  decide +kernel

private theorem sample6_c : (sampleFrom 6).c = (sampleLiteral6).c := by
  decide +kernel

private theorem sample6_d : (sampleFrom 6).d = (sampleLiteral6).d := by
  decide +kernel

private theorem sample_eq_6 : sampleFrom 6 = sampleLiteral6 :=
  sample_eq_of_fields _ _ (Matrix.ext sample6_J) (Matrix.ext sample6_Js) (Matrix.ext sample6_AA) (Matrix.ext sample6_AS) sample6_qm sample6_c sample6_d

private theorem sample7_J : ∀ i j : Fin 8, (sampleFrom 7).J i j = (sampleLiteral7).J i j := by
  decide +kernel

private theorem sample7_Js : ∀ i j : Fin 8, (sampleFrom 7).Js i j = (sampleLiteral7).Js i j := by
  decide +kernel

private theorem sample7_AA : ∀ i j : Fin 8, (sampleFrom 7).AA i j = (sampleLiteral7).AA i j := by
  decide +kernel

private theorem sample7_AS : ∀ i j : Fin 8, (sampleFrom 7).AS i j = (sampleLiteral7).AS i j := by
  decide +kernel

private theorem sample7_qm : (sampleFrom 7).qm = (sampleLiteral7).qm := by
  decide +kernel

private theorem sample7_c : (sampleFrom 7).c = (sampleLiteral7).c := by
  decide +kernel

private theorem sample7_d : (sampleFrom 7).d = (sampleLiteral7).d := by
  decide +kernel

private theorem sample_eq_7 : sampleFrom 7 = sampleLiteral7 :=
  sample_eq_of_fields _ _ (Matrix.ext sample7_J) (Matrix.ext sample7_Js) (Matrix.ext sample7_AA) (Matrix.ext sample7_AS) sample7_qm sample7_c sample7_d

private theorem sample8_J : ∀ i j : Fin 8, (sampleFrom 8).J i j = (sampleLiteral8).J i j := by
  decide +kernel

private theorem sample8_Js : ∀ i j : Fin 8, (sampleFrom 8).Js i j = (sampleLiteral8).Js i j := by
  decide +kernel

private theorem sample8_AA : ∀ i j : Fin 8, (sampleFrom 8).AA i j = (sampleLiteral8).AA i j := by
  decide +kernel

private theorem sample8_AS : ∀ i j : Fin 8, (sampleFrom 8).AS i j = (sampleLiteral8).AS i j := by
  decide +kernel

private theorem sample8_qm : (sampleFrom 8).qm = (sampleLiteral8).qm := by
  decide +kernel

private theorem sample8_c : (sampleFrom 8).c = (sampleLiteral8).c := by
  decide +kernel

private theorem sample8_d : (sampleFrom 8).d = (sampleLiteral8).d := by
  decide +kernel

private theorem sample_eq_8 : sampleFrom 8 = sampleLiteral8 :=
  sample_eq_of_fields _ _ (Matrix.ext sample8_J) (Matrix.ext sample8_Js) (Matrix.ext sample8_AA) (Matrix.ext sample8_AS) sample8_qm sample8_c sample8_d

private theorem sample9_J : ∀ i j : Fin 8, (sampleFrom 9).J i j = (sampleLiteral9).J i j := by
  decide +kernel

private theorem sample9_Js : ∀ i j : Fin 8, (sampleFrom 9).Js i j = (sampleLiteral9).Js i j := by
  decide +kernel

private theorem sample9_AA : ∀ i j : Fin 8, (sampleFrom 9).AA i j = (sampleLiteral9).AA i j := by
  decide +kernel

private theorem sample9_AS : ∀ i j : Fin 8, (sampleFrom 9).AS i j = (sampleLiteral9).AS i j := by
  decide +kernel

private theorem sample9_qm : (sampleFrom 9).qm = (sampleLiteral9).qm := by
  decide +kernel

private theorem sample9_c : (sampleFrom 9).c = (sampleLiteral9).c := by
  decide +kernel

private theorem sample9_d : (sampleFrom 9).d = (sampleLiteral9).d := by
  decide +kernel

private theorem sample_eq_9 : sampleFrom 9 = sampleLiteral9 :=
  sample_eq_of_fields _ _ (Matrix.ext sample9_J) (Matrix.ext sample9_Js) (Matrix.ext sample9_AA) (Matrix.ext sample9_AS) sample9_qm sample9_c sample9_d

private theorem sample10_J : ∀ i j : Fin 8, (sampleFrom 10).J i j = (sampleLiteral10).J i j := by
  decide +kernel

private theorem sample10_Js : ∀ i j : Fin 8, (sampleFrom 10).Js i j = (sampleLiteral10).Js i j := by
  decide +kernel

private theorem sample10_AA : ∀ i j : Fin 8, (sampleFrom 10).AA i j = (sampleLiteral10).AA i j := by
  decide +kernel

private theorem sample10_AS : ∀ i j : Fin 8, (sampleFrom 10).AS i j = (sampleLiteral10).AS i j := by
  decide +kernel

private theorem sample10_qm : (sampleFrom 10).qm = (sampleLiteral10).qm := by
  decide +kernel

private theorem sample10_c : (sampleFrom 10).c = (sampleLiteral10).c := by
  decide +kernel

private theorem sample10_d : (sampleFrom 10).d = (sampleLiteral10).d := by
  decide +kernel

private theorem sample_eq_10 : sampleFrom 10 = sampleLiteral10 :=
  sample_eq_of_fields _ _ (Matrix.ext sample10_J) (Matrix.ext sample10_Js) (Matrix.ext sample10_AA) (Matrix.ext sample10_AS) sample10_qm sample10_c sample10_d

private theorem sample11_J : ∀ i j : Fin 8, (sampleFrom 11).J i j = (sampleLiteral11).J i j := by
  decide +kernel

private theorem sample11_Js : ∀ i j : Fin 8, (sampleFrom 11).Js i j = (sampleLiteral11).Js i j := by
  decide +kernel

private theorem sample11_AA : ∀ i j : Fin 8, (sampleFrom 11).AA i j = (sampleLiteral11).AA i j := by
  decide +kernel

private theorem sample11_AS : ∀ i j : Fin 8, (sampleFrom 11).AS i j = (sampleLiteral11).AS i j := by
  decide +kernel

private theorem sample11_qm : (sampleFrom 11).qm = (sampleLiteral11).qm := by
  decide +kernel

private theorem sample11_c : (sampleFrom 11).c = (sampleLiteral11).c := by
  decide +kernel

private theorem sample11_d : (sampleFrom 11).d = (sampleLiteral11).d := by
  decide +kernel

private theorem sample_eq_11 : sampleFrom 11 = sampleLiteral11 :=
  sample_eq_of_fields _ _ (Matrix.ext sample11_J) (Matrix.ext sample11_Js) (Matrix.ext sample11_AA) (Matrix.ext sample11_AS) sample11_qm sample11_c sample11_d

private def sampleLiteral (i : Fin 12) : Sample :=
  ![sampleLiteral0,sampleLiteral1,sampleLiteral2,sampleLiteral3,sampleLiteral4,sampleLiteral5,sampleLiteral6,sampleLiteral7,sampleLiteral8,sampleLiteral9,sampleLiteral10,sampleLiteral11] i

private theorem sample_eq_literal (i : Fin 12) : sample i = sampleLiteral i := by
  rw [sample_eq_from]
  fin_cases i
  · exact sample_eq_0
  · exact sample_eq_1
  · exact sample_eq_2
  · exact sample_eq_3
  · exact sample_eq_4
  · exact sample_eq_5
  · exact sample_eq_6
  · exact sample_eq_7
  · exact sample_eq_8
  · exact sample_eq_9
  · exact sample_eq_10
  · exact sample_eq_11

private def fastOperatorEntry (i : Fin 1504) (j : Fin 448) : F :=
  if i.val < 1248 then
    pointRow (sampleLiteral (Fin.ofNat 12 (i.val/104))) (Fin.ofNat 104 i.val) j
  else operatorEntry i j

private theorem operatorEntry_eq_fast (i : Fin 1504) (j : Fin 448) :
    operatorEntry i j = fastOperatorEntry i j := by
  unfold fastOperatorEntry
  by_cases h : i.val < 1248
  · rw [if_pos h]
    unfold operatorEntry
    rw [if_pos h, sample_eq_literal]
  · rw [if_neg h]

def fastAlternativeMinor : M 448 := fun i j =>
  if i.val < 447 then fastOperatorEntry (selected i) j
  else if j = 0 then 1 else 0

theorem alternativeMinor_eq_fast : alternativeMinor = fastAlternativeMinor := by
  have h : alternativeMinor =
      (fun i j => if i.val < 447 then minor i j else if j = 0 then 1 else 0) := by
    unfold alternativeMinor
    ext i j
    simp [cache, Array.getD, Fin.isLt]
  rw [h]
  ext i j
  by_cases hi : i.val < 447
  · simp only [fastAlternativeMinor, if_pos hi]
    change operatorEntry (selected i) j = fastOperatorEntry (selected i) j
    exact operatorEntry_eq_fast _ _
  · simp only [fastAlternativeMinor, if_neg hi]

end Brent.Paper2.Nonlinear.OddRuling
