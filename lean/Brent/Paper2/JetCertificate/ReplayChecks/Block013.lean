import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [416,448). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0416 : checkNode (416 : NodeIndex) = true := by
  decide +kernel

private theorem node0417 : checkNode (417 : NodeIndex) = true := by
  decide +kernel

private theorem node0418 : checkNode (418 : NodeIndex) = true := by
  decide +kernel

private theorem node0419 : checkNode (419 : NodeIndex) = true := by
  decide +kernel

private theorem node0420 : checkNode (420 : NodeIndex) = true := by
  decide +kernel

private theorem node0421 : checkNode (421 : NodeIndex) = true := by
  decide +kernel

private theorem node0422 : checkNode (422 : NodeIndex) = true := by
  decide +kernel

private theorem node0423 : checkNode (423 : NodeIndex) = true := by
  decide +kernel

private theorem node0424 : checkNode (424 : NodeIndex) = true := by
  decide +kernel

private theorem node0425 : checkNode (425 : NodeIndex) = true := by
  decide +kernel

private theorem node0426 : checkNode (426 : NodeIndex) = true := by
  decide +kernel

private theorem node0427 : checkNode (427 : NodeIndex) = true := by
  decide +kernel

private theorem node0428 : checkNode (428 : NodeIndex) = true := by
  decide +kernel

private theorem node0429 : checkNode (429 : NodeIndex) = true := by
  decide +kernel

private theorem node0430 : checkNode (430 : NodeIndex) = true := by
  decide +kernel

private theorem node0431 : checkNode (431 : NodeIndex) = true := by
  decide +kernel

private theorem node0432 : checkNode (432 : NodeIndex) = true := by
  decide +kernel

private theorem node0433 : checkNode (433 : NodeIndex) = true := by
  decide +kernel

private theorem node0434 : checkNode (434 : NodeIndex) = true := by
  decide +kernel

private theorem node0435 : checkNode (435 : NodeIndex) = true := by
  decide +kernel

private theorem node0436 : checkNode (436 : NodeIndex) = true := by
  decide +kernel

private theorem node0437 : checkNode (437 : NodeIndex) = true := by
  decide +kernel

private theorem node0438 : checkNode (438 : NodeIndex) = true := by
  decide +kernel

private theorem node0439 : checkNode (439 : NodeIndex) = true := by
  decide +kernel

private theorem node0440 : checkNode (440 : NodeIndex) = true := by
  decide +kernel

private theorem node0441 : checkNode (441 : NodeIndex) = true := by
  decide +kernel

private theorem node0442 : checkNode (442 : NodeIndex) = true := by
  decide +kernel

private theorem node0443 : checkNode (443 : NodeIndex) = true := by
  decide +kernel

private theorem node0444 : checkNode (444 : NodeIndex) = true := by
  decide +kernel

private theorem node0445 : checkNode (445 : NodeIndex) = true := by
  decide +kernel

private theorem node0446 : checkNode (446 : NodeIndex) = true := by
  decide +kernel

private theorem node0447 : checkNode (447 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock013 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (416 + i.val)) = true := by
  fin_cases i
  · exact node0416
  · exact node0417
  · exact node0418
  · exact node0419
  · exact node0420
  · exact node0421
  · exact node0422
  · exact node0423
  · exact node0424
  · exact node0425
  · exact node0426
  · exact node0427
  · exact node0428
  · exact node0429
  · exact node0430
  · exact node0431
  · exact node0432
  · exact node0433
  · exact node0434
  · exact node0435
  · exact node0436
  · exact node0437
  · exact node0438
  · exact node0439
  · exact node0440
  · exact node0441
  · exact node0442
  · exact node0443
  · exact node0444
  · exact node0445
  · exact node0446
  · exact node0447

end Brent.Paper2.JetCertificate
