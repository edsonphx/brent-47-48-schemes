import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2400,2432). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2400 : checkNode (2400 : NodeIndex) = true := by
  decide +kernel

private theorem node2401 : checkNode (2401 : NodeIndex) = true := by
  decide +kernel

private theorem node2402 : checkNode (2402 : NodeIndex) = true := by
  decide +kernel

private theorem node2403 : checkNode (2403 : NodeIndex) = true := by
  decide +kernel

private theorem node2404 : checkNode (2404 : NodeIndex) = true := by
  decide +kernel

private theorem node2405 : checkNode (2405 : NodeIndex) = true := by
  decide +kernel

private theorem node2406 : checkNode (2406 : NodeIndex) = true := by
  decide +kernel

private theorem node2407 : checkNode (2407 : NodeIndex) = true := by
  decide +kernel

private theorem node2408 : checkNode (2408 : NodeIndex) = true := by
  decide +kernel

private theorem node2409 : checkNode (2409 : NodeIndex) = true := by
  decide +kernel

private theorem node2410 : checkNode (2410 : NodeIndex) = true := by
  decide +kernel

private theorem node2411 : checkNode (2411 : NodeIndex) = true := by
  decide +kernel

private theorem node2412 : checkNode (2412 : NodeIndex) = true := by
  decide +kernel

private theorem node2413 : checkNode (2413 : NodeIndex) = true := by
  decide +kernel

private theorem node2414 : checkNode (2414 : NodeIndex) = true := by
  decide +kernel

private theorem node2415 : checkNode (2415 : NodeIndex) = true := by
  decide +kernel

private theorem node2416 : checkNode (2416 : NodeIndex) = true := by
  decide +kernel

private theorem node2417 : checkNode (2417 : NodeIndex) = true := by
  decide +kernel

private theorem node2418 : checkNode (2418 : NodeIndex) = true := by
  decide +kernel

private theorem node2419 : checkNode (2419 : NodeIndex) = true := by
  decide +kernel

private theorem node2420 : checkNode (2420 : NodeIndex) = true := by
  decide +kernel

private theorem node2421 : checkNode (2421 : NodeIndex) = true := by
  decide +kernel

private theorem node2422 : checkNode (2422 : NodeIndex) = true := by
  decide +kernel

private theorem node2423 : checkNode (2423 : NodeIndex) = true := by
  decide +kernel

private theorem node2424 : checkNode (2424 : NodeIndex) = true := by
  decide +kernel

private theorem node2425 : checkNode (2425 : NodeIndex) = true := by
  decide +kernel

private theorem node2426 : checkNode (2426 : NodeIndex) = true := by
  decide +kernel

private theorem node2427 : checkNode (2427 : NodeIndex) = true := by
  decide +kernel

private theorem node2428 : checkNode (2428 : NodeIndex) = true := by
  decide +kernel

private theorem node2429 : checkNode (2429 : NodeIndex) = true := by
  decide +kernel

private theorem node2430 : checkNode (2430 : NodeIndex) = true := by
  decide +kernel

private theorem node2431 : checkNode (2431 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock075 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2400 + i.val)) = true := by
  fin_cases i
  · exact node2400
  · exact node2401
  · exact node2402
  · exact node2403
  · exact node2404
  · exact node2405
  · exact node2406
  · exact node2407
  · exact node2408
  · exact node2409
  · exact node2410
  · exact node2411
  · exact node2412
  · exact node2413
  · exact node2414
  · exact node2415
  · exact node2416
  · exact node2417
  · exact node2418
  · exact node2419
  · exact node2420
  · exact node2421
  · exact node2422
  · exact node2423
  · exact node2424
  · exact node2425
  · exact node2426
  · exact node2427
  · exact node2428
  · exact node2429
  · exact node2430
  · exact node2431

end Brent.Paper2.JetCertificate
