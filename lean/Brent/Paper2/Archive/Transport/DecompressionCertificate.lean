import Brent.Paper2.Archive.Transport.DecompressionLengthReader
import Brent.Paper2.Archive.Transport.ByteAccess
import Brent.Paper2.Archive.BoundedIterationComposition

/-! Exact command-state certificates for the original decompressed length.
Each bounded calculation uses the certified original bytes. Their composition
retains the full original fuel of 12263, including its terminal fixed state. -/
namespace Brent.Paper2.Archive.ActualTransport.DecompressionCertificate
open BoundedIteration

private def countStep : Nat × Nat → ForInStep (Nat × Nat) :=
  DecompressionSize.readerStep 12263 ByteCertificate.blockRead 0

private theorem countStep_stops (s t : Nat × Nat) (h : countStep s = .done t) :
    countStep t = .done t := by
  by_cases hs : s.2 ≥ 12263
  · have ht : s = t := by
      simpa only [countStep, DecompressionSize.readerStep, if_pos hs,
        ForInStep.done.injEq] using h
    subst t
    simp only [countStep, DecompressionSize.readerStep, if_pos hs]
  · simp only [countStep, DecompressionSize.readerStep, if_neg hs] at h
    split at h <;> cases h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage0 :
    run countStep 64 (0, 0) = (774, 512) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage1 :
    run countStep 64 (774, 512) = (1463, 1024) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage2 :
    run countStep 64 (1463, 1024) = (2372, 1354) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage3 :
    run countStep 64 (2372, 1354) = (3084, 1687) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage4 :
    run countStep 64 (3084, 1687) = (3605, 1970) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage5 :
    run countStep 64 (3605, 1970) = (4281, 2214) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage6 :
    run countStep 64 (4281, 2214) = (4892, 2434) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage7 :
    run countStep 64 (4892, 2434) = (5713, 2681) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage8 :
    run countStep 64 (5713, 2681) = (6244, 2953) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage9 :
    run countStep 64 (6244, 2953) = (6827, 3364) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage10 :
    run countStep 64 (6827, 3364) = (7504, 3728) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage11 :
    run countStep 64 (7504, 3728) = (8214, 4115) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage12 :
    run countStep 64 (8214, 4115) = (8682, 4349) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage13 :
    run countStep 64 (8682, 4349) = (9337, 4561) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage14 :
    run countStep 64 (9337, 4561) = (9938, 4833) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage15 :
    run countStep 64 (9938, 4833) = (11077, 5083) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage16 :
    run countStep 64 (11077, 5083) = (11587, 5323) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage17 :
    run countStep 64 (11587, 5323) = (12372, 5547) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage18 :
    run countStep 64 (12372, 5547) = (12843, 5790) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage19 :
    run countStep 64 (12843, 5790) = (13380, 5977) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage20 :
    run countStep 64 (13380, 5977) = (13967, 6175) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage21 :
    run countStep 64 (13967, 6175) = (14711, 6434) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage22 :
    run countStep 64 (14711, 6434) = (15379, 6654) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage23 :
    run countStep 64 (15379, 6654) = (16107, 6889) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage24 :
    run countStep 64 (16107, 6889) = (16876, 7079) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage25 :
    run countStep 64 (16876, 7079) = (17489, 7280) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage26 :
    run countStep 64 (17489, 7280) = (18011, 7465) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage27 :
    run countStep 64 (18011, 7465) = (18728, 7653) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage28 :
    run countStep 64 (18728, 7653) = (19411, 7848) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage29 :
    run countStep 64 (19411, 7848) = (20224, 8042) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage30 :
    run countStep 64 (20224, 8042) = (21014, 8227) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage31 :
    run countStep 64 (21014, 8227) = (21785, 8415) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage32 :
    run countStep 64 (21785, 8415) = (22397, 8613) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage33 :
    run countStep 64 (22397, 8613) = (23054, 8806) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage34 :
    run countStep 64 (23054, 8806) = (23740, 8998) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage35 :
    run countStep 64 (23740, 8998) = (24318, 9222) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage36 :
    run countStep 64 (24318, 9222) = (24821, 9425) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage37 :
    run countStep 64 (24821, 9425) = (25513, 9626) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage38 :
    run countStep 64 (25513, 9626) = (25940, 9822) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage39 :
    run countStep 64 (25940, 9822) = (26522, 10015) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage40 :
    run countStep 64 (26522, 10015) = (27119, 10201) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage41 :
    run countStep 64 (27119, 10201) = (27693, 10391) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage42 :
    run countStep 64 (27693, 10391) = (28403, 10575) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage43 :
    run countStep 64 (28403, 10575) = (29140, 10764) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage44 :
    run countStep 64 (29140, 10764) = (29663, 10947) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage45 :
    run countStep 64 (29663, 10947) = (30160, 11159) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage46 :
    run countStep 64 (30160, 11159) = (30656, 11346) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage47 :
    run countStep 64 (30656, 11346) = (31120, 11532) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage48 :
    run countStep 64 (31120, 11532) = (31603, 11719) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage49 :
    run countStep 64 (31603, 11719) = (32061, 11912) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage50 :
    run countStep 64 (32061, 11912) = (32532, 12101) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count_stage51 :
    run countStep 55 (32532, 12101) = (32892, 12263) := by
  decide +kernel

private theorem readerLength_bytes :
    DecompressionSize.readerLength 12263 ByteCertificate.blockRead = 32892 := by
  apply DecompressionSize.readerLength_of_run 12263 ByteCertificate.blockRead 32892 12263
  calc
    run countStep 12263 (0, 0) = run countStep 12199 (774, 512) :=
      (run_add countStep countStep_stops 64 12199 (0, 0)).trans
        (congrArg (run countStep 12199) count_stage0)
    _ = run countStep 12135 (1463, 1024) :=
      (run_add countStep countStep_stops 64 12135 (774, 512)).trans
        (congrArg (run countStep 12135) count_stage1)
    _ = run countStep 12071 (2372, 1354) :=
      (run_add countStep countStep_stops 64 12071 (1463, 1024)).trans
        (congrArg (run countStep 12071) count_stage2)
    _ = run countStep 12007 (3084, 1687) :=
      (run_add countStep countStep_stops 64 12007 (2372, 1354)).trans
        (congrArg (run countStep 12007) count_stage3)
    _ = run countStep 11943 (3605, 1970) :=
      (run_add countStep countStep_stops 64 11943 (3084, 1687)).trans
        (congrArg (run countStep 11943) count_stage4)
    _ = run countStep 11879 (4281, 2214) :=
      (run_add countStep countStep_stops 64 11879 (3605, 1970)).trans
        (congrArg (run countStep 11879) count_stage5)
    _ = run countStep 11815 (4892, 2434) :=
      (run_add countStep countStep_stops 64 11815 (4281, 2214)).trans
        (congrArg (run countStep 11815) count_stage6)
    _ = run countStep 11751 (5713, 2681) :=
      (run_add countStep countStep_stops 64 11751 (4892, 2434)).trans
        (congrArg (run countStep 11751) count_stage7)
    _ = run countStep 11687 (6244, 2953) :=
      (run_add countStep countStep_stops 64 11687 (5713, 2681)).trans
        (congrArg (run countStep 11687) count_stage8)
    _ = run countStep 11623 (6827, 3364) :=
      (run_add countStep countStep_stops 64 11623 (6244, 2953)).trans
        (congrArg (run countStep 11623) count_stage9)
    _ = run countStep 11559 (7504, 3728) :=
      (run_add countStep countStep_stops 64 11559 (6827, 3364)).trans
        (congrArg (run countStep 11559) count_stage10)
    _ = run countStep 11495 (8214, 4115) :=
      (run_add countStep countStep_stops 64 11495 (7504, 3728)).trans
        (congrArg (run countStep 11495) count_stage11)
    _ = run countStep 11431 (8682, 4349) :=
      (run_add countStep countStep_stops 64 11431 (8214, 4115)).trans
        (congrArg (run countStep 11431) count_stage12)
    _ = run countStep 11367 (9337, 4561) :=
      (run_add countStep countStep_stops 64 11367 (8682, 4349)).trans
        (congrArg (run countStep 11367) count_stage13)
    _ = run countStep 11303 (9938, 4833) :=
      (run_add countStep countStep_stops 64 11303 (9337, 4561)).trans
        (congrArg (run countStep 11303) count_stage14)
    _ = run countStep 11239 (11077, 5083) :=
      (run_add countStep countStep_stops 64 11239 (9938, 4833)).trans
        (congrArg (run countStep 11239) count_stage15)
    _ = run countStep 11175 (11587, 5323) :=
      (run_add countStep countStep_stops 64 11175 (11077, 5083)).trans
        (congrArg (run countStep 11175) count_stage16)
    _ = run countStep 11111 (12372, 5547) :=
      (run_add countStep countStep_stops 64 11111 (11587, 5323)).trans
        (congrArg (run countStep 11111) count_stage17)
    _ = run countStep 11047 (12843, 5790) :=
      (run_add countStep countStep_stops 64 11047 (12372, 5547)).trans
        (congrArg (run countStep 11047) count_stage18)
    _ = run countStep 10983 (13380, 5977) :=
      (run_add countStep countStep_stops 64 10983 (12843, 5790)).trans
        (congrArg (run countStep 10983) count_stage19)
    _ = run countStep 10919 (13967, 6175) :=
      (run_add countStep countStep_stops 64 10919 (13380, 5977)).trans
        (congrArg (run countStep 10919) count_stage20)
    _ = run countStep 10855 (14711, 6434) :=
      (run_add countStep countStep_stops 64 10855 (13967, 6175)).trans
        (congrArg (run countStep 10855) count_stage21)
    _ = run countStep 10791 (15379, 6654) :=
      (run_add countStep countStep_stops 64 10791 (14711, 6434)).trans
        (congrArg (run countStep 10791) count_stage22)
    _ = run countStep 10727 (16107, 6889) :=
      (run_add countStep countStep_stops 64 10727 (15379, 6654)).trans
        (congrArg (run countStep 10727) count_stage23)
    _ = run countStep 10663 (16876, 7079) :=
      (run_add countStep countStep_stops 64 10663 (16107, 6889)).trans
        (congrArg (run countStep 10663) count_stage24)
    _ = run countStep 10599 (17489, 7280) :=
      (run_add countStep countStep_stops 64 10599 (16876, 7079)).trans
        (congrArg (run countStep 10599) count_stage25)
    _ = run countStep 10535 (18011, 7465) :=
      (run_add countStep countStep_stops 64 10535 (17489, 7280)).trans
        (congrArg (run countStep 10535) count_stage26)
    _ = run countStep 10471 (18728, 7653) :=
      (run_add countStep countStep_stops 64 10471 (18011, 7465)).trans
        (congrArg (run countStep 10471) count_stage27)
    _ = run countStep 10407 (19411, 7848) :=
      (run_add countStep countStep_stops 64 10407 (18728, 7653)).trans
        (congrArg (run countStep 10407) count_stage28)
    _ = run countStep 10343 (20224, 8042) :=
      (run_add countStep countStep_stops 64 10343 (19411, 7848)).trans
        (congrArg (run countStep 10343) count_stage29)
    _ = run countStep 10279 (21014, 8227) :=
      (run_add countStep countStep_stops 64 10279 (20224, 8042)).trans
        (congrArg (run countStep 10279) count_stage30)
    _ = run countStep 10215 (21785, 8415) :=
      (run_add countStep countStep_stops 64 10215 (21014, 8227)).trans
        (congrArg (run countStep 10215) count_stage31)
    _ = run countStep 10151 (22397, 8613) :=
      (run_add countStep countStep_stops 64 10151 (21785, 8415)).trans
        (congrArg (run countStep 10151) count_stage32)
    _ = run countStep 10087 (23054, 8806) :=
      (run_add countStep countStep_stops 64 10087 (22397, 8613)).trans
        (congrArg (run countStep 10087) count_stage33)
    _ = run countStep 10023 (23740, 8998) :=
      (run_add countStep countStep_stops 64 10023 (23054, 8806)).trans
        (congrArg (run countStep 10023) count_stage34)
    _ = run countStep 9959 (24318, 9222) :=
      (run_add countStep countStep_stops 64 9959 (23740, 8998)).trans
        (congrArg (run countStep 9959) count_stage35)
    _ = run countStep 9895 (24821, 9425) :=
      (run_add countStep countStep_stops 64 9895 (24318, 9222)).trans
        (congrArg (run countStep 9895) count_stage36)
    _ = run countStep 9831 (25513, 9626) :=
      (run_add countStep countStep_stops 64 9831 (24821, 9425)).trans
        (congrArg (run countStep 9831) count_stage37)
    _ = run countStep 9767 (25940, 9822) :=
      (run_add countStep countStep_stops 64 9767 (25513, 9626)).trans
        (congrArg (run countStep 9767) count_stage38)
    _ = run countStep 9703 (26522, 10015) :=
      (run_add countStep countStep_stops 64 9703 (25940, 9822)).trans
        (congrArg (run countStep 9703) count_stage39)
    _ = run countStep 9639 (27119, 10201) :=
      (run_add countStep countStep_stops 64 9639 (26522, 10015)).trans
        (congrArg (run countStep 9639) count_stage40)
    _ = run countStep 9575 (27693, 10391) :=
      (run_add countStep countStep_stops 64 9575 (27119, 10201)).trans
        (congrArg (run countStep 9575) count_stage41)
    _ = run countStep 9511 (28403, 10575) :=
      (run_add countStep countStep_stops 64 9511 (27693, 10391)).trans
        (congrArg (run countStep 9511) count_stage42)
    _ = run countStep 9447 (29140, 10764) :=
      (run_add countStep countStep_stops 64 9447 (28403, 10575)).trans
        (congrArg (run countStep 9447) count_stage43)
    _ = run countStep 9383 (29663, 10947) :=
      (run_add countStep countStep_stops 64 9383 (29140, 10764)).trans
        (congrArg (run countStep 9383) count_stage44)
    _ = run countStep 9319 (30160, 11159) :=
      (run_add countStep countStep_stops 64 9319 (29663, 10947)).trans
        (congrArg (run countStep 9319) count_stage45)
    _ = run countStep 9255 (30656, 11346) :=
      (run_add countStep countStep_stops 64 9255 (30160, 11159)).trans
        (congrArg (run countStep 9255) count_stage46)
    _ = run countStep 9191 (31120, 11532) :=
      (run_add countStep countStep_stops 64 9191 (30656, 11346)).trans
        (congrArg (run countStep 9191) count_stage47)
    _ = run countStep 9127 (31603, 11719) :=
      (run_add countStep countStep_stops 64 9127 (31120, 11532)).trans
        (congrArg (run countStep 9127) count_stage48)
    _ = run countStep 9063 (32061, 11912) :=
      (run_add countStep countStep_stops 64 9063 (31603, 11719)).trans
        (congrArg (run countStep 9063) count_stage49)
    _ = run countStep 8999 (32532, 12101) :=
      (run_add countStep countStep_stops 64 8999 (32061, 11912)).trans
        (congrArg (run countStep 8999) count_stage50)
    _ = run countStep 8944 (32892, 12263) :=
      (run_add countStep countStep_stops 55 8944 (32532, 12101)).trans
        (congrArg (run countStep 8944) count_stage51)
    _ = (32892, 12263) := run_fixed countStep (32892, 12263) (by rfl) 8944

theorem decoded_size : raw.size = 32892 :=
  (DecompressionSize.decompress_size (decode64 payload)).trans
    ((congrArg DecompressionSize.decodedLength ByteCertificate.decode64_payload_eq).trans
      ((DecompressionSize.decodedLength_eq_reader ByteCertificate.decodedBytes 12263
        ByteCertificate.blockRead ByteCertificate.decodedBytes_size
        ByteCertificate.decodedBytes_getD).trans readerLength_bytes))

end Brent.Paper2.Archive.ActualTransport.DecompressionCertificate
