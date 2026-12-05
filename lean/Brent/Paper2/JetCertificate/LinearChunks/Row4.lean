import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear4Chunk0 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, 2, 0, 0, 0
]

private def linear4Chunk1 : Array Int := #[
  1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 0, Int.negSucc 1, 0, 0
]

private def linear4Chunk2 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 7, Int.negSucc 7, 0, 0, Int.negSucc 7, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 12, Int.negSucc 3, Int.negSucc 7, 0, 12, Int.negSucc 3, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk3 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk4 : Array Int := #[
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 0, 0, 0, 0,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 1, 0, 0, 2, Int.negSucc 0,
  0, 0, 2, Int.negSucc 0, 0, 0, 2, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk5 : Array Int := #[
  0, Int.negSucc 7, 8, 0, 0, Int.negSucc 15, 0, 16,
  0, 8, Int.negSucc 7, 0, 0, Int.negSucc 15, 0, 16,
  Int.negSucc 7, Int.negSucc 7, Int.negSucc 7, 8, 8, 8, 8, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, Int.negSucc 1, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk7 : Array Int := #[
  0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0
]

private def linear4Chunk8 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 4,
  Int.negSucc 7, 0, 8, 0, 0, 8, 0, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk9 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 2, 0, 0, 0, 2, 0
]

private def linear4Chunk10 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 2, 0, 0, 0
]

private def linear4Chunk11 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, 8, Int.negSucc 7, 8, 8, Int.negSucc 7, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk12 : Array Int := #[
  Int.negSucc 7, 8, 0, 0, Int.negSucc 7, 8, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 0, 8, Int.negSucc 3, 4, 0, 8, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk13 : Array Int := #[
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  Int.negSucc 3, 4, 0, Int.negSucc 3, 0, 0, 0, 0,
  Int.negSucc 3, 4, 0, Int.negSucc 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 2, 2, 0, 0, 2, Int.negSucc 1,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0, 0, 2, Int.negSucc 1
]

private def linear4Chunk14 : Array Int := #[
  4, Int.negSucc 3, 0, 4, Int.negSucc 3, 4, 0, Int.negSucc 3,
  4, Int.negSucc 3, 4, 0, 4, Int.negSucc 3, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, 0
]

private def linear4Chunk15 : Array Int := #[
  0, 0, Int.negSucc 1, 0, 0, 0, 2, 0,
  0, 0, 2, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 7, 0, 8, 8, 0, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk16 : Array Int := #[
  Int.negSucc 1, 2, 2, 2, 2, 2, 2, Int.negSucc 1,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 2, 0, 0, 0, 2, 0,
  0, 0, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0
]

private def linear4Chunk17 : Array Int := #[
  0, Int.negSucc 15, 0, 16, 0, Int.negSucc 7, 8, 0,
  0, Int.negSucc 15, 0, 16, 0, 8, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk19 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 12, 0, 0, Int.negSucc 3, 12, 0, 0,
  Int.negSucc 3, 4, 0, 0, Int.negSucc 3, 4, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk21 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 4, 0, 0, 4, 4,
  0, 0, 4, Int.negSucc 3, 0, 0, 4, Int.negSucc 3
]

private def linear4Chunk22 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 4, 0, 0, Int.negSucc 3, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, 0, 0, 4, 4, 0, 0,
  Int.negSucc 3, 4, 0, 0, 4, Int.negSucc 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk23 : Array Int := #[
  4, 0, 0, 4, Int.negSucc 3, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 4, 4, Int.negSucc 1, 2,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, 2, Int.negSucc 1,
  0, 0, 0, 4, 0, 0, 0, 4,
  0, 0, Int.negSucc 3, 0, 0, 0, 4, 0
]

private def linear4Chunk24 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk25 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 12, Int.negSucc 3, Int.negSucc 7, 0, Int.negSucc 11, 4, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk26 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  8, Int.negSucc 7, 8, 8, 8, Int.negSucc 7, 8, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk27 : Array Int := #[
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, 0, 3, 3, 3,
  0, 0, 0, 0, 0, 3, 3, 3,
  Int.negSucc 15, 0, Int.negSucc 15, 0, Int.negSucc 7, 0, 0, Int.negSucc 7,
  Int.negSucc 15, 0, Int.negSucc 15, 0, 8, 0, 0, 8,
  Int.negSucc 1, 4, 2, 0, Int.negSucc 1, 4, Int.negSucc 1, 0,
  Int.negSucc 1, 4, 2, 0, 2, Int.negSucc 3, 2, 0
]

private def linear4Chunk28 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 16, 0, Int.negSucc 15, 0, 16, Int.negSucc 7, Int.negSucc 7,
  0, 16, 0, Int.negSucc 15, 0, Int.negSucc 15, 8, 8,
  Int.negSucc 1, 3, 0, 0, Int.negSucc 1, 3, 0, 0,
  2, Int.negSucc 2, 0, 0, Int.negSucc 1, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk29 : Array Int := #[
  8, 0, 0, 8, 16, 0, 16, 0,
  Int.negSucc 7, 0, 0, Int.negSucc 7, 16, 0, 16, 0,
  8, 8, 0, 0, Int.negSucc 7, Int.negSucc 7, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, Int.negSucc 7, 4, 4, 0, 8, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk30 : Array Int := #[
  Int.negSucc 7, 8, 8, 8, Int.negSucc 7, 8, 8, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, Int.negSucc 11, 0, 0, Int.negSucc 3, 12,
  0, 0, 4, Int.negSucc 3, 0, 0, Int.negSucc 3, 4
]

private def linear4Chunk31 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 4, 0, 0, 4, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 1, 0, 0, 0
]

private def linear4Chunk32 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk33 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk34 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  1, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear4Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 3, Int.negSucc 1, 0, 2, Int.negSucc 3, 2, 0,
  Int.negSucc 1, 4, 2, 0, 2, Int.negSucc 3, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 16, Int.negSucc 7, Int.negSucc 7, 0, 16, 0, Int.negSucc 15,
  0, Int.negSucc 15, 8, 8, 0, 16, 0, Int.negSucc 15
]

def linearAt4 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear4Chunk0
    | 1 => linear4Chunk1
    | 2 => linear4Chunk2
    | 3 => linear4Chunk3
    | 4 => linear4Chunk4
    | 5 => linear4Chunk5
    | 6 => linear4Chunk6
    | 7 => linear4Chunk7
    | 8 => linear4Chunk8
    | 9 => linear4Chunk9
    | 10 => linear4Chunk10
    | 11 => linear4Chunk11
    | 12 => linear4Chunk12
    | 13 => linear4Chunk13
    | 14 => linear4Chunk14
    | 15 => linear4Chunk15
    | 16 => linear4Chunk16
    | 17 => linear4Chunk17
    | 18 => linear4Chunk18
    | 19 => linear4Chunk19
    | 20 => linear4Chunk20
    | 21 => linear4Chunk21
    | 22 => linear4Chunk22
    | 23 => linear4Chunk23
    | 24 => linear4Chunk24
    | 25 => linear4Chunk25
    | 26 => linear4Chunk26
    | 27 => linear4Chunk27
    | 28 => linear4Chunk28
    | 29 => linear4Chunk29
    | 30 => linear4Chunk30
    | 31 => linear4Chunk31
    | 32 => linear4Chunk32
    | 33 => linear4Chunk33
    | 34 => linear4Chunk34
    | 35 => linear4Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
