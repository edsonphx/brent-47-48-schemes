import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear6Chunk0 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, 2, 0, 0, 0,
  2, 0, 0, 0, Int.negSucc 1, 0, 0, 0
]

private def linear6Chunk1 : Array Int := #[
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 0, Int.negSucc 1, 0, 0
]

private def linear6Chunk2 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, 8, 0, 0, 8, 8,
  0, 0, Int.negSucc 15, 0, 0, 0, Int.negSucc 15, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, Int.negSucc 27, 12, 16, 0, Int.negSucc 27, 12, 16,
  0, 0, 8, Int.negSucc 7, 0, 0, 8, Int.negSucc 7
]

private def linear6Chunk3 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk4 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  4, Int.negSucc 3, 4, 0, 0, 0, 0, 0,
  4, Int.negSucc 3, 4, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, Int.negSucc 0, 0, 0, 2, 1,
  0, 0, 2, 1, 0, 0, 2, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk5 : Array Int := #[
  0, 8, Int.negSucc 7, 0, 0, 16, 0, Int.negSucc 15,
  0, Int.negSucc 7, 8, 0, 0, 16, 0, Int.negSucc 15,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, Int.negSucc 7, 8, 8, 8, 8, Int.negSucc 7,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, Int.negSucc 1, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk7 : Array Int := #[
  0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0
]

private def linear6Chunk8 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, 0, 8, 0, 0, 8, 0, 8,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk9 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 0, 2, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0
]

private def linear6Chunk10 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 2, 0, 0, 0
]

private def linear6Chunk11 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, 8, Int.negSucc 7, 8, 8, Int.negSucc 7, 8,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk12 : Array Int := #[
  Int.negSucc 7, Int.negSucc 7, 0, 0, Int.negSucc 7, Int.negSucc 7, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 7, 8, 0, 0, Int.negSucc 7, 8,
  12, 0, 0, 12, 12, 0, 0, 12,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk13 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, 2,
  Int.negSucc 1, 2, 2, 2, 0, 0, Int.negSucc 1, 2
]

private def linear6Chunk14 : Array Int := #[
  Int.negSucc 3, 4, 0, Int.negSucc 3, 4, Int.negSucc 3, 0, 4,
  Int.negSucc 3, 4, Int.negSucc 3, 0, Int.negSucc 3, 4, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 4, 0
]

private def linear6Chunk15 : Array Int := #[
  0, 0, 2, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 7, 0, 8, 8, 0, 8, 0
]

private def linear6Chunk16 : Array Int := #[
  Int.negSucc 1, 2, 2, 2, 2, 2, 2, Int.negSucc 1,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 2, 0, 0, 0, 2, 0,
  0, 0, 0, 0, Int.negSucc 0, 0, 1, 1,
  0, 0, 0, 0, Int.negSucc 0, 0, 1, 1
]

private def linear6Chunk17 : Array Int := #[
  0, 16, 0, Int.negSucc 15, 0, 8, Int.negSucc 7, 0,
  0, 16, 0, Int.negSucc 15, 0, Int.negSucc 7, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk19 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, 0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0,
  Int.negSucc 3, 4, 0, 0, Int.negSucc 3, 4, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 0, 0, 4, 4, 0, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk21 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 4, 0, 0, 4, 4,
  0, 0, 4, 12, 0, 0, 4, 12
]

private def linear6Chunk22 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 4, Int.negSucc 3, 0, 0, 4, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, 0, 0, 4, 4, 0, 0,
  Int.negSucc 3, Int.negSucc 11, 0, 0, 4, 12, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk23 : Array Int := #[
  Int.negSucc 3, 0, 0, Int.negSucc 3, 4, 0, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 3, Int.negSucc 3, 2, Int.negSucc 1,
  Int.negSucc 1, 2, 2, 2, 4, 4, Int.negSucc 1, 2,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3,
  0, 0, 4, 0, 0, 0, Int.negSucc 3, 0
]

private def linear6Chunk24 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 7, Int.negSucc 7, 0, 0, 8, 8,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk25 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7,
  0, 4, Int.negSucc 3, 0, 0, Int.negSucc 3, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk26 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  8, Int.negSucc 7, 8, 8, 8, Int.negSucc 7, 8, 8,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk27 : Array Int := #[
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  16, 0, 16, 0, 8, 0, 0, 8,
  16, 0, 16, 0, Int.negSucc 7, 0, 0, Int.negSucc 7,
  Int.negSucc 1, Int.negSucc 3, 2, 0, Int.negSucc 1, Int.negSucc 3, Int.negSucc 1, 0,
  Int.negSucc 1, Int.negSucc 3, 2, 0, 2, 4, 2, 0
]

private def linear6Chunk28 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 15, 0, 16, 0, Int.negSucc 15, 8, 8,
  0, Int.negSucc 15, 0, 16, 0, 16, Int.negSucc 7, Int.negSucc 7,
  Int.negSucc 1, Int.negSucc 2, 0, 0, Int.negSucc 1, Int.negSucc 2, 0, 0,
  2, 3, 0, 0, Int.negSucc 1, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk29 : Array Int := #[
  Int.negSucc 7, 0, 0, Int.negSucc 7, Int.negSucc 15, 0, Int.negSucc 15, 0,
  8, 0, 0, 8, Int.negSucc 15, 0, Int.negSucc 15, 0,
  Int.negSucc 7, Int.negSucc 7, 0, 0, 8, 8, 0, 0,
  16, 0, 0, 0, Int.negSucc 15, 0, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  20, 0, 16, 4, Int.negSucc 19, 0, Int.negSucc 15, Int.negSucc 3,
  0, 0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7
]

private def linear6Chunk30 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, 8, 8, 8, Int.negSucc 7, 8, 8, 8,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 4, 0, 0, Int.negSucc 3, Int.negSucc 3,
  0, 0, 4, Int.negSucc 3, 0, 0, Int.negSucc 3, 4
]

private def linear6Chunk31 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 4, Int.negSucc 3, 0, 0, Int.negSucc 3, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 1, 0, 0, 0
]

private def linear6Chunk32 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk33 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk34 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear6Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 4, Int.negSucc 1, 0, 2, 4, 2, 0,
  Int.negSucc 1, Int.negSucc 3, 2, 0, 2, 4, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 15, 8, 8, 0, Int.negSucc 15, 0, 16,
  0, 16, Int.negSucc 7, Int.negSucc 7, 0, Int.negSucc 15, 0, 16
]

def linearAt6 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear6Chunk0
    | 1 => linear6Chunk1
    | 2 => linear6Chunk2
    | 3 => linear6Chunk3
    | 4 => linear6Chunk4
    | 5 => linear6Chunk5
    | 6 => linear6Chunk6
    | 7 => linear6Chunk7
    | 8 => linear6Chunk8
    | 9 => linear6Chunk9
    | 10 => linear6Chunk10
    | 11 => linear6Chunk11
    | 12 => linear6Chunk12
    | 13 => linear6Chunk13
    | 14 => linear6Chunk14
    | 15 => linear6Chunk15
    | 16 => linear6Chunk16
    | 17 => linear6Chunk17
    | 18 => linear6Chunk18
    | 19 => linear6Chunk19
    | 20 => linear6Chunk20
    | 21 => linear6Chunk21
    | 22 => linear6Chunk22
    | 23 => linear6Chunk23
    | 24 => linear6Chunk24
    | 25 => linear6Chunk25
    | 26 => linear6Chunk26
    | 27 => linear6Chunk27
    | 28 => linear6Chunk28
    | 29 => linear6Chunk29
    | 30 => linear6Chunk30
    | 31 => linear6Chunk31
    | 32 => linear6Chunk32
    | 33 => linear6Chunk33
    | 34 => linear6Chunk34
    | 35 => linear6Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
