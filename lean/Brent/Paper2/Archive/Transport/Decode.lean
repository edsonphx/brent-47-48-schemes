import Brent.Paper2.Archive.Transport.ParserClearingCertificate
import Brent.Paper2.Archive.Transport.ParserDictionaryCertificate
import Brent.Paper2.Archive.Transport.TransportTextCertificate
import Brent.Paper2.Archive.Transport.TextCore
import Brent.Paper2.Archive.TransportCheck
import Brent.Paper2.Archive.Transport.DecompressionCore
import Brent.Paper2.Archive.Transport.DecompressionCertificate
import Brent.Paper2.Archive.Transport.Packed0
import Brent.Paper2.Archive.Transport.Packed1
import Brent.Paper2.Archive.Transport.Packed2
import Brent.Paper2.Archive.Transport.Packed3
import Brent.Paper2.Archive.Transport.Packed4
import Brent.Paper2.Archive.Transport.Packed5
import Brent.Paper2.Archive.Transport.Packed6
import Brent.Paper2.Archive.Transport.Packed7

/-! Pure Lean decoding of exact rational factorized coefficient data.
The packed blocks contain 266 integer polynomials (4756 monomials),
512 tensor fractions, 198 vector-field fractions, and two clearing
polynomials. Compression affects only data representation: every
algebraic identity is independently checked by SparseRat in Lean. -/
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck

-- Each closed check is reduced independently by the kernel. Avoid
-- duplicating the full decision reduction in the tactic elaborator.
private theorem encoded_size : (decode64 payload).size=12263 :=
  (congrArg Array.size ByteCertificate.decode64_payload_eq).trans
    ByteCertificate.decodedBytes_size

private theorem decoded_size : raw.size=32892 :=
  DecompressionCertificate.decoded_size

private theorem line_count : lines.size=981 :=
  TransportTextCertificate.line_count

private theorem dictionary_term_count :
    (dictionary.toList.map List.length).sum=4756 :=
  ParserDictionaryCertificate.dictionary_term_count

theorem data_sizes : (decode64 payload).size=12263 ∧ raw.size=32892 ∧
    lines.size=981 ∧ (dictionary.toList.map List.length).sum=4756 :=
  ⟨encoded_size, decoded_size, line_count, dictionary_term_count⟩

private theorem tensor_clearing_valid :
    ∀ i : Fin 512, valid scaleFraction (tensorFractions.getD i.val ⟨0,[],[]⟩)=true :=
  ParserClearingCertificate.tensor_clearing_valid

private theorem coefficient_clearing_valid :
    ∀ i : Fin 198, valid clearFraction (coeffFractions.getD i.val ⟨0,[],[]⟩)=true :=
  ParserClearingCertificate.coefficient_clearing_valid

theorem clearing_valid :
    (∀ i : Fin 512, valid scaleFraction (tensorFractions.getD i.val ⟨0,[],[]⟩)=true) ∧
    (∀ i : Fin 198, valid clearFraction (coeffFractions.getD i.val ⟨0,[],[]⟩)=true) :=
  ⟨tensor_clearing_valid, coefficient_clearing_valid⟩

end Brent.Paper2.Archive.ActualTransport
