import Brent.Paper2.Archive.Transport.ParserCore
import Brent.Paper2.Archive.Transport.TransportTextCertificate
import Brent.Paper2.Archive.Transport.TransportTokenCertificate

/-! The original rational dictionary has exactly the certified number of
nonempty polynomial terms in the original serialized text. -/
namespace Brent.Paper2.Archive.ActualTransport.ParserDictionaryCertificate

open TransportTokenCertificate

private theorem parsePoly_length (xs : List Nat) :
    (parsePoly xs).length = tokenCount xs :=
  List.length_map parseTerm

private theorem array_getD {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    xs.toArray.getD i fallback = xs.getD i fallback := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

private theorem ofFn_getD_take {α : Type} (xs : List α) (n : Nat)
    (hn : n ≤ xs.length) (fallback : α) :
    List.ofFn (fun i : Fin n => xs.getD i.val fallback) = xs.take n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn, List.getElem?_take]
  by_cases hi : i < n
  · have hix : i < xs.length := Nat.lt_of_lt_of_le hi hn
    simp only [hi, dif_pos, if_pos, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hix, Option.getD_some]
  · simp [hi]

private theorem parsed_terms_count (xs : List (List Nat)) (n : Nat)
    (hn : n ≤ xs.length) :
    ((Array.ofFn (fun i : Fin n => parsePoly (xs.toArray.getD i.val []))).toList.map
      List.length).sum = ((xs.take n).map tokenCount).sum := by
  simp only [Array.toList_ofFn, List.map_ofFn, Function.comp_def,
    parsePoly_length, array_getD]
  exact congrArg List.sum
    ((List.map_ofFn (f := fun i : Fin n => xs.getD i.val [])
      (g := tokenCount)).symm.trans
      (congrArg (List.map tokenCount) (ofFn_getD_take xs n hn [])))

private theorem dictionary_lines :
    dictionary = Array.ofFn (fun i : Fin 266 =>
      parsePoly (TransportLineData.lineList.toArray.getD i.val [])) :=
  congrArg (fun a : Array (List Nat) =>
    Array.ofFn (fun i : Fin 266 => parsePoly (a.getD i.val [])))
    TransportTextCertificate.lines_eq

private theorem dictionary_prefix_bound : 266 ≤ TransportLineData.lineList.length :=
  TransportLineData.lineList_length.symm ▸ (by decide : 266 ≤ 981)

theorem dictionary_term_count :
    (dictionary.toList.map List.length).sum = 4756 :=
  (congrArg (fun a : Array TransportCheck.Poly => (a.toList.map List.length).sum)
    dictionary_lines).trans
    ((parsed_terms_count TransportLineData.lineList 266 dictionary_prefix_bound).trans
      polynomial_token_count)

end Brent.Paper2.Archive.ActualTransport.ParserDictionaryCertificate
