import EKEM.Statements
import EKEM.Scheme.Keys
import EKEM.Scheme.CiphertextEncoding
import EKEM.Hashing.Halves

/-! # The sizes of a public key and of a ciphertext -/

noncomputable section
namespace EKEM

variable {H : Hash} {pk : PublicKey} {K : Message} {ct : List Bool}

/-- An honest ciphertext encodes valid spaces. -/
theorem exists_spaces_of_encrypt (valid : pk.Valid) (h : encrypt H pk K = some ct) :
    ∃ S : Spaces, S.Valid ∧ S.encode ++ tagOf H pk K = ct := by
  obtain ⟨C₀, code, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨S, spaces, result⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨T, t⟩, read, rfl⟩ := Option.map_eq_some_iff.1 code
  exact ⟨S, valid_of_makeSpaces (isSelfDual_graph (solution_spec read).1.1 t) (isSelfDual_graph valid.skew _)
    (Sorting.card_top _) (Sorting.card_top _) spaces, Option.some.inj result⟩

theorem length_of_encrypt (valid : pk.Valid) (h : encrypt H pk K = some ct) : ct.length = 8 * 10248940 := by
  obtain ⟨S, valid, eq⟩ := exists_spaces_of_encrypt valid h
  rw [← eq, List.length_append, S.length_encode valid, tagOf, length_first]

theorem sizes : Sizes := by
  refine ⟨fun H seed g sk h => ?_, fun H x K ct key h => ?_⟩
  · obtain ⟨C₀, -, key⟩ := Option.bind_eq_some_iff.1 h
    exact PublicKey.length_encode (makeKey_spec key).1.pk
  · obtain ⟨pk, decoded, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ct', encrypted, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨length_of_encrypt (decodeKey_eq_some.1 decoded).1 encrypted, length_first⟩

end EKEM
