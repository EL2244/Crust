import WhiteBox.Cipher.Basic
import WhiteBox.Statements.Sanity

/-! # The cipher is the one in the paper -/

namespace WhiteBox

theorem lookups_add_the_entry : LookupsAddTheEntry := fun _ xor => lookup_xor xor

theorem table_ciphers_are_permutations : TableCiphersArePermutations := fun _ P => encrypt_bijective fun ℓ => (P ℓ).injective

end WhiteBox
