import ThreeXors.IndependentFactors.CopyAndOpen.OpeningsFromPads
import ThreeXors.IndependentFactors.QuadraticGenerator.ChoiceOfWindows

/-! # The sizes of the index sets

A form of Lemma 21.29, for the losses in Theorem 21.32. Throughout, `Z` bounds the number of names of the common length.
So it bounds every set that has names, and a small power of it bounds the whole setting (`count_le`). -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- A board with at most `m` owners, each with at most `n` posts, has at most `m * n` posts. -/
theorem Board.card_posts_le {X I : Type} [Fintype I] (β : Board X I) {m n : ℕ} (hI : Fintype.card I ≤ m)
    (h : ∀ o, Fintype.card (β.Post o) ≤ n) : Fintype.card (Σ o, β.Post o) ≤ m * n :=
  Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun o _ => h o).trans (Nat.mul_le_mul_right n hI))

namespace Quad.Frame

variable {Nd J V Jx X : Type} {C : Codes} {b Z : ℕ} (Φ : Frame Nd J V Jx C b)

include Φ in
theorem two_le_card_chunk : 2 ≤ Fintype.card C.Chunk := Fintype.card_bool.ge.trans (Fintype.card_le_of_embedding Φ.tag)

variable {Φ} (hZ : Fintype.card C.Chunk ^ Φ.len ≤ Z)
include hZ

/-- `Z` bounds the number of names of any shorter length. -/
theorem card_chunk_pow_le {l : ℕ} (hl : l ≤ Φ.len) : Fintype.card C.Chunk ^ l ≤ Z :=
  (Nat.pow_le_pow_right (two_pos.trans_le Φ.two_le_card_chunk) hl).trans hZ

/-- `Z` bounds the size of every set that has names of at most the common length. -/
theorem card_le {α : Type} [Fintype α] {l : ℕ} (c : Naming α C.Chunk l) (hl : l ≤ Φ.len) : Fintype.card α ≤ Z :=
  c.card_le.trans (card_chunk_pow_le hZ hl)

/-- `Z` bounds the number of bit strings of at most the common length. -/
theorem two_pow_le {l : ℕ} (hl : l ≤ Φ.len) : 2 ^ l ≤ Z :=
  (Nat.pow_le_pow_left Φ.two_le_card_chunk l).trans (card_chunk_pow_le hZ hl)

/-- The common length is at least 7, so `Z` absorbs small constant factors. -/
theorem large : 128 ≤ Z := two_pow_le hZ (l := 7) Φ.le_len

/-- `Z` bounds the number of stages of the sharing. -/
theorem stages_le : b ≤ Z := by
  have : 2 ^ b ≤ Φ.len := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact (Nat.lt_two_pow_self.le.trans this).trans (Nat.lt_two_pow_self.le.trans (two_pow_le hZ le_rfl))

/-- `3 ^ M`, which bounds the number of steps of the opening along strings, is at most Z². -/
theorem three_pow_le : 3 ^ Φ.M ≤ Z ^ 2 := by
  have words : 2 ^ Φ.M ≤ Z := by
    simpa using card_le hZ (α := Fin Φ.M → Bool) (Φ.wordBits.comap
      ⟨fun f => ⟨List.ofFn f, List.length_ofFn.le⟩, fun _ _ e => List.ofFn_injective (congrArg Subtype.val e)⟩) Φ.le_len
  calc 3 ^ Φ.M ≤ (2 ^ 2) ^ Φ.M := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ Φ.M) ^ 2 := pow_right_comm ..
    _ ≤ Z ^ 2 := Nat.pow_le_pow_left words 2

variable [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X] (lam : ℕ)
  {σ : System Nd (template C b) X} (Λ : Levels σ)

/-- `Z` bounds the number of summands of a factor. -/
theorem card_summands_le : Fintype.card (Φ.Cm lam Λ) ≤ Z := card_le hZ (Φ.wordCm lam Λ) Φ.le_len

/-- `Z` bounds the number of shares. -/
theorem card_input_shares_le : Fintype.card (Φ.share lam Λ).J ≤ Z :=
  card_le hZ (Φ.share lam Λ).nameJ (Φ.width_le_len lam Λ)

/-- The size of the setting is at most Z⁵. -/
theorem count_le : (Φ.setting lam Λ).count ≤ Z ^ 5 := by
  have large := large hZ
  have stages := stages_le hZ
  have steps := three_pow_le hZ
  have cm := card_summands_le hZ lam Λ
  have products := card_input_shares_le hZ lam Λ
  let c := Φ.wordCm lam Λ
  have keys := card_le hZ ((Φ.wordCell c).prod ((Φ.wordWire c).prod c)) Φ.le_len
  have pairs := card_le hZ (c.prod c) Φ.le_len
  have letters : Fintype.card (Φ.setting lam Λ).Letter ≤ 20 * b + 36 :=
    (Fintype.card_le_of_embedding ((Φ.letterEquiv lam Λ).symm.toEmbedding.trans .inr)).trans (card_ty_le b)
  have opening := (Φ.opening lam Λ).card_posts_le (card_le hZ (Φ.wordCell c) Φ.le_len)
    ((Φ.along lam Λ).card_post_le (Φ.wireBits c))
  have norm := (Φ.joining lam Λ).copy.card_posts_le (card_le hZ (Φ.wordDebt c) Φ.le_len) (Φ.joining lam Λ).card_post_le
  have copy := (Φ.sides lam Λ).copy.card_posts_le products (n := Z + Z) fun o => Fintype.card_sum.trans_le
    (Nat.add_le_add ((Fintype.card_subtype_le _).trans products) ((Fintype.card_subtype_le _).trans products))
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add keys products) letters)
    opening) norm) copy).trans ?_
  monomial_bound large

end Quad.Frame

end Pke.IndependentFactors
