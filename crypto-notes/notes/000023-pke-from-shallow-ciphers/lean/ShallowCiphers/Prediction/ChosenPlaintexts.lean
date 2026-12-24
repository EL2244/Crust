import ShallowCiphers.Background.Basic

/-! # A small circuit reads few of its inputs

So a circuit that is given a whole codebook is an attacker with a few plaintexts, chosen in advance. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

variable {α β : Type} [Bits α]

/-- f depends only on the bits at the positions in T. -/
def ReadsOnly (T : Finset (Idx α)) (f : α → β) : Prop := ∀ x y, (∀ i ∈ T, bit i x = bit i y) → f x = f y

theorem ReadsOnly.mono {T T' : Finset (Idx α)} {f : α → β} (h : ReadsOnly T f) (sub : T ⊆ T') : ReadsOnly T' f :=
  fun x y same => h x y fun i mem => same i (sub mem)

/-- Each wire that is an input adds at most one position. -/
private theorem readsOnly_wires {ι : Type} [Fintype ι] {T : Finset (Idx α)} {w : ι → α → F2}
    (h : ∀ j, w j ∈ inputs α ∨ ReadsOnly T (w j)) :
    ∃ T', T ⊆ T' ∧ T'.card ≤ T.card + Fintype.card ι ∧ ∀ j, ReadsOnly T' (w j) := by
  classical
  have one (j : ι) : ∃ U : Finset (Idx α), U.card ≤ 1 ∧ ReadsOnly (T ∪ U) (w j) := by
    rcases h j with (⟨i, input⟩ | ⟨c, constant⟩) | old
    · exact ⟨{i}, by simp, fun x y same => input ▸ same i (by simp)⟩
    · exact ⟨∅, by simp, fun x y _ => constant ▸ rfl⟩
    · exact ⟨∅, by simp, old.mono Finset.subset_union_left⟩
  choose U small reads using one
  have few := Finset.card_biUnion_le_card_mul Finset.univ U 1 fun j _ => small j
  refine ⟨T ∪ Finset.univ.biUnion U, Finset.subset_union_left,
    (Finset.card_union_le ..).trans (by simpa using few), fun j => (reads j).mono fun i mem => ?_⟩
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at mem ⊢
  exact mem.imp_right fun mem => ⟨j, mem⟩

theorem exists_readsOnly [Bits β] [Faithful β] {f : α → β} {Z : ℕ} (h : HasCirc f Z) :
    ∃ T : Finset (Idx α), T.card ≤ 2 * Z + len β ∧ ReadsOnly T f := by
  obtain ⟨n, size, S, circuit, outputs⟩ := h
  have gates : ∃ T : Finset (Idx α), T.card ≤ 2 * n ∧ ∀ w ∈ S, w ∈ inputs α ∨ ReadsOnly T w := by
    clear size outputs
    induction circuit with
    | start => exact ⟨∅, by simp, fun _ => .inl⟩
    | @gate n S a b op _ ha hb ih =>
      obtain ⟨T, small, reads⟩ := ih
      obtain ⟨T', sub, card, both⟩ := readsOnly_wires (T := T) (w := fun first => cond first a b)
        fun | true => reads a ha | false => reads b hb
      refine ⟨T', by simp at card; omega, fun w mem => ?_⟩
      rcases mem with rfl | mem
      · exact .inr fun x y same => congrArg₂ op (both true x y same) (both false x y same)
      · exact (reads w mem).imp_right (·.mono sub)
  obtain ⟨T, small, reads⟩ := gates
  obtain ⟨T', -, card, all⟩ := readsOnly_wires fun j => reads _ (outputs j)
  exact ⟨T', by rw [card_idx] at card; omega, fun x y same => Faithful.inj (funext fun j => all j x y same)⟩

/-- A circuit of size Z with n outputs reads the ciphertexts of at most 2Z + n plaintexts. -/
theorem exists_chosen_plaintexts {n Z : ℕ} {A : (Str n → Str n) × Str n → Str n} (h : HasCirc A Z) :
    ∃ X : Finset (Str n), X.card ≤ 2 * Z + n ∧ ∀ f g x, (∀ y ∈ X, f y = g y) → A (f, x) = A (g, x) := by
  obtain ⟨T, small, reads⟩ := exists_readsOnly h
  let plaintext : Idx ((Str n → Str n) × Str n) → Str n := Sum.elim (·.1) fun _ => 0
  refine ⟨T.image plaintext, Finset.card_image_le.trans (by simpa using small), fun f g x same => reads _ _ ?_⟩
  rintro (i | i) mem
  exacts [congrArg (bit i.2) (same i.1 (Finset.mem_image_of_mem plaintext mem)), rfl]

end ShallowCiphers
