import Choiceless.Game
/-!
A calculus for using a winning strategy. It takes the place of the formulas in the paper.

The strategy *matches* two sets if, whichever element of either set the first player names, the second player can
answer with an element of the other. The rules below build up such pairs of sets, and count the pebbles that are needed.
-/
namespace Choiceless
open HF Finset

variable {τ : Vocabulary}

/-- A winning strategy with at least five pebbles, on transitive sets that contain the atoms, 0 and 1. -/
structure WinningStrategy (𝔄 𝔄' : FinStructure τ) (D : Set (HF 𝔄.Elem)) (D' : Set (HF 𝔄'.Elem)) (k : ℕ)
    extends BackAndForth 𝔄 𝔄' D D' k where
  domain : IsDomain D
  domain' : IsDomain D'
  five_le : 5 ≤ k

/-- The pairs of objects that carry pebbles. -/
abbrev Pebbles (𝔄 𝔄' : FinStructure τ) := Finset (HF 𝔄.Elem × HF 𝔄'.Elem)

variable {𝔄 𝔄' : FinStructure τ} {D : Set (HF 𝔄.Elem)} {D' : Set (HF 𝔄'.Elem)} {k r s n : ℕ} {h h₁ : Pebbles 𝔄 𝔄'}
  {x : HF 𝔄.Elem} {x' : HF 𝔄'.Elem} {β β' γ γ' : Type}

abbrev Pebbled (h : Pebbles 𝔄 𝔄') (x : HF 𝔄.Elem) (x' : HF 𝔄'.Elem) : Prop := (x, x') ∈ h

namespace WinningStrategy
variable (G : WinningStrategy 𝔄 𝔄' D D' k)

/-- `h` is a position of the strategy, with `r` pebbles to spare. -/
def Spare (r : ℕ) (h : Pebbles 𝔄 𝔄') : Prop := G.Position h ∧ h.card + r ≤ k

/-- In any position that extends `h`, an element `b` of `X` can be answered by an element `b'` of `X'`, and conversely.
This takes at most `r` further pebbles, and leads to a position in which `Q` holds of `b` and `b'`. -/
def Matches (Q : Pebbles 𝔄 𝔄' → β → β' → Prop) (r : ℕ) (h : Pebbles 𝔄 𝔄') (X : Set β) (X' : Set β') : Prop :=
  ∀ s h₁, h ⊆ h₁ → G.Spare (s + r) h₁ →
    (∀ b ∈ X, ∃ b' ∈ X', ∃ h₂, h₁ ⊆ h₂ ∧ G.Spare s h₂ ∧ Q h₂ b b') ∧
    (∀ b' ∈ X', ∃ b ∈ X, ∃ h₂, h₁ ⊆ h₂ ∧ G.Spare s h₂ ∧ Q h₂ b b')

/-- In any position that extends `h` and has `r` pebbles to spare, the answer to `x` is `x'`. -/
abbrev Answers (r : ℕ) (h : Pebbles 𝔄 𝔄') (x : HF 𝔄.Elem) (x' : HF 𝔄'.Elem) : Prop := G.Matches Pebbled r h {x} {x'}

variable {G}

/-! ## One move -/

theorem Spare.mono (H : G.Spare r h) (le : s ≤ r := by omega) : G.Spare s h := ⟨H.1, by have := H.2; omega⟩

theorem Spare.iso (H : G.Spare r h) : IsPartialIso 𝔄 𝔄' D D' h := G.partialIso H.1

theorem spare_empty (le : r ≤ k) : G.Spare r ∅ := ⟨G.empty, by simpa using le⟩

/-- Pick up all pebbles but one pair. -/
theorem spare_single (pos : G.Position h) (hx : (x, x') ∈ h) (lt : r < k) : G.Spare r {(x, x')} :=
  ⟨G.restrict pos (singleton_subset_iff.2 hx), by rw [card_singleton]; omega⟩

theorem Spare.bijection (H : G.Spare (r + 1) h) : ∃ f, Set.BijOn f D D' ∧ ∀ x ∈ D, G.Spare r (insert (x, f x) h) :=
  (G.extend H.1 (by have := H.2; omega)).imp fun f hf =>
    ⟨hf.1, fun x hx => ⟨hf.2 x hx, by have := H.2; have := card_insert_le (x, f x) h; omega⟩⟩

/-- One pebble is enough for subsets of the two domains that every position respects. -/
theorem Matches.of_iff {Y Y'} (sub : Y ⊆ D) (sub' : Y' ⊆ D')
    (iff : ∀ h₁ x x', h ⊆ h₁ → G.Position h₁ → (x, x') ∈ h₁ → (x ∈ Y ↔ x' ∈ Y')) : G.Matches Pebbled 1 h Y Y' := by
  intro s h₁ ext spare
  obtain ⟨f, bij, next⟩ := spare.bijection
  have same (x) (hx : x ∈ D) := iff _ x (f x) (ext.trans (subset_insert _ _)) (next x hx).1 (mem_insert_self _ _)
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · exact ⟨f x, (same x (sub hx)).1 hx, _, subset_insert _ _, next x (sub hx), mem_insert_self _ _⟩
  · obtain ⟨x, hx, rfl⟩ := bij.surjOn (sub' hx')
    exact ⟨x, (same x hx).2 hx', _, subset_insert _ _, next x hx, mem_insert_self _ _⟩

/-! ## Rules for matching sets -/

namespace Matches

variable {Q : Pebbles 𝔄 𝔄' → β → β' → Prop} {X Y : Set β} {X' Y' : Set β'}

theorem mono (H : G.Matches Q r h X X') (le : r ≤ s := by omega) : G.Matches Q s h X X' :=
  fun t h₁ ext spare => H t h₁ ext spare.mono

theorem later (H : G.Matches Q r h X X') (sub : h ⊆ h₁) : G.Matches Q r h₁ X X' :=
  fun s h₂ ext => H s h₂ (sub.trans ext)

theorem empty : G.Matches Q r h ∅ ∅ := fun _ _ _ _ => ⟨fun _ => False.elim, fun _ => False.elim⟩

theorem single {b b'} (H : ∀ h₁, h ⊆ h₁ → Q h₁ b b') : G.Matches Q 0 h {b} {b'} := fun _ h₁ ext spare =>
  ⟨fun _ e => ⟨b', rfl, h₁, subset_rfl, spare, e ▸ H h₁ ext⟩, fun _ e => ⟨b, rfl, h₁, subset_rfl, spare, e ▸ H h₁ ext⟩⟩

theorem iUnion {ι : Sort*} {X : ι → Set β} {X' : ι → Set β'} (H : ∀ i, G.Matches Q r h (X i) (X' i)) :
    G.Matches Q r h (⋃ i, X i) (⋃ i, X' i) := fun s h₁ ext spare => by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩ <;> obtain ⟨i, hb⟩ := Set.mem_iUnion.1 hb
  · exact ((H i s h₁ ext spare).1 b hb).imp fun _ => And.imp_left fun h => Set.mem_iUnion.2 ⟨i, h⟩
  · exact ((H i s h₁ ext spare).2 b hb).imp fun _ => And.imp_left fun h => Set.mem_iUnion.2 ⟨i, h⟩

theorem union (HX : G.Matches Q r h X X') (HY : G.Matches Q r h Y Y') : G.Matches Q r h (X ∪ Y) (X' ∪ Y') := by
  rw [Set.union_eq_iUnion, Set.union_eq_iUnion]
  exact iUnion (Bool.forall_bool.2 ⟨HY, HX⟩)

/-- First an element of `Z` or `Z'` is named, and then an element of a set that depends on it. -/
theorem bind {Q₁ : Pebbles 𝔄 𝔄' → γ → γ' → Prop} {Z Z'} {X : γ → Set β} {X' : γ' → Set β'} (H : G.Matches Q₁ r h Z Z')
    (next : ∀ c ∈ Z, ∀ c' h₁, h ⊆ h₁ → G.Position h₁ → Q₁ h₁ c c' → G.Matches Q s h₁ (X c) (X' c')) :
    G.Matches Q (r + s) h (⋃ c ∈ Z, X c) (⋃ c' ∈ Z', X' c') := fun t h₁ ext spare => by
  obtain ⟨forth, back⟩ := H (t + s) h₁ ext spare.mono
  refine ⟨fun b hb => ?_, fun b' hb' => ?_⟩
  · obtain ⟨c, hc, hb⟩ := Set.mem_iUnion₂.1 hb
    obtain ⟨c', hc', h₂, ext₂, spare₂, q⟩ := forth c hc
    obtain ⟨b', hb', h₃, ext₃, rest⟩ := (next c hc c' h₂ (ext.trans ext₂) spare₂.1 q t h₂ subset_rfl spare₂).1 b hb
    exact ⟨b', Set.mem_iUnion₂.2 ⟨c', hc', hb'⟩, h₃, ext₂.trans ext₃, rest⟩
  · obtain ⟨c', hc', hb'⟩ := Set.mem_iUnion₂.1 hb'
    obtain ⟨c, hc, h₂, ext₂, spare₂, q⟩ := back c' hc'
    obtain ⟨b, hb, h₃, ext₃, rest⟩ := (next c hc c' h₂ (ext.trans ext₂) spare₂.1 q t h₂ subset_rfl spare₂).2 b' hb'
    exact ⟨b, Set.mem_iUnion₂.2 ⟨c, hc, hb⟩, h₃, ext₂.trans ext₃, rest⟩

/-- Quantifiers over matching sets preserve truth. This is the step of Lemma 8.4. -/
theorem exists_iff (H : G.Matches Q r h X X') (spare : G.Spare (s + r) h) {φ : β → Prop} {φ' : β' → Prop}
    (iff : ∀ b b' h₁, h ⊆ h₁ → G.Spare s h₁ → Q h₁ b b' → (φ b ↔ φ' b')) : (∃ b ∈ X, φ b) ↔ ∃ b' ∈ X', φ' b' := by
  obtain ⟨forth, back⟩ := H s h subset_rfl spare
  constructor <;> rintro ⟨b, hb, holds⟩
  · exact (forth b hb).imp fun _ => And.imp_right fun ⟨h₁, ext, spare, q⟩ => (iff _ _ h₁ ext spare q).1 holds
  · exact (back b hb).imp fun _ => And.imp_right fun ⟨h₁, ext, spare, q⟩ => (iff _ _ h₁ ext spare q).2 holds

/-- Subsets that every position respects still match. -/
theorem subset (H : G.Matches Q r h X X') (sub : Y ⊆ X) (sub' : Y' ⊆ X')
    (iff : ∀ b b' h₁, G.Position h₁ → Q h₁ b b' → (b ∈ Y ↔ b' ∈ Y')) : G.Matches Q r h Y Y' := fun s h₁ ext spare => by
  refine ⟨fun b hb => ?_, fun b' hb' => ?_⟩
  · obtain ⟨b', -, h₂, ext₂, spare₂, q⟩ := (H s h₁ ext spare).1 b (sub hb)
    exact ⟨b', (iff b b' h₂ spare₂.1 q).1 hb, h₂, ext₂, spare₂, q⟩
  · obtain ⟨b, -, h₂, ext₂, spare₂, q⟩ := (H s h₁ ext spare).2 b' (sub' hb')
    exact ⟨b, (iff b b' h₂ spare₂.1 q).2 hb', h₂, ext₂, spare₂, q⟩

end Matches

theorem Answers.of_mem (hx : (x, x') ∈ h) : G.Answers 0 h x x' := .single fun _ ext => ext hx

variable {Q : Pebbles 𝔄 𝔄' → β → β' → Prop} {X : Set β} {X' : Set β'}

/-- An object whose answer is known can be given a pebble. -/
theorem Answers.pebble (H : G.Answers r h x x')
    (next : ∀ h₁, h ⊆ h₁ → G.Position h₁ → (x, x') ∈ h₁ → G.Matches Q s h₁ X X') : G.Matches Q (r + s) h X X' := by
  intro t h₁ ext spare
  obtain ⟨_, rfl, h₂, ext₂, spare₂, hx⟩ := (H (t + s) h₁ ext spare.mono).1 x rfl
  refine (next h₂ (ext.trans ext₂) spare₂.1 hx t h₂ subset_rfl spare₂).imp ?_ ?_ <;>
    exact fun H b hb => (H b hb).imp fun _ => And.imp_right (Exists.imp fun _ => And.imp_left ext₂.trans)

theorem Answers.pebble_all {r : Fin n → ℕ} {x : Fin n → HF 𝔄.Elem} {x' : Fin n → HF 𝔄'.Elem}
    (H : ∀ i, G.Answers (r i) h (x i) (x' i))
    (next : ∀ h₁, h ⊆ h₁ → (∀ i, (x i, x' i) ∈ h₁) → G.Matches Q s h₁ X X') : G.Matches Q (∑ i, r i + s) h X X' := by
  induction n generalizing h with
  | zero => exact (next h subset_rfl fun i => i.elim0).mono
  | succ n ih =>
    rw [Fin.sum_univ_succ, add_assoc]
    exact (H 0).pebble fun h₁ ext _ hx => ih (fun i => (H i.succ).later ext) fun h₂ ext₂ rest =>
      next h₂ (ext.trans ext₂) (Fin.forall_fin_succ.2 ⟨ext₂ hx, rest⟩)

/-! ## Matching sets of objects -/

namespace Matches

variable {Y : Set (HF 𝔄.Elem)} {Y' : Set (HF 𝔄'.Elem)}

theorem atoms : G.Matches Pebbled 1 h (Set.range atom) (Set.range atom) :=
  of_iff (Set.range_subset_iff.2 G.domain.atom) (Set.range_subset_iff.2 G.domain'.atom) fun _ _ _ _ pos hx => by
    simpa [HF.IsAtom, eq_comm] using (G.partialIso pos).atom hx

theorem elems (hx : (x, x') ∈ h) : G.Matches Pebbled 1 h x.elems x'.elems := fun s h₁ ext spare =>
  have inside := spare.iso.domain (ext hx)
  of_iff (G.domain.transitive x inside.1) (G.domain'.transitive x' inside.2)
    (fun _ _ _ ext pos hy => (G.partialIso pos).mem hy (ext hx)) s h₁ ext spare

theorem mem_iff (H : G.Matches Pebbled r h Y Y') (spare : G.Spare r h) (hx : (x, x') ∈ h) : x ∈ Y ↔ x' ∈ Y' := by
  simpa using H.exists_iff (s := 0) (φ := (· = x)) (φ' := (· = x')) spare.mono fun _ _ _ ext spare hy =>
    spare.iso.eq hy (ext hx)

theorem inside (H : G.Matches Pebbled r h Y Y') (spare : G.Spare r h) : Y ⊆ D ∧ Y' ⊆ D' := by
  obtain ⟨forth, back⟩ := H 0 h subset_rfl spare.mono
  exact ⟨fun x hx => let ⟨_, _, _, _, spare, q⟩ := forth x hx; (spare.iso.domain q).1,
    fun x hx => let ⟨_, _, _, _, spare, q⟩ := back x hx; (spare.iso.domain q).2⟩

/-- The bijection of the next round maps matching sets onto each other. -/
theorem image_eq (H : G.Matches Pebbled r h Y Y') (spare : G.Spare r h) {f} (bij : Set.BijOn f D D')
    (next : ∀ x ∈ D, G.Spare r (insert (x, f x) h)) : f '' Y = Y' := by
  have same (x) (hx : x ∈ D) := (H.later (subset_insert _ _)).mem_iff (next x hx) (mem_insert_self _ _)
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx => (same x ((H.inside spare).1 hx)).1 hx) fun x' hx' => ?_
  obtain ⟨x, hx, rfl⟩ := bij.surjOn ((H.inside spare).2 hx')
  exact ⟨x, (same x hx).2 hx', rfl⟩

/-- **Counting.** Matching sets have the same size. -/
theorem ncard_eq (H : G.Matches Pebbled r h Y Y') (spare : G.Spare (r + 1) h) : Y.ncard = Y'.ncard := by
  obtain ⟨f, bij, next⟩ := spare.bijection
  rw [← H.image_eq spare.mono bij next, (bij.injOn.mono (H.inside spare.mono).1).ncard_image]

/-- **Extensionality.** If the elements of two sets match and the first lies in `D`, then its answer is the second,
which therefore lies in `D'`. This is why a bound is needed on only one of the two runs. -/
theorem answers (H : G.Matches Pebbled r h x.elems x'.elems) (hx : x ∈ D) (isSet : ¬x.IsAtom) (isSet' : ¬x'.IsAtom) :
    G.Answers (r + 3) h x x' := fun s h₁ ext spare => by
  obtain ⟨f, -, next⟩ := (spare.mono : G.Spare (s + r + 2 + 1) h₁).bijection
  have spare₂ := next x hx
  obtain ⟨f', bij, next'⟩ := spare₂.bijection
  have same := ((elems (mem_insert_self _ _)).image_eq spare₂.mono bij fun y hy => (next' y hy).mono).symm.trans
    ((H.later (ext.trans (subset_insert _ _))).image_eq spare₂.mono bij fun y hy => (next' y hy).mono)
  obtain rfl : f x = x' := set_ext (mt (spare₂.iso.atom (mem_insert_self _ _)).2 isSet) isSet' (Set.ext_iff.1 same)
  constructor <;> rintro _ rfl <;> exact ⟨_, rfl, _, subset_insert _ _, spare₂.mono, mem_insert_self _ _⟩

/-- Sets that match from the start of the game match with a single pebble, since the others can be picked up. -/
theorem one_pebble (H : G.Matches Pebbled r ∅ Y Y') (lt : r < k) : G.Matches Pebbled 1 h Y Y' :=
  have inside := H.inside (spare_empty lt.le)
  of_iff inside.1 inside.2 fun _ _ _ _ pos hx =>
    (H.later (empty_subset _)).mem_iff (spare_single pos hx lt) (mem_singleton_self _)

end Matches
end WinningStrategy
end Choiceless
