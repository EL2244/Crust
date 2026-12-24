import ThreeXors.Compression.NoiseSystem.AllocationOfCodes

/-! # The signature is small and has enough names

The signature has a constant number of sources for each chunk, so it is small (`small_codes`, Lemma 27.17(a)). If it has
enough regions, then the injective maps for the generator family in Construction 27.16 exist
(`Sig.exists_generator_namings`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {C : Codes} {b : ℕ}

/-- The index sets of the quadratic generator can be named by strings of `m` chunks of `w` bits, if they have at most
2^(wm) elements and there are enough regions for the names of the components. -/
theorem Quad.exists_namings_of_card_le {Nd J V Jx : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] {w m : ℕ}
    (hw : 0 < w) (chunk : Fintype.card C.Chunk = 2 ^ w) (lit : Fintype.card (Lit Nd (template C b)) ≤ 2 ^ (w * m))
    (hJ : Fintype.card J ≤ 2 ^ (w * m)) (hV : Fintype.card V ≤ 2 ^ (w * m)) (hJx : Fintype.card Jx ≤ 2 ^ (w * m))
    (long : 2 ^ b * (20 * m + 8) + 55 * m + 45 ≤ Fintype.card C.Area) :
    ∃ Φ : Frame Nd J V Jx C b, Φ.m = m ∧ Φ.len = 2 ^ b * (20 * m + 8) + 55 * m + 45 := by
  have word {α : Type} [Fintype α] {l : ℕ} (h : Fintype.card α ≤ 2 ^ (w * l)) : Naming α C.Chunk l :=
    (Naming.nonempty_of_card_le (by rwa [chunk, ← pow_mul])).some
  obtain ⟨tag⟩ : Nonempty (Bool ↪ C.Chunk) :=
    Function.Embedding.nonempty_of_card_le (chunk ▸ Fintype.card_bool.trans_le (Nat.le_self_pow hw.ne' 2))
  obtain ⟨bits⟩ : Nonempty ((Fin (7 * m + 2) → C.Chunk) ↪ (Fin (w * (7 * m + 2)) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simp [chunk, pow_mul])
  have short : Fintype.card (Fin (w * (7 * m + 2)) → Option Bool) ≤ 2 ^ (w * (14 * m + 4)) := by
    rw [show w * (14 * m + 4) = 2 * (w * (7 * m + 2)) by ring, pow_mul]
    simpa using Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) _
  exact ⟨{
    k := _, m := m, m' := 14 * m + 4, M := w * (7 * m + 2), area := Fintype.equivFin _, area₀ := Classical.arbitrary _
    tag := tag, wordLit := word lit, wordJ := word hJ, wordV := word hV, wordJx := word hJx
    bits := bits.trans ⟨fun x => ⟨List.ofFn x, List.length_ofFn.le⟩,
      fun _ _ e => List.ofFn_injective (congrArg Subtype.val e)⟩
    wordBits := (word short).comap (Naming.entries Bool _)
    long := by omega }, rfl, by simp only [Frame.len]; omega⟩

end Pke.IndependentFactors

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Sig

open Pke.Keys Noise Shift Quad Fintype

/-- The constant of Lemma 27.17(a). It bounds the number of parts, and the number of sources of each kind divided by the
number of chunks. -/
noncomputable def c₀ (b : ℕ) : ℕ := 2 * card (Holder b) * card (Slot b) + card (Cell b)

/-- The length of the names of the components of the quadratic generator, for the height `b`, if the basic index sets
have names of length `m`. -/
def frameLen (b m : ℕ) : ℕ := 2 ^ b * (20 * m + 8) + 55 * m + 45

variable {b k h : ℕ} [NeZero k]

theorem card_slot (b : ℕ) : card (Slot b) = 4 * b + 28 := by
  have : card Use = 6 := by
    have u : (Finset.univ : Finset Use) = {.item, .gate, .input, .join, .even, .odd} :=
      Finset.ext fun z => by cases z <;> simp
    rw [← Finset.card_univ, u]
    simp [Finset.card_insert_of_notMem]
  simp only [card_sum, card_prod, card_option, card_fin, this]
  omega

/-- A bound on the number of the sources of one kind, if each copy of the template has the sources `α`. -/
theorem card_copies_prod_le {α : Type} [Fintype α] (le : card α ≤ card (Slot b)) :
    card (TemplateCopy b h × α) ≤ c₀ b * 2 ^ h := by
  have := Nat.two_pow_pos h
  calc _ = card (Holder b) * (2 ^ h + 1) * card α := by rw [card_prod, card_prod _ (Option _), card_option, card_fin]
    _ ≤ card (Holder b) * (2 * 2 ^ h) * card (Slot b) := by gcongr; omega
    _ = 2 * card (Holder b) * card (Slot b) * 2 ^ h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

/-- A bound on the number of region codes. -/
theorem card_region_le : card (codes b k h).Region ≤ c₀ b * 2 ^ h := card_copies_prod_le le_rfl

/-- A bound on the number of bipartitions. -/
theorem card_plain_le : card (codes b k h).Plain ≤ c₀ b * 2 ^ h :=
  card_copies_prod_le (by rw [card_slot, card_fin]; omega)

/-- A bound on the number of partitions. -/
theorem card_part_le : card (codes b k h).Part ≤ c₀ b * 2 ^ h :=
  card_copies_prod_le (le_trans (show _ ≤ 28 by decide) (by rw [card_slot]; omega))

/-- A bound on the number of parts. -/
theorem card_cell_le : card (codes b k h).Cell ≤ c₀ b := Nat.le_add_left ..

/-- The number of regions. -/
theorem card_area : card (codes b k h).Area = k := card_fin _

theorem card_chunk : card (codes b k h).Chunk = 2 ^ h := card_fin _

/-- The number of names, which have one chunk for each region. -/
theorem card_names : Nat.card ((codes b k h).Area → (codes b k h).Chunk) = 2 ^ (h * k) := by
  simp [pow_mul]

/-- **Lemma 27.17(a).** The signature is (m, u)-small. -/
theorem small_codes {m u : ℕ} (hk : k ≤ m) (hm : c₀ b < m) (hh : h ≤ u) (hu : c₀ b * 2 ^ h ≤ 2 ^ u) :
    (codes b k h).Small m 1 u :=
  ⟨card_area.trans_le hk, card_cell_le.trans_lt hm, card_region_le.trans hu,
    card_chunk.trans_le (Nat.pow_le_pow_right two_pos hh), card_part_le.trans hu,
    (card_plain_le.trans hu).trans_eq (by rw [one_mul])⟩

/-- The injective maps for the generator family exist in this signature, with basic names of `m` chunks. The bound
`15 ≤ m` leaves room for the literals of the template. -/
theorem exists_generator_namings {Nd J V Jx : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] {m : ℕ}
    (hm : 15 ≤ m) (hNd : card Nd ≤ 2 ^ (3 * h)) (hJ : card J ≤ 2 ^ (m * h)) (hV : card V ≤ 2 ^ (m * h))
    (hJx : card Jx ≤ 2 ^ (m * h)) (long : frameLen b m ≤ k) (few : k ≤ 2 ^ h) :
    ∃ Φ : Quad.Frame Nd J V Jx (codes b k h) b, Φ.k = k ∧ Φ.m = m ∧ Φ.m' = 14 * m + 4 ∧ Φ.len = frameLen b m := by
  have pow {i j : ℕ} (e : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos e
  have slots : 4 * b + 28 ≤ k := by
    have := Nat.mul_le_mul (Nat.lt_two_pow_self (n := b)) (show 8 ≤ 20 * m + 8 by omega)
    unfold frameLen at long
    omega
  have pos : 0 < h := Nat.pos_of_ne_zero fun e => by simp [e] at few; omega
  have three := pow (show h ≤ 3 * h by omega)
  -- The template is small, so its literals can be named by 15 chunks.
  have small : (template (codes b k h) b).Small (2 ^ (3 * h)) 1 (3 * h) :=
    ⟨(card_fin _).trans_le (by omega), (show card (Option (Fin 3)) < 5 by decide).trans_le (by omega),
      (card_slot b).trans_le (by omega),
      (card_fin _).trans_le three, (show card Use ≤ 6 by decide).trans (by omega),
      (card_fin _).trans_le (by rw [one_mul]; omega)⟩
  have lits := (Nat.le_succ _).trans (card_lit_lt small hNd le_rfl (by omega))
  -- So all four basic index sets have names of `m` chunks.
  obtain ⟨Φ, hΦ, len⟩ := Quad.exists_namings_of_card_le (C := codes b k h) pos card_chunk
    (lits.trans (pow (by nlinarith))) (mul_comm m h ▸ hJ) (mul_comm m h ▸ hV) (mul_comm m h ▸ hJx)
    (long.trans_eq card_area.symm)
  refine ⟨Φ, ((card_fin _).symm.trans (card_congr Φ.area).symm).trans card_area, hΦ, ?_, len⟩
  rw [Quad.Frame.len, hΦ] at len
  omega

end Pke.IndependentFactors.Sig
