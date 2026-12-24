import QuantumSponge.Circuit.Compression
import QuantumSponge.Circuit.Entries
import QuantumSponge.Circuit.Paths

/-! # An inner part, or an entry of the database, as a slot

Once its possible contents are numbered, each of the two compression operators is that of a slot. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Matrix Shared.Quantum IdealOracle
variable {b c n : ℕ}

/-- The slot is empty for 0, and otherwise holds the `n`-th content. -/
def slotOf (b n : ℕ) : Slot b := (decide (¬n = 0), bin b (n - 1))

def slotNumber (s : Slot b) : ℕ := if s.1 = true then num s.2 + 1 else 0

theorem slotNumber_slotOf (le : n ≤ 2 ^ b) : slotNumber (slotOf b n) = n := by
  cases n with
  | zero => rfl
  | succ n => simp [slotNumber, slotOf, num_bin (n := n) le]

/-- An exchange of `o` with the uniform superposition of `n` numbered states is the compression of a slot. -/
theorem Exchanges.slot {K : Type} [Fintype K] [DecidableEq K] {U : Op K} {o k : K} {s : Finset K} (hU : Exchanges U o s)
    (some : s.Nonempty) (size : #s = n) (fits : n ≤ 2 ^ b)
    (number : K → ℕ) (empty : number o = 0) (range : ∀ k ∈ s, number k ≠ 0 ∧ number k ≤ n)
    (inj : Set.InjOn number s) (hk : k ∈ insert o s) {F : K → K → ℂ} {G : Slot b → Slot b → ℂ}
    (same : ∀ j ∈ insert o s, ∀ k ∈ insert o s, F j k = G (slotOf b (number j)) (slotOf b (number k))) :
    QuantumSponge.through U F k = QuantumSponge.through (compressSlot b n) G (slotOf b (number k)) := by
  have le (k) (hk : k ∈ insert o s) : number k ≤ 2 ^ b :=
    (mem_insert.1 hk).elim (fun eq => by simp [eq, empty]) fun h => (range k h).2.trans fits
  have distinct : Set.InjOn (fun k => slotOf b (number k)) (insert o s : Finset K) := fun j hj k hk eq => by
    apply_fun slotNumber at eq
    rw [slotNumber_slotOf (le j hj), slotNumber_slotOf (le k hk)] at eq
    rcases mem_insert.1 hj with hj | hj <;> rcases mem_insert.1 hk with hk | hk
    exacts [hj.trans hk.symm, ((range k hk).1 (by rw [← eq, hj, empty])).elim, ((range j hj).1 (by rw [eq, hk, empty])).elim,
      inj hj hk eq]
  have image : s.image (fun k => slotOf b (number k)) = filled b n := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun k hk => ?_) ?_
    · obtain ⟨pos, le⟩ := range k hk
      exact mem_filled.2 ⟨decide_eq_true pos, (num_bin (by omega)).trans_lt (by omega)⟩
    · rw [card_filled, card_below fits, card_image_of_injOn (distinct.mono (coe_subset.2 (subset_insert o s))), size]
  refine hU.through (fun k => slotOf b (number k)) ?_ distinct hk same
  rw [image, show slotOf b (number o) = (false, 0) by simp [empty, slotOf, bin_zero_word]]
  exact exchanges_compressSlot (size ▸ some.card_pos.ne')

/-- The cell of an inner part is a slot with 2^c possible contents. -/
theorem through_compression (le : c ≤ b) {F : Option (Word c) → Option (Word c) → ℂ} {G : Slot b → Slot b → ℂ} (g : Option (Word c))
    (same : ∀ j k, F j k = G (slotOf b (optionCode j)) (slotOf b (optionCode k))) :
    through (compression (Word c)) F g = through (compressSlot b (2 ^ c)) G (slotOf b (optionCode g)) := by
  have size : #((univ : Finset (Word c)).image some) = Fintype.card (Word c) := card_image_of_injective _ (Option.some_injective _)
  have exchanges : Exchanges (compression (Word c)) none (univ.image some) := by
    rw [compression, show uniformCell (Word c) = uniformOver (univ.image some) from funext fun g => by
      rw [uniformOver, size]; cases g <;> simp [uniformKet]]
    exact exchanges_reflection (by simp)
  exact exchanges.slot ⟨some 0, by simp⟩ (size.trans (by simp)) (Nat.pow_le_pow_right (by omega) le) optionCode rfl
    (fun k hk => ⟨by obtain ⟨_, -, rfl⟩ := mem_image.1 hk; exact Nat.succ_ne_zero _, optionCode_le k⟩) (fun _ _ _ _ => optionCode_inj.1)
    (by cases g <;> simp) fun j _ k _ => same j k

/-- The random permutation of the strings of `b` bits. -/
abbrev perm (b : ℕ) := permutation (Word b)

variable (z : Bool × Word b) {U : Finset (Entry b)}

/-- The number of the answer at `z` among those that the rest of the database allows. -/
def entryNumber (U : Finset (Entry b)) : ℕ :=
  ((perm b).lookup z U).elim 0 fun a => freeBelow (side !z.1) ((perm b).forget z U) (num a) + 1

/-- The answer with the number `n`, given the rest `J`. -/
def answerOf (J : Finset (Entry b)) (n : ℕ) : Word b := bin b (if n = 0 then 0 else nthFree (side !z.1) J (n - 1))

theorem entryNumber_spec (db : (perm b).IsDatabase U) : entryNumber z U ≤ 2 ^ b - #((perm b).forget z U) ∧
    answerOf z ((perm b).forget z U) (entryNumber z U) = ((perm b).lookup z U).elim 0 id := by
  unfold entryNumber
  cases h : (perm b).lookup z U with
  | none => exact ⟨Nat.zero_le _, bin_zero_word⟩
  | some a =>
    have inj := side_injOn (db.mono (forget_subset (perm b) z U)) !z.1
    have free (k) (hk : k ∈ (perm b).forget z U) : side (!z.1) k ≠ num a := fun eq =>
      (db.mem_forget.1 hk).2 a (side_injOn db _ (db.mem_forget.1 hk).1 (entry_mem_of_lookup h) (eq.trans (eq_entry_iff.1 rfl).2.symm))
    refine ⟨((freeBelow_lt_iff inj free).2 (num_lt a)).trans_eq ?_, by simp [answerOf, nthFree_freeBelow inj free]⟩
    rw [freeBelow, filter_true_of_mem fun k _ => show side (!z.1) k < 2 ^ b from num_lt _]

/-- The entry at `z` is a slot with N − |J| possible contents, where `J` is the rest of the database. -/
theorem through_compress (db : (perm b).IsDatabase U) {F : Finset (Entry b) → Finset (Entry b) → ℂ} {G : Slot b → Slot b → ℂ}
    (same : ∀ J I, (perm b).forget z J = (perm b).forget z U →
      (perm b).forget z I = (perm b).forget z U → F J I = G (slotOf b (entryNumber z J)) (slotOf b (entryNumber z I))) :
    through ((perm b).compress z) F U =
      through (compressSlot b (2 ^ b - #((perm b).forget z U))) G (slotOf b (entryNumber z U)) := by
  have rest := db.mono (forget_subset (perm b) z U)
  have new := db.not_defined_forget (z := z)
  have nonempty := extensions_forget_nonempty.2 ⟨rest, new⟩
  have base {I} (h : I ∈ insert ((perm b).forget z U) (extensions ((perm b).forget z) ((perm b).forget z U))) :=
    (mem_insert.1 h).elim (fun eq => (congrArg _ eq).trans (forget_forget _ z U)) fun h => (mem_extensions.1 h).1
  have shape {I} (h : I ∈ extensions ((perm b).forget z) ((perm b).forget z U)) :
      (entryNumber z I ≠ 0 ∧ entryNumber z I ≤ 2 ^ b - #((perm b).forget z U)) ∧
      insert ((perm b).entry z (answerOf z ((perm b).forget z U) (entryNumber z I))) ((perm b).forget z U) = I := by
    obtain ⟨eq, ne⟩ := mem_extensions.1 h
    obtain ⟨hI, a, ha⟩ := forget_ne_iff.1 (eq.trans_ne ne.symm)
    obtain ⟨le, answer⟩ := entryNumber_spec z hI
    rw [← eq, answer]
    exact ⟨⟨by simp [entryNumber, hI.lookup_eq_some.2 ha], le⟩, by rw [hI.lookup_eq_some.2 ha]; exact hI.insert_forget ha⟩
  refine (exchanges_compressAlong (forget_forget _ z) nonempty).slot nonempty ?_ (Nat.sub_le _ _) (entryNumber z)
    (by rw [entryNumber, lookup_eq_none.2 new]; rfl) (fun _ h => (shape h).1) (fun _ hJ _ hI eq => by rw [← (shape hJ).2, eq, (shape hI).2])
    (mem_insert.2 (or_iff_not_imp_left.2 fun ne => mem_extensions.2 ⟨rfl, ne⟩)) fun J hJ I hI => same J I (base hJ) (base hI)
  rw [card_extensions_forget new]
  exact Nat.eq_sub_of_add_eq ((card_answers_permutation rest new).trans (by simp))

end QuantumSponge.Circuit
