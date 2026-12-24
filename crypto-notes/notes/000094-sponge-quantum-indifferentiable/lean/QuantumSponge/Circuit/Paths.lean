import QuantumSponge.Circuit.Ranks
import QuantumSponge.Definitions.Model
import Shared.Complexity.Bits.Binary

/-! # The tree of the registers that are not blank

Paths are ordered by length and then lexicographically. This is the order of their parents, with ties broken by the last block.
So a record needs only its last block and the row of its parent. (The paper uses depth-first order and stores the depth.) -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {r b c : ℕ}

abbrev Path (r : ℕ) : Type := List (Word r)

/-- An optional word as a number, which is 0 for none. -/
def optionCode (g : Option (Word c)) : ℕ := g.elim 0 (num · + 1)

theorem optionCode_le (g : Option (Word c)) : optionCode g ≤ 2 ^ c := by cases g; exacts [Nat.zero_le _, num_lt _]

theorem optionCode_inj {g g' : Option (Word c)} : optionCode g = optionCode g' ↔ g = g' := by
  cases g <;> cases g' <;> simp [optionCode, num_injective.eq_iff]

/-- The last block. -/
def digit (p : Path r) : ℕ := optionCode p.getLast?

def pathKey (p : Path r) : ℕ := p.foldl (fun n m => n * (2 ^ r + 1) + (num m + 1)) 0

variable {p q k : Path r}

@[simp] theorem digit_nil : digit ([] : Path r) = 0 := rfl

@[simp] theorem digit_snoc (p : Path r) (m : Word r) : digit (p ++ [m]) = num m + 1 := by simp [digit, optionCode]

theorem digit_eq_zero : digit p = 0 ↔ p = [] := by rcases p.eq_nil_or_concat' with rfl | ⟨q, m, rfl⟩ <;> simp

theorem path_ext : p.dropLast = q.dropLast ∧ digit p = digit q ↔ p = q := by
  rcases p.eq_nil_or_concat' with rfl | ⟨p, m, rfl⟩ <;> rcases q.eq_nil_or_concat' with rfl | ⟨q, n, rfl⟩ <;> simp [num_injective.eq_iff]

theorem pathKey_eq (p : Path r) : pathKey p = pathKey p.dropLast * (2 ^ r + 1) + digit p := by
  rcases p.eq_nil_or_concat' with rfl | ⟨q, m, rfl⟩ <;> simp [pathKey]

theorem pathKey_lt_iff : pathKey p < pathKey q ↔
    pathKey p.dropLast < pathKey q.dropLast ∨ ¬pathKey q.dropLast < pathKey p.dropLast ∧ digit p < digit q := by
  have hp : digit p ≤ 2 ^ r := optionCode_le _
  have hq : digit q ≤ 2 ^ r := optionCode_le _
  rw [pathKey_eq p, pathKey_eq q]
  rcases lt_trichotomy (pathKey p.dropLast) (pathKey q.dropLast) with h | h | h
  · have := Nat.mul_le_mul_right (2 ^ r + 1) h; rw [Nat.succ_mul] at this; omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right (2 ^ r + 1) h; rw [Nat.succ_mul] at this; omega

theorem pathKey_dropLast_lt (h : p ≠ []) : pathKey p.dropLast < pathKey p := by
  have := Nat.le_mul_of_pos_right (m := 2 ^ r + 1) (pathKey p.dropLast) (Nat.succ_pos _)
  have := mt digit_eq_zero.1 h
  rw [pathKey_eq p]
  omega

theorem pathKey_injective : (pathKey (r := r)).Injective := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun q eq => by_contra fun ne => Nat.not_lt_zero _ ((pathKey_dropLast_lt (Ne.symm ne)).trans_eq eq.symm)
  | append_singleton p m ih =>
    intro q eq
    have less := pathKey_lt_iff (p := p ++ [m]) (q := q)
    have more := pathKey_lt_iff (p := q) (q := p ++ [m])
    rw [← path_ext]
    rw [List.dropLast_concat] at less more ⊢
    exact ⟨ih (by omega), by omega⟩

theorem prefix_dropLast (h : k <+: p) (ne : k ≠ p) : k <+: p.dropLast := by
  rcases p.eq_nil_or_concat' with rfl | ⟨q, m, rfl⟩
  · exact h
  · rw [List.dropLast_concat]; exact (List.prefix_concat_iff.1 h).resolve_left ne

theorem pathKey_le_of_prefix : k <+: p → pathKey k ≤ pathKey p := by
  induction p using List.reverseRecOn with
  | nil => exact fun h => (congrArg pathKey (List.prefix_nil.1 h)).le
  | append_singleton p m ih =>
    have := pathKey_dropLast_lt (p := p ++ [m]) (by simp)
    rw [List.dropLast_concat] at this
    exact fun h => (List.prefix_concat_iff.1 h).elim (fun h => (congrArg pathKey h).le) fun h => (ih h).trans this.le

/-- Among the prefixes of a path, the row of each is its length. -/
theorem rank_prefix {T : Finset (Path r)} (hT : ∀ k, k ∈ T ↔ k <+: p) (hk : k <+: p) : rank pathKey T k = k.length := by
  have mem {j} : j ∈ T.filter (pathKey · < pathKey k) ↔ j <+: p ∧ j.length < k.length := by
    rw [mem_filter, hT]
    refine and_congr_right fun hj => ⟨fun lt => not_le.1 fun le => ?_, fun lt => ?_⟩
    · exact absurd (pathKey_le_of_prefix (List.prefix_of_prefix_length_le hk hj le)) (not_le.2 lt)
    · exact lt_of_le_of_ne (pathKey_le_of_prefix (List.prefix_of_prefix_length_le hj hk lt.le))
        fun eq => lt.ne (congrArg List.length (pathKey_injective eq))
  refine (card_bij (t := range k.length) (fun j _ => j.length) (fun _ h => mem_range.2 (mem.1 h).2) (fun _ h _ h' eq => ?_)
    fun n hn => ?_).trans (card_range _)
  · exact (List.prefix_of_prefix_length_le (mem.1 h).1 (mem.1 h').1 eq.le).eq_of_length eq
  · have length := List.length_take_of_le (mem_range.1 hn).le
    exact ⟨k.take n, mem.2 ⟨(List.take_prefix _ _).trans hk, length.trans_lt (mem_range.1 hn)⟩, length⟩

/-! ## The tree T(ω) -/

/-- The two registers of each path. -/
abbrev Cells (r b c : ℕ) : Type := Path r → Word b × Option (Word c)

/-- The root, and the prefixes of the paths whose registers are not blank. -/
def Live (ω : Cells r b c) (p : Path r) : Prop := p = [] ∨ ∃ q, p <+: q ∧ ω q ≠ (0, none)

open Classical in
def tree (ω : Cells r b c) : Finset (Path r) := if h : {p | Live ω p}.Finite then h.toFinset else ∅

variable {ω ω' : Cells r b c}

theorem mem_tree {T : Finset (Path r)} (h : ∀ p, Live ω p → p ∈ T) : p ∈ tree ω ↔ Live ω p := by
  have finite : {p | Live ω p}.Finite := T.finite_toSet.subset h
  simp [tree, finite]

theorem live_of_ne (h : ω p ≠ (0, none)) : Live ω p := .inr ⟨p, List.prefix_refl p, h⟩

theorem live_of_label {v : Word c} (h : (ω p).2 = some v) : Live ω p := live_of_ne fun eq => by simp [eq] at h

theorem Live.prefix (h : Live ω p) (pre : k <+: p) : Live ω k :=
  h.imp (fun eq : p = [] => List.prefix_nil.1 (eq ▸ pre)) fun ⟨q, hq, ne⟩ => ⟨q, pre.trans hq, ne⟩

theorem live_iff : Live ω p ↔ p = [] ∨ ω p ≠ (0, none) ∨ ∃ k, Live ω k ∧ k ≠ p ∧ k.dropLast = p := by
  constructor
  · rintro (root | ⟨_, ⟨_ | ⟨m, rest⟩, rfl⟩, ne⟩)
    · exact .inl root
    · exact .inr (.inl (by rwa [List.append_nil] at ne))
    · exact .inr (.inr ⟨p ++ [m], .inr ⟨_, ⟨rest, by simp⟩, ne⟩, by simp, List.dropLast_concat⟩)
  · rintro (root | ne | ⟨k, live, -, rfl⟩)
    exacts [.inl root, live_of_ne ne, live.prefix (List.dropLast_prefix k)]

/-- If the parent of `p` stays in the tree, then writing to `p` removes no other vertex. -/
theorem Live.change (h : Live ω k) (same : ∀ k, k ≠ p → ω k = ω' k) (parent : Live ω' p.dropLast) (ne : k ≠ p) : Live ω' k := by
  obtain root | ⟨q, pre, used⟩ := h
  · exact .inl root
  by_cases eq : q = p
  · exact parent.prefix (prefix_dropLast (eq ▸ pre) ne)
  · exact .inr ⟨q, pre, same q eq ▸ used⟩

end QuantumSponge.Circuit
