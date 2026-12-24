import SmallMemory.Protocol
import Shared.LinearAlgebra.Logb

/-! # Counting the bits that an attack keeps -/

noncomputable section
namespace SmallMemory.Attacks
open Cryptography
variable {α β : Type} {a b n : ℕ}

/-- An element of `α` can be stored in `a` bits. -/
structure Fits (α : Type) (a : ℕ) : Prop where
  finite : Finite α
  card_le : Nat.card α ≤ 2 ^ a

namespace Fits

theorem mono (h : Fits α a) (le : a ≤ b) : Fits α b := ⟨h.finite, h.card_le.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem of_card_le [Fintype α] (h : Fintype.card α ≤ 2 ^ a) : Fits α a := ⟨inferInstance, by rwa [Nat.card_eq_fintype_card]⟩

theorem unit : Fits Unit a := of_card_le Nat.one_le_two_pow

theorem fin : Fits (Fin (2 ^ a)) a := of_card_le (by simp)

theorem str : Fits (Str a) a := of_card_le (by simp)

theorem prod (h : Fits α a) (h' : Fits β b) : Fits (α × β) (a + b) :=
  have := h.finite
  have := h'.finite
  ⟨inferInstance, by rw [Nat.card_prod, pow_add]; exact Nat.mul_le_mul h.card_le h'.card_le⟩

theorem pi (h : Fits α a) (ι : Type) [Fintype ι] : Fits (ι → α) (Fintype.card ι * a) :=
  have := h.finite
  ⟨inferInstance, by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), pow_mul']; exact Nat.pow_le_pow_left h.card_le _⟩

theorem tuple (h : Fits α a) (k : ℕ) : Fits (Fin k → α) (k * a) := by simpa using h.pi (Fin k)

theorem option (h : Fits α a) : Fits (Option α) (a + 1) := by
  have := h.finite
  exact ⟨inferInstance, by rw [Finite.card_option, pow_succ, mul_two]; exact add_le_add h.card_le Nat.one_le_two_pow⟩

theorem nonempty_embedding (h : Fits α a) : Nonempty (α ↪ Fin (2 ^ a)) := by
  have := h.finite
  let _ := Fintype.ofFinite α
  exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h.card_le)

theorem logb_card_le [Fintype α] (h : Fits α a) : Real.logb 2 (Fintype.card α) ≤ a := by
  rcases (Fintype.card α).eq_zero_or_pos with empty | pos
  · simp [empty]
  · rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 pos), Real.rpow_natCast, ← Nat.card_eq_fintype_card]
    exact_mod_cast h.card_le

end Fits

/-- The attacks store their data in cells of so many bits. A cell holds a hash value, a name and its token, or a blank. -/
def cell (n : ℕ) : ℕ := n + 1 + n ^ 2 + 1

theorem cell_le (hn : 2 ≤ n) : cell n ≤ 2 * n ^ 2 := by unfold cell; nlinarith

theorem fits_output : Fits (Output n) (cell n) := (Fits.str.prod .str).mono (Nat.le_succ _)

theorem fits_token : Fits (Option (Word n)) (cell n) := Fits.str.option.mono (by unfold cell; omega)

/-- A query and its answer take `O(n³)` bits. -/
theorem fits_query (hn : 40 ≤ n) : Fits (Input n × Output n) (2 * n ^ 3) :=
  ((Fits.str.tuple _).prod fits_output).mono <| by
    have := cell_le (n := n) (by omega)
    have := Nat.mul_le_mul_right (n ^ 2) hn
    linarith [Nat.zero_le (n ^ 2)]

end SmallMemory.Attacks
