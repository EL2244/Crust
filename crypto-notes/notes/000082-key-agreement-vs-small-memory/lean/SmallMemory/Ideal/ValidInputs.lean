import SmallMemory.Ideal.Messages
import SmallMemory.Ideal.Tower

/-!
# The valid inputs are distinct

A valid input spells out its level, its vertex and its row, and each of these numbers fits in a word.
-/

noncomputable section
namespace SmallMemory
open Complexity
variable {n h : ℕ}

/-- `x_ρ`, the valid input of a row of level `t`, when Alice's messages are `m`. -/
def Secrets.inputOf (S : Secrets n h) (m : Messages n h) (t : ℕ) (ρ : Rows n h t) : Input n :=
  S.validInput t ρ.1 (m.offsets t ρ.1) ρ.2

theorem Secrets.inputOf_eq (S : Secrets n h) (m : Messages n h) (t : ℕ) (ρ : Rows n h t) :
    ∃ tokens, S.inputOf m t ρ = rowInput t ρ.1 ρ.2.val tokens := by
  cases t <;> exact ⟨_, rfl⟩

theorem bin_eq_of_rowInput_eq {t v i t' v' i' : ℕ} {l l' : List (Word n)} (e : rowInput t v i l = rowInput t' v' i' l') :
    bin (n ^ 2) t = bin _ t' ∧ bin (n ^ 2) v = bin _ v' ∧ bin (n ^ 2) i = bin _ i' :=
  ⟨congrFun e ⟨1, by omega⟩, congrFun e ⟨2, by omega⟩, congrFun e ⟨3, by omega⟩⟩

theorem tokens_eq_of_rowInput_eq {t v i k : ℕ} (hk : k ≤ n + 4) {y y' : Fin k → Word n}
    (e : rowInput t v i (List.ofFn y) = rowInput t v i (List.ofFn y')) : y = y' :=
  List.ofFn_injective (List.append_cancel_left (tuple_injective (by simp) (by simp; omega) e))

variable (hn : 40 ≤ n) (hh : 20 * h ≤ n)
include hn

theorem eq_of_word_eq {x y : ℕ} (hx : x < 2 ^ (n + n)) (hy : y < 2 ^ (n + n)) (e : bin (n ^ 2) x = bin _ y) : x = y :=
  have : 2 ^ (n + n) ≤ 2 ^ n ^ 2 := Nat.pow_le_pow_right two_pos (by nlinarith)
  bin_injOn (by omega) (by omega) e

include hh

theorem level_eq_of_rowInput_eq {t v i t' v' i' : ℕ} {l l' : List (Word n)} (ht : t ≤ h + 1) (ht' : t' ≤ h + 1)
    (e : rowInput t v i l = rowInput t' v' i' l') : t = t' :=
  have := Nat.lt_two_pow_self (n := n + n)
  eq_of_word_eq hn (by omega) (by omega) (bin_eq_of_rowInput_eq e).1

theorem row_eq_of_rowInput_eq {t : ℕ} (ht : t ≤ h) {ρ σ : Rows n h t} {l l' : List (Word n)}
    (e : rowInput t ρ.1 ρ.2.val l = rowInput t σ.1 σ.2.val l') : ρ = σ := by
  have vertices : width n h t ≤ 2 ^ (n + n) := (width_le t).trans <| by
    rw [pow_add, show 4 ^ h = 2 ^ (2 * h) from (pow_mul 2 2 h).symm]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_right two_pos (by omega))
  have rows : size n h t ≤ 2 ^ (n + n) := (size_le (by omega)).trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨-, vertex, row⟩ := bin_eq_of_rowInput_eq e
  exact Prod.ext (Fin.ext (eq_of_word_eq hn (ρ.1.2.trans_le vertices) (σ.1.2.trans_le vertices) vertex))
    (ZMod.val_injective _ (eq_of_word_eq hn (ρ.2.val_lt.trans_le rows) (σ.2.val_lt.trans_le rows) row))

namespace Secrets
variable (S : Secrets n h) (m : Messages n h) {s t : ℕ}

theorem inputOf_injective (ht : t ≤ h) : Function.Injective (S.inputOf m t) := fun ρ σ e => by
  obtain ⟨_, hρ⟩ := S.inputOf_eq m t ρ
  obtain ⟨_, hσ⟩ := S.inputOf_eq m t σ
  exact row_eq_of_rowInput_eq hn hh ht (hρ.symm.trans (e.trans hσ))

theorem inputOf_ne (hs : s ≤ h) (ht : t ≤ h) (ne : s ≠ t) (ρ : Rows n h s) (σ : Rows n h t) :
    S.inputOf m s ρ ≠ S.inputOf m t σ := fun e => by
  obtain ⟨_, hρ⟩ := S.inputOf_eq m s ρ
  obtain ⟨_, hσ⟩ := S.inputOf_eq m t σ
  exact ne (level_eq_of_rowInput_eq hn hh (by omega) (by omega) (hρ.symm.trans (e.trans hσ)))

theorem inputOf_ne_rootInput (ht : t ≤ h) (ρ : Rows n h t) : S.inputOf m t ρ ≠ S.rootInput m.2 := fun e => by
  obtain ⟨_, hρ⟩ := S.inputOf_eq m t ρ
  have : t = h + 1 := level_eq_of_rowInput_eq hn hh (by omega) le_rfl (hρ.symm.trans e)
  omega

end Secrets
end SmallMemory
