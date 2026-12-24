import RamLinearTime.Definitions
import RamLinearTime.Background.Digits
import RamLinearTime.Programming.ConstTime

/-! # Any list of words can be made into an input

An input of length `N` has entries less than `N`. So we write each word as `c` digits in base `N`, and pad with zeros. -/

namespace RamLinearTime

open Finset

/-- The length of `l` and then its entries, as an input of length `N`. -/
def spell (c N : ℕ) (two : 2 ≤ N) (l : List ℕ) : Input where
  entries := (List.range N).map fun i => (l.length :: l).getD (i / c) 0 / N ^ (i % c) % N
  two_le := by simpa using two
  small := by simpa using fun i _ => Nat.mod_lt _ (Nat.zero_lt_of_lt two)

@[simp] theorem length_spell {c N : ℕ} {two : 2 ≤ N} {l : List ℕ} : (spell c N two l).entries.length = N := by simp [spell]

/-- The word with the number `j`. -/
def word (c : ℕ) (x : List ℕ) (j : ℕ) : ℕ := ∑ e ∈ range c, x.getD (e + c * j) 0 * x.length ^ e

def unspell (c : ℕ) (x : List ℕ) : List ℕ := (List.range (word c x 0)).map fun j => word c x (j + 1)

theorem unspell_spell {c N : ℕ} (two : 2 ≤ N) {l : List ℕ} (room : c * (l.length + 1) ≤ N) (fits : ∀ a ∈ l.length :: l, a < N ^ c) :
    unspell c (spell c N two l).entries = l := by
  have words (j) (lt : j < (l.length :: l).length) : word c (spell c N two l).entries j = (l.length :: l)[j] := by
    rw [← Nat.mod_eq_of_lt (fits _ (List.getElem_mem lt)), ← sum_digits, word, length_spell]
    refine sum_congr rfl fun e mem => ?_
    rw [mem_range] at mem
    have inside : e + c * j < N := by have := Nat.mul_le_mul_left c (show j + 1 ≤ l.length + 1 from lt); linarith
    simp [spell, inside, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt mem), Nat.div_eq_of_lt mem, Nat.mod_eq_of_lt mem,
      List.getElem?_eq_getElem lt]
  rw [unspell, words 0 (Nat.succ_pos _)]
  exact List.ext_getElem (by simp) fun j _ lt => by simpa using words (j + 1) (Nat.succ_lt_succ lt)

namespace ConstTime

variable {α : Type} {C : ConstTime α} {l : α → List ℕ} {c : ℕ}

theorem List.spell {N : α → ℕ} (hl : C.List l) (pos : 0 < c) (hN : C.Num N) (two : ∀ a, 2 ≤ N a) :
    C.List fun a => (spell c (N a) (two a) (l a)).entries := by
  have power ⦃i : α → ℕ⦄ (hi : C.Num i) : C.Num fun a => N a ^ (i a % c) :=
    ((hi.mod (C.const c)).cases (F := fun a e => N a ^ e) c (fun e _ => hN.pow e) hN).congr fun _ => (ite_eq_left (Nat.mod_lt _ pos)).symm
  dsimp only [RamLinearTime.spell]
  const_time

@[const_time_rule] theorem List.unspell (hl : C.List l) : C.List fun a => unspell c (l a) := by
  unfold RamLinearTime.unspell word
  const_time

end ConstTime

end RamLinearTime
