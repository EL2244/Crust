import SizeDepth.Basic
import SizeDepth.RAM.Textbook.Processor

/-!
# The processor's state in one word

The numbers of a state become the digits of one word, a constant number of times as long as the program's words. The
result is a RAM in the paper's sense.
-/

noncomputable section

namespace SizeDepth.Textbook

open Complexity WordRAM

/-- The numbers of a state in a row. The answer comes first, so that it supplies the last bit of the word. -/
def State.digit (s : State) : ℕ → ℕ
  | 0 => s.answer
  | 1 => s.address
  | 2 => s.data
  | 3 => s.length
  | 4 => s.pc
  | r + 5 => s.reg r

def State.ofDigits (v : ℕ → ℕ) : State := ⟨v 0, v 1, v 2, v 3, v 4, fun r => v (r + 5)⟩

/-- A state as a word of `m` digits. -/
def State.toWord (s : State) (m w : ℕ) : Word w := wordOf w (Nat.ofDigits (2 ^ (w / m)) ((List.range m).map s.digit))

def State.ofWord (m : ℕ) {w : ℕ} (s : Word w) : State := .ofDigits fun j => s.val.val / (2 ^ (w / m)) ^ j % 2 ^ (w / m)

/-- The RAM for a program whose states have `m` digits. If the program's words have `w` bits and the input has length `n`,
a digit has `w + (log n + m)` bits. From this the RAM works out `w`. -/
def ram (p : Program) (m : ℕ) : RAM where
  start w length _ := (State.start length).toWord m w
  readAddress {w} s := let s := State.ofWord m s; wordOf w (s.readAddress p[s.pc]?)
  next {w} s d := let s := State.ofWord m s; (s.exec (w / m - (s.length.log2 + m)) d.val.val p[s.pc]?).toWord m w
  writeAddress {w} s := wordOf w (State.ofWord m s).address
  writeData {w} s := wordOf w (State.ofWord m s).data

variable {p : Program} {s : State} {w n k W : ℕ}

theorem add_two_pow_lt (hW : W = w + (n.log2 + (k + 5))) : n + 2 ^ w + k < 2 ^ W := by
  have le {a : ℕ} (h : a ≤ W - 2) : 2 ^ a ≤ 2 ^ (W - 2) := Nat.pow_le_pow_right Nat.two_pos h
  have := Nat.lt_log2_self.trans_le (le (a := n.log2 + 1) (by omega))
  have := Nat.lt_two_pow_self.trans_le (le (a := k) (by omega))
  have := le (a := w) (by omega)
  rw [show W = W - 2 + 2 by omega, Nat.pow_add]
  omega

namespace State.Small

variable (h : s.Small w n k) (hW : W = w + (n.log2 + (k + 5)))
include h hW

theorem digit_lt (j : ℕ) : s.digit j < 2 ^ W := by
  have := add_two_pow_lt hW
  have ⟨_, _, _, _, _, reg, _⟩ := h
  have := reg (j - 5)
  unfold State.digit
  split <;> grind

theorem val_toWord : (s.toWord (k + 5) ((k + 5) * W)).val.val = Nat.ofDigits (2 ^ W) ((List.range (k + 5)).map s.digit) := by
  rw [toWord, Nat.mul_div_cancel_left _ (by omega), val_wordOf_of_lt]
  rw [Nat.mul_comm, Nat.pow_mul]
  simpa using Nat.ofDigits_lt_base_pow_length (Nat.one_lt_two_pow (by omega))
    (List.forall_mem_map.2 fun j (_ : j ∈ List.range (k + 5)) => h.digit_lt hW j)

/-- The word loses nothing of a small state. -/
theorem ofWord_toWord : ofWord (k + 5) (s.toWord (k + 5) ((k + 5) * W)) = s := by
  have zero : ∀ j ≥ k + 5, s.digit j = 0 := fun j le => by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 5 := ⟨j - 5, by omega⟩
    exact h.unused r (by omega)
  have digit (j : ℕ) : Nat.ofDigits (2 ^ W) ((List.range (k + 5)).map s.digit) / (2 ^ W) ^ j % 2 ^ W = s.digit j := by
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j W.two_pow_pos _ (List.forall_mem_map.2 fun j _ => h.digit_lt hW j),
      Nat.ofDigits_mod_eq_head!, List.head!_eq_head?_getD, List.head?_drop]
    rcases lt_or_ge j (k + 5) with lt | le
    · simp [lt, Nat.mod_eq_of_lt (h.digit_lt hW j)]
    · simp [le, zero j le]
  rw [ofWord, h.val_toWord hW, Nat.mul_div_cancel_left _ (by omega)]
  simp only [digit]
  rfl

theorem toWord_mod_two : (s.toWord (k + 5) ((k + 5) * W)).val.val % 2 = s.answer % 2 := by
  rw [h.val_toWord hW, List.range_succ_eq_map, List.map_cons, Nat.ofDigits_cons, show W = W - 1 + 1 by omega, Nat.pow_succ',
    Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rfl

end State.Small

/-- The RAM goes through the states and memories of the processor. -/
theorem run_ram {x : List Bool} (hp : Within p k) (hW : W = w + (x.length.log2 + (k + 5))) {m : ℕ → ℕ}
    (start : ∀ a, (RAM.initialMemory ((k + 5) * W) 1 x a).val.val = m a.val.val) (t : ℕ) :
    ((ram p (k + 5)).run ((k + 5) * W) 1 x t).1 = (run p w x.length m t).1.toWord (k + 5) _ ∧
      ∀ a, (((ram p (k + 5)).run ((k + 5) * W) 1 x t).2 a).val.val = (run p w x.length m t).2 a.val.val := by
  induction t with
  | zero => exact ⟨rfl, start⟩
  | succ t ih =>
    have fits {v : ℕ} (le : v ≤ x.length + 2 ^ w) : (wordOf ((k + 5) * W) v).val.val = v := by
      have := add_two_pow_lt hW
      have : 2 ^ W ≤ 2 ^ ((k + 5) * W) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_left _ (by omega))
      exact val_wordOf_of_lt (by omega)
    have small := small_run (w := w) (n := x.length) (m := m) hp t
    rw [RAM.run, run]
    generalize (ram p (k + 5)).run ((k + 5) * W) 1 x t = c at ih
    generalize run p w x.length m t = c' at ih small
    obtain ⟨_, memory⟩ := c
    obtain ⟨s, m⟩ := c'
    dsimp only at ih small ⊢
    obtain ⟨rfl, same⟩ := ih
    have small' := small.exec hp (m (s.readAddress p[s.pc]?))
    have next : (ram p (k + 5)).next (s.toWord (k + 5) _) (memory ((ram p (k + 5)).readAddress (s.toWord (k + 5) _))) =
        (s.exec w (m (s.readAddress p[s.pc]?)) p[s.pc]?).toWord (k + 5) _ := by
      have : (k + 5) * W / (k + 5) - (s.length.log2 + (k + 5)) = w := by
        rw [Nat.mul_div_cancel_left _ (by omega), small.length]
        omega
      simp only [ram, small.ofWord_toWord hW, same, fits (small.readAddress_le _), this]
    rw [next]
    refine ⟨rfl, fun a => ?_⟩
    simp only [ram, small'.ofWord_toWord hW, Function.update_apply, Binary.ext_iff, Fin.ext_iff, fits small'.address]
    split
    exacts [fits (small'.data.le.trans (Nat.le_add_left ..)), same a]

/-- The last bit of the RAM's state is that of the program's answer. -/
theorem run_ram_mod_two {x : List Bool} {y t : ℕ} (hp : Within p k) (hW : W = w + (x.length.log2 + (k + 5)))
    (out : p.Outputs w (x.map Bool.toNat) [] [y] t) :
    ((ram p (k + 5)).run ((k + 5) * W) 1 x t).1.val.val % 2 = y % 2 := by
  let m : ℕ → ℕ := fun | 0 => 0 | a + 1 => (x.getD a false).toNat * 2 ^ ((k + 5) * W - 1)
  have top : 2 ^ ((k + 5) * W - 1) < 2 ^ ((k + 5) * W) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) Nat.one_pos)
  have start (a) : (RAM.initialMemory ((k + 5) * W) 1 x a).val.val = m a.val.val := by
    obtain ⟨_ | a, _⟩ := a
    · exact Nat.zero_mod _
    · simp only [RAM.initialMemory, Finset.sum_range_one, Nat.mul_one, Nat.add_zero, Nat.sub_zero, Fin.val_ofNat, m]
      cases x.getD a false <;> simp [Nat.mod_eq_of_lt top]
  rw [(run_ram hp hW start t).1, (small_run hp t).toWord_mod_two hW, answer_run (fun i => ?_) out]
  dsimp only [m]
  cases x.getD i false <;> simp [Nat.one_le_two_pow]

end SizeDepth.Textbook
