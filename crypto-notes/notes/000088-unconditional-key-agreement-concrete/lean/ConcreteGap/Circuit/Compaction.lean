import ConcreteGap.Circuit.Routing
import ConcreteGap.Protocol.Defs

/-!
# Packing the symbols

Each bucket provides a word that begins with a flag for success, and is zero if the flag is not set. A row of switches
splits the list of words in two, so that the flagged words go to the two lists in turn. After `κ` such rounds the `k`-th
flagged word is in the list `k % 2 ^ κ`, and the words in each window of each list are added up.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

/-- The number of flagged words before the place `β`. -/
def flagged (y : ℕ → ℕ → F2) (β : ℕ) : ℕ := ∑ γ ∈ range β, (y γ 0).val

/-- The list `b` after one round. -/
def half (y : ℕ → ℕ → F2) (b β : ℕ) : ℕ → F2 := y (2 * β + ((flagged y (2 * β + 1) + 1 : ℕ) + b : F2).val)

/-- The sum of the words that end in the window `w` of the list `r`. -/
def packed (N μ κ : ℕ) (y : ℕ → ℕ → F2) (r w i : ℕ) : F2 :=
  ∑ β ∈ range N, if β / (μ * 2 ^ κ) = w ∧ flagged y β % 2 ^ κ = r then y β i else 0

section
variable {y : ℕ → ℕ → F2} (blank : ∀ β i, y β 0 = 0 → y β i = 0) {b : ℕ} (hb : b < 2)

theorem flagged_succ (β : ℕ) : flagged y (β + 1) = flagged y β + (y β 0).val := sum_range_succ _ _

theorem half_eq (b β : ℕ) :
    half y b β = if (flagged y (2 * β) + (y (2 * β) 0).val + 1 + b) % 2 = 0 then y (2 * β) else y (2 * β + 1) := by
  rw [half, ← Nat.cast_add, ZMod.val_natCast, flagged_succ]
  split_ifs <;> congr 1 <;> omega

include hb in
/-- The flagged words go to the two lists in turn. -/
theorem flagged_half (β : ℕ) : flagged (half y b) β = (flagged y (2 * β) + 1 - b) / 2 := by
  induction β with
  | zero => simp only [flagged, Nat.mul_zero, range_zero, sum_empty]; omega
  | succ β ih =>
    have := (y (2 * β) 0).val_lt
    have := (y (2 * β + 1) 0).val_lt
    rw [flagged_succ, ih, half_eq, Nat.mul_succ, flagged_succ (2 * β + 1), flagged_succ]
    split_ifs <;> omega

include blank in
/-- One round decides the lowest digit of the number of the list in which a word ends. -/
theorem packed_half (N μ κ r w i : ℕ) :
    packed N μ κ (half y (r % 2)) (r / 2) w i = packed (N * 2) μ (κ + 1) y r w i := by
  rw [packed, packed, sum_range_mul]
  refine sum_congr rfl fun β _ => ?_
  have window (u) (hu : u < 2) : (β * 2 + u) / (μ * 2 ^ (κ + 1)) = β / (μ * 2 ^ κ) := by
    rw [pow_succ, ← mul_assoc, mul_comm _ 2, mul_comm (μ * _) 2, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have residue (c) : c % 2 ^ (κ + 1) = r ↔ c % 2 = r % 2 ∧ c / 2 % 2 ^ κ = r / 2 := by
    rw [pow_succ', Nat.mod_mul]; omega
  have flag (γ) : (y γ 0).val = 1 ∨ (y γ 0).val = 0 ∧ y γ i = 0 := by
    rcases F2.eq_zero_or_one (y γ 0) with h | h
    exacts [.inr ⟨by rw [h]; rfl, blank γ i h⟩, .inl (by rw [h]; rfl)]
  -- A flagged word has half of its old rank in its new list.
  have term (γ) (h : (y γ 0).val = 1 → flagged y γ % 2 = r % 2 → flagged y γ / 2 = flagged (half y (r % 2)) β) (P) [Decidable P] :
      (if P ∧ flagged y γ % 2 ^ (κ + 1) = r then y γ i else 0) =
        if P ∧ flagged (half y (r % 2)) β % 2 ^ κ = r / 2 then if flagged y γ % 2 = r % 2 then y γ i else 0 else 0 := by
    rcases flag γ with set | ⟨-, zero⟩
    · by_cases side : flagged y γ % 2 = r % 2 <;> simp [residue, side, h set]
    · simp [zero]
  have rank := flagged_half (y := y) (Nat.mod_lt r two_pos) β
  have next := flagged_succ (y := y) (2 * β)
  rw [sum_range_succ, sum_range_one, window 0 two_pos, window 1 one_lt_two, add_zero, mul_comm β 2,
    term _ (by omega), term _ (by have := (y (2 * β) 0).val_lt; omega), half_eq]
  split
  swap; rfl
  rcases flag (2 * β) with h | ⟨h, zero⟩ <;> split_ifs <;> first | omega | simp [*]

end

/-- The lists after `κ` rounds, for `n` windows and words of `m + 1` bits. -/
theorem Cube.packed (κ : ℕ) {n μ m : α → ℕ} {y : α → ℕ → ℕ → F2} (hn : PTime e n) (hμ : PTime e μ) (hm : PTime e m)
    (blank : ∀ a β i, y a β 0 = 0 → y a β i = 0) (words : Mat e Γ free (fun a => n a * μ a * 2 ^ κ) (fun a => m a + 1) y) :
    Cube e Γ (fun a => n a * μ a * 2 ^ κ * (κ * (2 * m a + 3) + m a + 1)) (fun _ => 2 ^ κ) n (fun a => m a + 1)
      fun a => packed (n a * μ a * 2 ^ κ) (μ a) κ (y a) := by
  induction κ generalizing α ι with
  | zero =>
    refine Makes.reindex (Mat.entries n (fun a => m a + 1) (Bit.sum (fun p => μ p.1.1)
      (words.get (fun p => (p.1.1.2 * μ p.1.1.1 + p.2, p.1.2))
        fun p live => ⟨by simpa using mul_add_lt live.1.1.2 live.2, live.1.2⟩)))
      (fun _ k => k.2) (by ptime) (by count) fun a _ ⟨r, w, i⟩ ⟨hr, hw, hi⟩ => ⟨⟨hw, hi⟩, ?_⟩
    obtain rfl : r = 0 := by simpa using hr
    simp only [Circuit.packed, pow_zero, mul_one, Nat.mod_one, and_true, sum_range_mul]
    rw [sum_comm]
    exact sum_congr rfl fun u hu => by simp [mul_add_div _ (mem_range.1 hu), show w < n a from hw]
  | succ κ ih =>
    have double (a) : n a * μ a * 2 ^ (κ + 1) = n a * μ a * 2 ^ κ * 2 := by ring
    simp only [double] at words ⊢
    have parities : Vec e Γ (fun a => n a * μ a * 2 ^ κ * 2) (fun a => n a * μ a * 2 ^ κ * 2)
        fun a β => (flagged (y a) (β + 1) + 1 : ℕ) :=
      .mono (Vec.recurrence (s := fun _ => 1) _ _ fun earlier => .as
        (Bit.add (Bit.ite (fun p => p.2 = 0) (Bit.const fun _ => 1) (earlier.get fun p => p.2 - 1)) (words.get fun p => (p.2, 0)))
        (by rintro ⟨a, _ | β⟩ - - - <;> simp [flagged, sum_range_succ] <;> ring)) (by count)
    refine Makes.reindex (let_bits parity := parities;
      let_bits halves := Cube.of (fun a => n a * μ a * 2 ^ κ) (fun _ => 2) (fun a => m a + 1)
        (Mat.swap (parity.get fun p => 2 * p.2) (words.block (fun _ => 2) (fun p => m p.1 + 1) fun p u i => (2 * p.2 + u, i)));
      Makes.each (fun _ => 2) (ih (y := fun p : Counted α => half (y p.1) p.2) hn.weaken hμ.weaken hm.weaken
        (fun p _ => blank p.1 _) (halves.block _ _ fun p β i => (β, p.2, i))) (.const 2))
      (fun _ k => (k.1 % 2, k.1 / 2, k.2)) (by ptime) (by count)
      fun a _ k hk => ⟨by dsimp only at *; omega, packed_half (blank a) ..⟩

/-- The gates that pack the symbols of `n` windows. -/
def compactCost (n μ κ lam : ℕ) : ℕ := n * μ * 2 ^ κ * (κ * (2 * lam + 3) + 2 * lam + 2)

/-- **The array of a stage**, from the symbols and the flags for success. -/
theorem Vec.compact (κ : ℕ) {N n μ lam : α → ℕ} {successful : α → ℕ → Prop} {symbol : α → ℕ → ℕ → F2} (length : α → ℕ)
    (flags : Vec e Γ free N fun a β => bitOf (successful a β)) (symbols : Mat e Γ free N lam symbol)
    (fits : ∀ a, N a ≤ n a * μ a * 2 ^ κ ∧ 0 < lam a) (hN : PTime e N) (hn : PTime e n) (hμ : PTime e μ) (hlam : PTime e lam)
    (hlength : PTime e length) :
    Vec e Γ (fun a => compactCost (n a) (μ a) κ (lam a)) length
      fun a => compact (N a) (μ a) κ (lam a) (successful a) (symbol a) := by
  classical
  let y (a β i) : F2 := if β < N a then bitOf (successful a β) * if i = 0 then 1 else symbol a β (i - 1) else 0
  have blank (a β i) : y a β 0 = 0 → y a β i = 0 := by simp +contextual [y]
  refine .as (let_bits words := Mat.entries (fun a => n a * μ a * 2 ^ κ) (fun a => lam a + 1) (Bit.ite (fun p => p.1.2 < N p.1.1)
      (Bit.mul (flags.get fun p => p.1.2)
        (Bit.ite (fun p => p.2 = 0) (Bit.const fun _ => 1) (symbols.get fun p => (p.1.2, p.2 - 1)))) Bit.zero);
    let_bits lists := Cube.packed κ hn hμ hlam blank words;
    Vec.of length (Bit.ite (fun p => p.2 / lam p.1 / 2 ^ κ < n p.1)
      (lists.get (fun p => (p.2 / lam p.1 % 2 ^ κ, p.2 / lam p.1 / 2 ^ κ, p.2 % lam p.1 + 1))
        fun p live => ⟨Nat.mod_lt _ κ.two_pow_pos, live.2, Nat.succ_lt_succ (Nat.mod_lt _ (fits _).2)⟩) Bit.zero))
    (fun a _ i _ => ?_) fun a _ => ?_
  · have rank (β) (hβ : β < N a) : flagged (y a) β = #{γ ∈ range β | successful a γ} := by
      rw [card_filter]
      refine sum_congr rfl fun γ hγ => ?_
      simp only [y, (mem_range.1 hγ).trans hβ, bitOf_eq]; split_ifs <;> first | rfl | contradiction
    have place (β) : entry (μ a) κ (successful a) β = i / lam a ↔
        β / (μ a * 2 ^ κ) = i / lam a / 2 ^ κ ∧ #{γ ∈ range β | successful a γ} % 2 ^ κ = i / lam a % 2 ^ κ := by
      refine ⟨fun h => ?_, fun h => by rw [entry, h.1, h.2, Nat.div_add_mod']⟩
      rw [← h, entry, mul_add_div _ (Nat.mod_lt _ κ.two_pow_pos)]; simp
    dsimp only [ConcreteGap.compact]
    split
    · rw [packed, ← sum_subset (range_mono (fits a).1) fun β _ hβ => by simp [y, mt mem_range.2 hβ]]
      refine sum_congr rfl fun β hβ => ?_
      by_cases h : successful a β <;> simp [rank β (mem_range.1 hβ), place, h] <;> simp [y, mem_range.1 hβ, bitOf_eq, h]
    · next beyond =>
      refine Eq.symm (sum_eq_zero fun β hβ => ?_)
      have := (div_mod_lt (mul_assoc (n a) _ _ ▸ (mem_range.1 hβ).trans_le (fits a).1)).1
      rw [ite_eq_right]; rw [place]; omega
  · refine (Nat.add_le_add_right (sum_le_sum fun _ _ => sum_le_sum (g := fun _ => 1) fun _ _ => ?_) _).trans ?_
    · tally; split <;> omega
    · tally; exact Nat.le_of_eq (by unfold compactCost; ring)

end ConcreteGap.Circuit
