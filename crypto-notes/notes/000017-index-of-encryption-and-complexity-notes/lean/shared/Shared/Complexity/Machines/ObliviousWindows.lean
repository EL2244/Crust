import Shared.Complexity.Math.F2

/-!
# Simulating a machine on windows of its tapes

In `T` steps a machine touches only the block of `T` cells that holds each head, and the two blocks next to it. So `T b`
steps can be made by doing the following `b` times: copy these three blocks out, make `T` steps on the copy, and write the
changes back. Where the heads are affects only the values that are moved, and not the order of the operations.
-/

noncomputable section
namespace Complexity.Oblivious

/-- A state, and for each `κ : K` a tape with its head. -/
@[ext] structure Tapes (Q K Γ : Type) where
  state : Q
  head : K → ℤ
  cell : K → ℤ → Γ

/-- A machine all of whose tapes are alike. It acts on its state and on the cells under its heads. -/
structure Rule (Q K Γ : Type) where
  next : Q → (K → Γ) → Q
  write : Q → (K → Γ) → K → Γ
  move : Q → (K → Γ) → K → ℤ
  slow : ∀ q γ κ, (move q γ κ).natAbs ≤ 1

variable {Q K Γ : Type} {m n T B : ℕ}

def Tapes.scanned (c : Tapes Q K Γ) (κ : K) : Γ := c.cell κ (c.head κ)

/-- The symbol in a cell, together with the state if the head is there. -/
def Tapes.content (c : Tapes Q K Γ) (κ : K) (i : ℤ) : Option Q × Γ :=
  (if i = c.head κ then some c.state else none, c.cell κ i)

namespace Rule
variable (R : Rule Q K Γ) (c : Tapes Q K Γ) (κ : K)

def step : Tapes Q K Γ where
  state := R.next c.state c.scanned
  head κ := c.head κ + R.move c.state c.scanned κ
  cell κ i := if i = c.head κ then R.write c.state c.scanned κ else c.cell κ i

theorem head_step : ((R.step c).head κ - c.head κ).natAbs ≤ 1 := by
  have := R.slow c.state c.scanned κ
  simp only [step]
  omega

theorem head_iterate (n : ℕ) : ((R.step^[n] c).head κ - c.head κ).natAbs ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := R.head_step (R.step^[n] c) κ
    rw [Function.iterate_succ_apply']
    omega

/-- A cell that is far from the head stays as it is. -/
theorem content_iterate {i : ℤ} (far : n < (i - c.head κ).natAbs) : (R.step^[n] c).content κ i = c.content κ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := R.head_iterate c κ n
    have := R.head_step (R.step^[n] c) κ
    have before : i ≠ (R.step^[n] c).head κ := by omega
    have after : i ≠ (R.step (R.step^[n] c)).head κ := by omega
    rw [Function.iterate_succ_apply', ← ih (by omega), Tapes.content, Tapes.content, ite_eq_right after, ite_eq_right before]
    simp only [step, ite_eq_right before]

end Rule

/-! ## Windows as tables of bits -/

/-- One track marks the head, and there is one for each possible content of a cell. -/
abbrev Track (Q Γ : Type) : Type := Option (Option Q × Γ)

/-- The tracks of `n` consecutive cells of each tape. -/
abbrev Window (Q K Γ : Type) (n : ℕ) : Type := K → Track Q Γ → Fin n → F2

/-- Bit `i` of a string that is surrounded by zeros. -/
def entry (x : Fin n → F2) (i : ℤ) : F2 := if i < 0 then 0 else if h : i.toNat < n then x ⟨i.toNat, h⟩ else 0

/-- Bit `β` says whether the head is in block number `β + 1`. -/
def locate (T B : ℕ) (x : Window Q K Γ n) (κ : K) (β : Fin B) : F2 :=
  ∑ i : Fin n, (if i.val / T = β.val + 1 then 1 else 0) * x κ none i

/-- Moves each tape by `β d` cells, where `β` is the position of the only 1 in its selector. -/
def shift (m : ℕ) (d : ℤ) (selector : K → Fin B → F2) (x : Window Q K Γ n) : Window Q K Γ m :=
  fun κ t i => ∑ β : Fin B, selector κ β * entry (x κ t) ((i.val : ℤ) + (β.val : ℤ) * d)

/-- Applies `F` to the three blocks around each head. -/
def advance (T B : ℕ) (F : Window Q K Γ (3 * T) → Window Q K Γ (3 * T)) (x : Window Q K Γ n) : Window Q K Γ n :=
  x + shift n (-T) (locate T B x) (F (shift (3 * T) T (locate T B x) x) + shift (3 * T) T (locate T B x) x)

theorem entry_add (x y : Fin n → F2) (i : ℤ) : entry (x + y) i = entry x i + entry y i := by
  unfold entry
  split_ifs <;> rfl

theorem shift_single (d : ℤ) (β : K → Fin B) (x : Window Q K Γ n) :
    shift m d (fun κ β' => if β' = β κ then 1 else 0) x = fun κ t i => entry (x κ t) ((i.val : ℤ) + ((β κ).val : ℤ) * d) := by
  funext κ t i
  simp [shift]

private theorem exists_block {p : ℤ} (hn : n = B * T) (left : T ≤ p) (right : p + T < n) : ∃ (i : Fin n) (β : Fin B),
    p = i.val ∧ i.val / T = β.val + 1 ∧ β.val * T + T ≤ i.val ∧ i.val < β.val * T + 2 * T ∧ β.val * T + 3 * T ≤ n := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  have pos : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨β, hβ⟩ : ∃ β, i / T = β + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos (by omega) pos).ne'
  have split := Nat.div_add_mod' i T
  rw [hβ, add_mul] at split
  have := Nat.mod_lt i pos
  have room : β + 2 < B := Nat.lt_of_mul_lt_mul_right (a := T) (by rw [add_mul]; omega)
  have fits := Nat.mul_le_mul_right T (show β + 3 ≤ B from room)
  rw [add_mul] at fits
  exact ⟨⟨i, by omega⟩, ⟨β, by omega⟩, rfl, hβ, by dsimp only; omega⟩

variable [DecidableEq Q] [DecidableEq Γ]

def trackBit (v : Option Q × Γ) (t : Track Q Γ) : F2 := t.elim (v.1.elim 0 fun _ => 1) fun v' => if v = v' then 1 else 0

/-- The window that starts at the cell `o κ` of tape `κ`. -/
def Tapes.window (c : Tapes Q K Γ) (n : ℕ) (o : K → ℤ) : Window Q K Γ n :=
  fun κ t i => trackBit (c.content κ (o κ + i.val)) t

theorem entry_window (c : Tapes Q K Γ) (o : K → ℤ) (κ : K) (t : Track Q Γ) (i : ℤ) :
    entry (c.window n o κ t) i = if 0 ≤ i ∧ i < n then trackBit (c.content κ (o κ + i)) t else 0 := by
  unfold entry
  by_cases inside : 0 ≤ i ∧ i < n
  · rw [ite_eq_left inside, ite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [Tapes.window, Int.toNat_of_nonneg inside.1]
  · rw [ite_eq_right inside]
    split_ifs <;> first | rfl | omega

/-! ## The simulation -/

/-- `F` makes `T` steps on three blocks of `T` cells, whenever the heads are in the middle one. -/
def Rule.Simulates (R : Rule Q K Γ) (T : ℕ) (F : Window Q K Γ (3 * T) → Window Q K Γ (3 * T)) : Prop :=
  ∀ (c : Tapes Q K Γ) (o : K → ℤ), (∀ κ, T ≤ c.head κ - o κ ∧ c.head κ - o κ < 2 * T) →
    F (c.window _ o) = (R.step^[T] c).window _ o

theorem Rule.exists_simulates_one (R : Rule Q K Γ) : ∃ F, R.Simulates 1 F := by
  classical
  let around (c c' : Tapes Q K Γ) : Window Q K Γ (3 * 1) := c'.window _ fun κ => c.head κ - 1
  have locality (c c') (same : around c c = around c' c') : around c (R.step c) = around c' (R.step c') := by
    have contents (κ) (i : ℕ) (lt : i < 3 * 1) : c.content κ (c.head κ - 1 + i) = c'.content κ (c'.head κ - 1 + i) := by
      have := congrFun (congrFun (congrFun same κ) (some (c'.content κ (c'.head κ - 1 + i)))) ⟨i, lt⟩
      simpa [around, Tapes.window, trackBit] using this
    have middle (κ) : c.state = c'.state ∧ c.scanned κ = c'.scanned κ := by
      simpa [Tapes.content, Tapes.scanned] using contents κ 1 (by decide)
    have scanned : c.scanned = c'.scanned := funext fun κ => (middle κ).2
    funext κ t i
    refine congrArg (trackBit · t) (Prod.ext ?_ ?_) <;> simp only [Tapes.content, step, (middle κ).1, scanned]
    · exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => congrArg Prod.snd (contents κ i i.2)
  refine ⟨fun x => if h : ∃ c, around c c = x then around h.choose (R.step h.choose) else 0, fun c o middle => ?_⟩
  obtain rfl : o = fun κ => c.head κ - 1 := funext fun κ => by have := middle κ; omega
  have h : ∃ c', around c' c' = around c c := ⟨c, rfl⟩
  exact (dite_eq_left h).trans (locality _ c h.choose_spec)

variable {R : Rule Q K Γ} {F : Window Q K Γ (3 * T) → Window Q K Γ (3 * T)}

/-- On a window of `B` blocks, `advance` makes `T` steps, unless a head is in the first or the last block. -/
theorem Rule.Simulates.advance_window (h : R.Simulates T F) (hn : n = B * T) (c : Tapes Q K Γ) (o : K → ℤ)
    (inside : ∀ κ, T ≤ c.head κ - o κ ∧ c.head κ - o κ + T < n) :
    advance T B F (c.window n o) = (R.step^[T] c).window n o := by
  choose i β head block bounds using fun κ => exists_block hn (inside κ).1 (inside κ).2
  have mark (κ) (j : Fin n) : c.window n o κ none j = if j = i κ then 1 else 0 := by
    have here : o κ + j.val = c.head κ ↔ j = i κ := by have := head κ; rw [Fin.ext_iff]; omega
    simp only [Tapes.window, trackBit, Tapes.content, here, Option.elim_none]
    split_ifs <;> rfl
  have located : locate T B (c.window n o) = fun κ β' => if β' = β κ then 1 else 0 := by
    funext κ β'
    simp only [locate, mark, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, block]
    exact ite_congr (propext (by rw [Fin.ext_iff]; omega)) (fun _ => rfl) fun _ => rfl
  have copied : shift (3 * T) T (locate T B (c.window n o)) (c.window n o) =
      c.window (3 * T) fun κ => o κ + ((β κ).val : ℤ) * T := by
    rw [located, shift_single]
    funext κ t j
    have := bounds κ
    rw [entry_window, ite_eq_left (by omega)]
    exact congrArg (fun p => trackBit (c.content κ p) t) (by beta_reduce; omega)
  rw [advance, copied, h c _ fun κ => by have := bounds κ; have := head κ; omega, located, shift_single]
  funext κ t j
  simp only [Pi.add_apply, entry_add, entry_window, mul_neg]
  split_ifs with near
  · rw [show o κ + ((β κ).val : ℤ) * T + (j.val + -(((β κ).val : ℤ) * T)) = o κ + j.val by omega]
    exact (by decide : ∀ x y : F2, x + (y + x) = y) _ _
  · have far : T < (o κ + j.val - c.head κ).natAbs := by have := bounds κ; have := head κ; omega
    simp only [Tapes.window, add_zero, R.content_iterate c κ far]

theorem Rule.Simulates.iterate (h : R.Simulates T F) (b : ℕ) : R.Simulates (T * b) (advance T (3 * b) F)^[b] := by
  intro c o middle
  suffices ∀ j ≤ b, (advance T (3 * b) F)^[j] (c.window (3 * (T * b)) o) = (R.step^[T * j] c).window _ o from this b le_rfl
  intro j le
  induction j with
  | zero => rfl
  | succ j ih =>
    have room := (Nat.mul_succ T j).ge.trans (Nat.mul_le_mul_left T le)
    rw [Function.iterate_succ_apply', ih (by omega), Nat.mul_succ T j, Nat.add_comm (T * j), Function.iterate_add_apply]
    exact h.advance_window (by ring) _ o fun κ => by have := middle κ; have := R.head_iterate c κ (T * j); omega

end Complexity.Oblivious
