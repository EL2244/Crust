import Shared.Complexity.Math.F2

/-!
# Counting in logarithmic depth

The decoder has to sort, and so it has to count. We show that counting has formulas of logarithmic depth, by adding numbers
in a notation where carries do not propagate.

A function is given on a type `X` of situations, and `w x` is the string of bits that the formula reads in the situation
`x`. Nothing is asked of the formula on other strings.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset

variable {X Y ι κ α β : Type} {w : X → ι → F2} {d d' : ℕ}

/-- A bit of the string, or the constant 1. -/
def wire (w : ι → F2) (i : Option ι) : F2 := i.elim 1 w

/-- The function has a formula of depth `d`. A gate has two arguments, of which the first takes at most five values. -/
inductive Depth (w : X → ι → F2) : ℕ → {α : Type} → (X → α) → Prop
  | input {d : ℕ} {α : Type} (i : Option ι) (F : F2 → α) : Depth w d fun x => F (wire (w x) i)
  | gate {d : ℕ} {α β : Type} {f : X → Fin 5} {g : X → β} (op : Fin 5 → β → α) :
      Depth w d f → Depth w d g → Depth w (d + 1) fun x => op (f x) (g x)

namespace Depth
variable {f g : X → α}

theorem congr (h : Depth w d f) (eq : ∀ x, g x = f x) : Depth w d g := (funext eq : g = f) ▸ h

theorem const (a : α) : Depth w d fun _ => a := input none fun _ => a

theorem map (h : Depth w d f) (F : α → β) : Depth w d fun x => F (f x) := by
  induction h with
  | input i G => exact input i fun b => F (G b)
  | gate op hf hg => exact gate (fun a b => F (op a b)) hf hg

theorem mono (h : Depth w d f) (le : d ≤ d') : Depth w d' f := by
  induction d', le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact gate (fun _ a => a) (const 0) ih

theorem comp (h : Depth w d f) (π : Y → X) : Depth (fun y => w (π y)) d fun y => f (π y) := by
  induction h with
  | input i F => exact input i F
  | gate op _ _ hf hg => exact gate op hf hg

/-- A formula that works in some situations has a value in all of them. -/
theorem extend {π : Y → X} {f : Y → α} (h : Depth (fun y => w (π y)) d f) :
    ∃ g : X → α, Depth w d g ∧ ∀ y, f y = g (π y) := by
  induction h with
  | input i F => exact ⟨_, input i F, fun _ => rfl⟩
  | gate op _ _ hf hg =>
    obtain ⟨f, hf, ef⟩ := hf
    obtain ⟨g, hg, eg⟩ := hg
    exact ⟨_, gate op hf hg, fun y => congrArg₂ op (ef y) (eg y)⟩

theorem digit {f : X → ℕ} (op : ℕ → α → β) (small : ∀ x, f x < 5) (hf : Depth w d f) (hg : Depth w d g) :
    Depth w (d + 1) fun x => op (f x) (g x) :=
  (gate (fun a => op a.val) (hf.map fun a => (⟨a % 5, by omega⟩ : Fin 5)) hg).congr fun x => by
    simp only [Nat.mod_eq_of_lt (small x)]

end Depth

/-! ## Base three, with digits from 0 to 4 -/

/-- The number that the first `n` digits stand for. -/
def numeral (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, a i * 3 ^ i

theorem numeral_succ (a : ℕ → ℕ) (n : ℕ) : numeral a (n + 1) = numeral a n + a n * 3 ^ n := sum_range_succ ..

/-- The carry into a place depends only on the place before it. -/
def carry (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (a i + b i) / 3

theorem numeral_add (a b : ℕ → ℕ) (n : ℕ) :
    numeral (fun i => (a i + b i) % 3 + carry a b i) n + carry a b n * 3 ^ n = numeral a n + numeral b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split := congrArg (· * 3 ^ n) (Nat.mod_add_div (a n + b n) 3)
    rw [numeral_succ, numeral_succ, numeral_succ, show carry a b (n + 1) = (a n + b n) / 3 from rfl, pow_succ]
    generalize (a n + b n) % 3 = r, (a n + b n) / 3 = q, 3 ^ n = P at ih split ⊢
    linarith [show (r + 3 * q) * P = (a n + b n) * P from split]

/-- Each digit of some numeral for `v` has depth `d`. -/
def HasDigits (w : X → ι → F2) (d : ℕ) (v : X → ℕ) : Prop :=
  ∃ a : X → ℕ → ℕ, (∀ x i, a x i < 5) ∧ (∀ i, Depth w d fun x => a x i) ∧ ∀ x n, numeral (a x) n % 3 ^ n = v x % 3 ^ n

variable {v v' : X → ℕ}

theorem Depth.hasDigits (h : Depth w d v) (small : ∀ x, v x < 5) : HasDigits w d v := by
  refine ⟨fun x i => if i = 0 then v x else 0, fun x i => ?_, fun i => h.map fun a => if i = 0 then a else 0, fun x n => ?_⟩
  · by_cases hi : i = 0 <;> simp [hi, small]
  · cases n <;> simp [numeral, Nat.mod_one]

/-- Addition takes constant depth. -/
theorem HasDigits.add : HasDigits w d v → HasDigits w d v' → HasDigits w (d + 2) fun x => v x + v' x := by
  rintro ⟨a, smallA, depthA, valueA⟩ ⟨b, smallB, depthB, valueB⟩
  refine ⟨fun x i => (a x i + b x i) % 3 + carry (a x) (b x) i, fun x i => ?_, fun i => ?_, fun x n => ?_⟩
  · cases i with
    | zero => simp only [carry]; omega
    | succ i => have := smallA x i; have := smallB x i; simp only [carry]; omega
  · have carried : Depth w (d + 1) fun x => carry (a x) (b x) i := by
      cases i with
      | zero => exact .const 0
      | succ i => exact Depth.digit (fun a b => (a + b) / 3) (smallA · i) (depthA i) (depthB i)
    have kept := Depth.digit (fun a b => (a + b) % 3) (smallA · i) (depthA i) (depthB i)
    exact Depth.digit (fun a b => a + b) (fun x => by omega) kept carried
  · rw [Nat.add_mod (v x), ← valueA, ← valueB, ← Nat.add_mod, ← numeral_add, Nat.add_mul_mod_self_right]

theorem hasDigits_sum {v : κ → X → ℕ} (h : ∀ j, HasDigits w d (v j)) (k : ℕ) (s : Finset κ) (small : #s ≤ 2 ^ k) :
    HasDigits w (d + 2 * k) fun x => ∑ j ∈ s, v j x := by
  classical
  induction k generalizing s with
  | zero =>
    obtain hs | hs : #s = 0 ∨ #s = 1 := by omega
    · simpa [card_eq_zero.1 hs] using (Depth.const (w := w) (d := d) 0).hasDigits (by simp)
    · obtain ⟨j, rfl⟩ := card_eq_one.1 hs
      simpa using h j
  | succ k ih =>
    obtain ⟨half, sub, size⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    have := (ih (s \ half) (by rw [card_sdiff_of_subset sub]; omega)).add (ih half (by omega))
    simp only [sum_sdiff sub] at this
    exact this

theorem HasDigits.depth {n : ℕ} (h : HasDigits w d v) (small : ∀ x, v x < 3 ^ n) : Depth w (d + n) v := by
  obtain ⟨a, digits, depth, value⟩ := h
  have (n : ℕ) : Depth w (d + n) fun x => numeral (a x) n := by
    induction n with
    | zero => exact .const 0
    | succ n ih =>
      simp only [numeral_succ]
      exact Depth.digit (fun a b => b + a * 3 ^ n) (digits · n) ((depth n).mono (d.le_add_right n)) ih
  exact ((this n).map (· % 3 ^ n)).congr fun x => by rw [value, Nat.mod_eq_of_lt (small x)]

/-- Counting `2 ^ k` bits takes depth `3 k + 1`. -/
theorem Depth.card [Finite κ] {k : ℕ} {s : X → Finset κ} (small : Nat.card κ ≤ 2 ^ k)
    (h : ∀ j, Depth w d fun x => j ∈ s x) : Depth w (d + (3 * k + 1)) fun x => #(s x) := by
  classical
  have := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card] at small
  have bits (j : κ) : HasDigits w d fun x => if j ∈ s x then 1 else 0 :=
    (((h j).map fun p => if p then 1 else 0).congr fun x => by split_ifs <;> rfl).hasDigits fun x => by split_ifs <;> omega
  have sum : HasDigits w (d + 2 * k) fun x => #(s x) := by simpa using hasDigits_sum bits k univ small
  refine (sum.depth (n := k + 1) fun x => ?_).mono (by omega)
  exact (((s x).card_le_univ.trans small).trans (Nat.pow_le_pow_left (by omega) k)).trans_lt
    (Nat.pow_lt_pow_right (by omega) k.lt_succ_self)

end SpnFromLpn.Decoder
