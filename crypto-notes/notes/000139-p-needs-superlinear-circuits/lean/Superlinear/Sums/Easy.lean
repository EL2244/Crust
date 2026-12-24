import Superlinear.Sums.InvariantSums

/-! # Easy functions: the bookkeeping of one halving

Halving rewrites a sum many times. On the way it guesses auxiliary bits, distinguishes cases, pulls out powers of two
and makes small errors. The paper carries all of this forwards, in the constraints and the exponent of an invariant
network (Definitions 10.3, 10.4 and 10.6), and converts it into gates at the very end.

We argue backwards instead. Fix the goal, a `Budget`, and call a function *easy* if it meets the goal: it splits into a
few small invariant sums. Each of the moves above leads from easy functions to easy functions at a small cost, and the
table names the rule for each. A step of the halving then reads "if all networks of the new kind are easy, so are those
of the old kind", and a network need not carry any bookkeeping.

| move                         | rule                                                 |
|------------------------------|------------------------------------------------------|
| pass to fewer sites          | `Easy.of_restrict`                                   |
| guess auxiliary bits         | `Easy.sum`                                           |
| constrain them, attach signs | `Easy.mul`                                           |
| make a tiny error            | `Easy.approx`                                        |
| distinguish two cases        | `Easy.add`; `Easy.cases` in `Counters`               |
| pull out a power of two      | `Easy.div_two_pow`; `Easy.mul_two_pow` in `Counters` |
| arrive at the goal           | `Easy.of_count`                                      |
-/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- What one halving aims at. -/
structure Budget where
  /-- The pieces are to have `2 ^ k` sites. -/
  k : ℕ
  /-- The total size of a piece, apart from bookkeeping. -/
  size : ℕ
  /-- Each approximation that is made on the way has an error of at most `2 ^ (-accuracy)`. -/
  accuracy : ℕ
  /-- Bookkeeping is measured in multiples of `unit` gates. This will be chosen far below `size` and `accuracy`. -/
  unit : ℕ
  /-- The sum that is halved has scales of `w` bits. On the way, scales and counters have `2 * w` bits, so that they
  never overflow. -/
  w : ℕ
  unit_pos : 0 < unit
  w_pos : 0 < w

/-- There are so few sites `G` that each of them can afford to read a counter from every other. -/
def Budget.Allows (t : Budget) (G : Type) [Fintype G] : Prop := t.w * Fintype.card G * Fintype.card G ≤ t.unit

variable {G K Δ Δ' γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Strings γ] [Fintype γ]

/-- On the data with the property `P`, the function `F` meets the budget `t` with `g` units of bookkeeping.

To know a number modulo 1 is not to know its half modulo 1. So we ask that `F / 2 ^ τ` split into invariant sums for
every `τ`, which the pieces read as a further input. The one number `g` accounts for all that has been spent so far:
* there are at most `g` pieces;
* each is larger than `t.size` by at most `g` units;
* the error has been at most doubled for each gate in these units;
* `τ` has to stay `g * 2 ^ t.w` below the end of its range, as the pieces may add this much to it. -/
def Easy (t : Budget) (A : Translations G Δ) (g : ℕ) (P : Δ → Prop) (F : Δ → ℝ) : Prop :=
  Splits (IsInvariantSum (A.prod (common G (Word (2 * t.w)))) (2 * t.w) t.k (t.size + g * t.unit))
    (m := g)
    (ε := 2 ^ (g * t.unit) / 2 ^ t.accuracy)
    (P := fun p => P p.1 ∧ num p.2 + g * 2 ^ t.w < 2 ^ (2 * t.w))
    (F := fun p => F p.1 / 2 ^ num p.2)

/-! ## Spending more units -/

namespace Budget
variable (t : Budget) {g g' n τ : ℕ}

theorem size_mono (le : g ≤ g' := by omega) : t.size + g * t.unit ≤ t.size + g' * t.unit := by gcongr

theorem room_mono (room : τ + g' * 2 ^ t.w < 2 ^ (2 * t.w)) (le : g ≤ g' := by omega) :
    τ + g * 2 ^ t.w < 2 ^ (2 * t.w) := lt_of_le_of_lt (by gcongr) room

theorem error_mono (le : g ≤ g' := by omega) :
    (2 : ℝ) ^ (g * t.unit) / 2 ^ t.accuracy ≤ 2 ^ (g' * t.unit) / 2 ^ t.accuracy := by gcongr; norm_num

/-- Units that pay for `n` gates also pay for a factor `2 ^ n` in the error. -/
theorem error_magnified (cost : n ≤ g' * t.unit) :
    (2 : ℝ) ^ n * (2 ^ (g * t.unit) / 2 ^ t.accuracy) ≤ 2 ^ ((g + g') * t.unit) / 2 ^ t.accuracy := by
  rw [← mul_div_assoc, ← pow_add, Nat.add_mul]
  gcongr 2 ^ ?_ / _
  exacts [one_le_two, by omega]

theorem error_doubled : (2 : ℝ) ^ (g * t.unit) / 2 ^ t.accuracy + 2 ^ (g * t.unit) / 2 ^ t.accuracy ≤
    2 ^ ((g + 1) * t.unit) / 2 ^ t.accuracy :=
  le_trans (le_of_eq (by ring)) (t.error_magnified (n := 1) (g := g) (by have := t.unit_pos; omega))

end Budget

/-! ## The rules -/

namespace Easy
variable {t : Budget} {A : Translations G Δ} {g g' s : ℕ} {P P' : Δ → Prop} {F F' : Δ → ℝ}

/-- We may spend more, pass to a smaller set `P'` of data, and change the function outside this set. -/
theorem weaken (h : Easy t A g P F) (le : g ≤ g') (same : ∀ δ, P' δ → P δ ∧ F' δ = F δ) : Easy t A g' P' F' := by
  refine Splits.map h id (fun _ _ _ => rfl) le (fun S piece => piece.mono t.size_mono) fun S near p hp => ?_
  obtain ⟨holds, equal⟩ := same _ hp.1
  show NearModOne _ (F' p.1 / _) _
  rw [equal]
  exact (near p ⟨holds, t.room_mono hp.2⟩).mono t.error_mono

theorem mono (h : Easy t A g P F) (le : g ≤ g') : Easy t A g' P F := h.weaken le fun _ h => ⟨h, rfl⟩

/-- It is enough to be easy over a subgroup of the sites. -/
theorem of_restrict {β : K →+ G} (injective : Function.Injective β) (h : Easy t (A.restrict β) g P F) :
    Easy t A g P F :=
  Splits.mono h (fun _ piece => .of_restrict injective piece) le_rfl le_rfl

/-- A sum of two easy functions has twice as many pieces and twice the error. -/
theorem add (h : Easy t A g P F) (h' : Easy t A g P F') : Easy t A (2 * g + 1) P fun δ => F δ + F' δ := by
  refine (Splits.add h h').map id (fun _ _ _ => rfl) (by omega) (fun S piece => piece.mono t.size_mono)
    fun S near p hp => ?_
  show NearModOne _ ((F p.1 + F' p.1) / _) _
  rw [add_div]
  exact (near p ⟨hp.1, t.room_mono hp.2⟩).mono (t.error_doubled.trans t.error_mono)

/-- A tiny error does no harm. -/
theorem approx (h : Easy t A g P F) (close : ∀ δ, |F' δ - F δ| ≤ 1 / 2 ^ t.accuracy) : Easy t A (g + 1) P F' := by
  refine Splits.map h id (fun _ _ _ => rfl) (by omega) (fun S piece => piece.mono t.size_mono) fun S near p hp => ?_
  have scaled : |F' p.1 / 2 ^ num p.2 - F p.1 / 2 ^ num p.2| ≤ 2 ^ (g * t.unit) / 2 ^ t.accuracy :=
    calc _ = |F' p.1 - F p.1| / 2 ^ num p.2 := by
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ num p.2)]
      _ ≤ |F' p.1 - F p.1| := div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
      _ ≤ 1 / 2 ^ t.accuracy := close _
      _ ≤ _ := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  exact ((NearModOne.of_abs scaled).trans (near p ⟨hp.1, t.room_mono hp.2⟩)).mono t.error_doubled

variable [Fintype G] [DecidableEq G]

/-- Multiplying by an array count `C` whose total size is at most `g'` units. Where `C` vanishes, nothing needs to be
known about `F`, so this is how constraints on auxiliary bits are imposed. -/
theorem mul {C : Δ → ℝ} (h : Easy t A g P F) (hC : IsArrayCount A C s)
    (cost : (s + 4) * Fintype.card G ≤ g' * t.unit) :
    Easy t A (g + g') (fun δ => C δ ≠ 0 → P δ) fun δ => C δ * F δ := by
  have factor : IsArrayCount (A.prod (common G (Word (2 * t.w)))) (fun p => C p.1) s :=
    hC.comp (Circ.fst Circ.id) fun _ _ => rfl
  refine Splits.map h (fun S p => C p.1 * S p) (fun _ _ _ => mul_add ..) (by omega)
    (fun S piece => (piece.mul factor).mono (by rw [Nat.add_mul g]; omega)) fun S near p hp => ?_
  show NearModOne _ (C p.1 * F p.1 / _) _
  by_cases zero : C p.1 = 0
  · exact (NearModOne.of_eq (by simp [zero])).mono (by positivity)
  rw [mul_div_assoc]
  exact ((near p ⟨hp.1 zero, t.room_mono hp.2⟩).mul (hC.height p.1)).mono
    (t.error_magnified (by rw [Nat.add_mul] at cost; omega))

/-- Summing over an array of auxiliary bits, at most `g'` units of them in all. -/
theorem sum {P : Δ × (G → γ) → Prop} {F : Δ × (G → γ) → ℝ} (h : Easy t (A.withArray γ) g P F)
    (cost : len γ * Fintype.card G ≤ g' * t.unit) :
    Easy t A (g + g') (fun δ => ∀ Y, P (δ, Y)) fun δ => ∑ Y, F (δ, Y) := by
  refine Splits.map h (fun S p => ∑ Y, S ((p.1, Y), p.2)) (fun _ _ _ => sum_add_distrib) (by omega)
    (fun S piece => ?_) fun S near p hp => ?_
  · have reordered := piece.comp (B := (A.prod (common G (Word (2 * t.w)))).withArray γ) (t := 0)
      (g := fun p => ((p.1.1, p.2), p.1.2)) (by gates) fun _ _ => rfl
    exact reordered.sum.mono (by rw [Nat.add_mul g]; omega)
  show NearModOne _ ((∑ Y, F (p.1, Y)) / _) _
  rw [Finset.sum_div]
  refine (NearModOne.sum fun Y => near ((p.1, Y), p.2) ⟨hp.1 Y, t.room_mono hp.2⟩).mono ?_
  rw [card_strings, len_fun, Nat.cast_pow, Nat.cast_ofNat]
  exact t.error_magnified (by rwa [Nat.mul_comm])

/-- From the data and the scale for `F'`, every site computes data and a scale at which the easy function `F` has the
same value modulo 1. The circuit `f` that does so must keep the scale within its range. -/
theorem transform {B : Translations G Δ'} {P' : Δ' → Prop} {F' : Δ' → ℝ} (h : Easy t A g P F)
    (f : Δ' × Word (2 * t.w) → Δ × Word (2 * t.w)) (circuit : HasCirc f s) (cost : s * Fintype.card G ≤ g' * t.unit)
    (commutes : ∀ a p, f (B.act a p.1, p.2) = (A.act a (f p).1, (f p).2))
    (same : ∀ p, P' p.1 → num p.2 + (g + g') * 2 ^ t.w < 2 ^ (2 * t.w) →
      (P (f p).1 ∧ num (f p).2 + g * 2 ^ t.w < 2 ^ (2 * t.w)) ∧
      NearModOne 0 (F' p.1 / 2 ^ num p.2) (F (f p).1 / 2 ^ num (f p).2)) :
    Easy t B (g + g') P' F' := by
  refine Splits.map h (fun S p => S (f p)) (fun _ _ _ => rfl) (by omega)
    (fun S piece => (piece.comp circuit commutes).mono (by rw [Nat.add_mul]; omega)) fun S near p hp => ?_
  obtain ⟨inRange, sameValue⟩ := same p hp.1 hp.2
  exact (sameValue.trans (near _ inRange)).mono ((zero_add _).trans_le t.error_mono)

/-- Dividing by a power of two moves the scale up. -/
theorem div_two_pow (h : Easy t A g P F) (few : t.Allows G) {e : ℕ} (he : e ≤ g' * 2 ^ t.w) :
    Easy t A (g + (g' + 10)) P fun δ => F δ / 2 ^ e := by
  have counters : t.w * Fintype.card G ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few
  have adder : HasCirc (fun p : Δ × Word (2 * t.w) => (p.1, bin (2 * t.w) (num p.2 + e))) (10 * t.w) := by gates
  refine h.transform _ adder (by linarith [Nat.zero_le (g' * t.unit)]) (fun _ _ => rfl) fun p hp room => ?_
  simp only [Nat.add_mul] at room
  simp only [num_bin (by omega : num p.2 + e < 2 ^ (2 * t.w))]
  exact ⟨⟨hp, by omega⟩, .of_eq (by rw [pow_add, div_div, mul_comm ((2 : ℝ) ^ e)])⟩

/-- An array count with the number of sites and the total size that the budget aims at is easy. There is one piece,
whose count is `F` at the scale that is asked for and 0 at all others. -/
theorem of_count {β : Word t.k →+ G} (injective : Function.Injective β) (few : t.Allows G)
    (h : IsArrayCount (A.restrict β) F s) (small : s * 2 ^ t.k ≤ t.size) : Easy t A 6 (fun _ => True) F := by
  let B := ((A.prod (common G (Word (2 * t.w)))).restrict β).prod (common _ (Word (2 * t.w)))
  have sameScale := IsArrayCount.test B (P := fun p => p.2 = p.1.2) (s := 4 * t.w) (by gates)
  have count : IsArrayCount B (fun p => F p.1.1) s := h.comp (Circ.fst (Circ.fst Circ.id)) fun _ _ => rfl
  have cost : t.w * 2 ^ t.k ≤ t.unit :=
    calc _ ≤ t.w * Fintype.card G := Nat.mul_le_mul_left _ (two_pow_le_card injective)
      _ ≤ t.unit := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few
  have piece : IsInvariantSum (A.prod (common G (Word (2 * t.w)))) (2 * t.w) t.k (t.size + 6 * t.unit)
      fun p => F p.1 / 2 ^ num p.2 :=
    ⟨β, _, _, injective, by linarith [Nat.le_mul_of_pos_left (2 ^ t.k) t.w_pos], sameScale.mul count,
      fun p => by simp [B, mul_div_assoc]⟩
  exact (Splits.single piece fun _ _ => .of_eq rfl).mono (m' := 6) (ε' := 2 ^ (6 * t.unit) / 2 ^ t.accuracy)
    (fun _ h => h) (by omega) (by positivity)

end Easy
end Superlinear
