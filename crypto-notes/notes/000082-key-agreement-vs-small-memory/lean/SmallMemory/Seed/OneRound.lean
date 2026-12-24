import SmallMemory.Definitions.Construction
import Shared.Probability.Basic

/-!
# One round of swap-or-not

This is the heart of the analysis of Hoang, Morris and Rogaway. We watch some cards, at most half of all, and compare two
distributions for the position of one more. Their difference is a vector `d` that has sum zero and vanishes at the watched cards.
A round averages `d` over each pair in which neither card is watched, because we do not see that pair's coin. This removes, on
average over the round key, at least a quarter of the squared length of `d`.
-/

noncomputable section
namespace SmallMemory.SwapOrNot
open Finset
variable {M : ℕ} {ι : Type}

/-- A round key, and a coin for each pair. -/
abbrev Coins (M : ℕ) := ZMod M × (ZMod M → Bool)

/-- The point at which the coin of the pair `{x, key - x}` is kept. -/
def leader (key x : ZMod M) : ZMod M := (max x.val (key - x).val : ℕ)

theorem swapOrNot_eq (key : ZMod M) (swaps : ZMod M → Bool) (x : ZMod M) :
    swapOrNot key swaps x = if swaps (leader key x) then key - x else x := rfl

@[simp] theorem leader_partner (key x : ZMod M) : leader key (key - x) = leader key x := by
  rw [leader, leader, sub_sub_cancel, max_comm]

theorem involutive (key : ZMod M) (swaps : ZMod M → Bool) : Function.Involutive (swapOrNot key swaps) := fun x => by
  by_cases h : swaps (leader key x) <;> simp [swapOrNot_eq, h]

/-- One round, as a permutation. -/
def round (c : Coins M) : Equiv.Perm (ZMod M) := (involutive c.1 c.2).toPerm

variable [NeZero M]

theorem leader_eq (key x : ZMod M) : leader key x = x ∨ leader key x = key - x := by
  rcases max_choice x.val (key - x).val with h | h <;> simp [leader, h]

/-- If neither card of a pair is watched, then the two cards have the same prospects: flipping their coin exchanges them. -/
theorem ex_partner (ψ : (ι → ZMod M) → ZMod M → ℝ) {x : ι → ZMod M} {key a : ZMod M} (free : ∀ i, x i ≠ a ∧ x i ≠ key - a) :
    ((unif (ZMod M → Bool)).ex fun s => ψ (swapOrNot key s ∘ x) (swapOrNot key s (key - a))) =
      (unif (ZMod M → Bool)).ex fun s => ψ (swapOrNot key s ∘ x) (swapOrNot key s a) := by
  let flip (s : ZMod M → Bool) := Function.update s (leader key a) !s (leader key a)
  have twice : Function.Involutive flip := fun s => by simp [flip]
  have other (i) : leader key (x i) ≠ leader key a := by
    have := free i
    rcases leader_eq key (x i) with h | h <;> rcases leader_eq key a with h' | h' <;> rw [h, h'] <;> grind
  rw [← ex_unif_comp (law_bijective twice.bijective)]
  refine Law.ex_congr _ fun s => congrArg₂ ψ (funext fun i => ?_) ?_
  · simp [swapOrNot_eq, flip, other i]
  · cases h : s (leader key a) <;> simp [swapOrNot_eq, flip, h]

/-- `d`, averaged over each pair that lies within `free`. -/
def smooth (free : Finset (ZMod M)) (key : ZMod M) (d : ZMod M → ℝ) (a : ZMod M) : ℝ :=
  if a ∈ free ∧ key - a ∈ free then (d a + d (key - a)) / 2 else d a

/-- Two sums can be compared pair by pair. -/
theorem sum_eq_of_pairs (key : ZMod M) {f g : ZMod M → ℝ} (h : ∀ a, f a + f (key - a) = g a + g (key - a)) :
    ∑ a, f a = ∑ a, g a := by
  have reflect (f : ZMod M → ℝ) : ∑ a, f (key - a) = ∑ a, f a := (Equiv.subLeft key).sum_comp f
  have := sum_congr rfl fun a (_ : a ∈ univ) => h a
  simp only [sum_add_distrib, reflect] at this
  linarith

variable {free : Finset (ZMod M)} {d : ZMod M → ℝ}

theorem sum_smooth_mul (key : ZMod M) {g : ZMod M → ℝ} (same : ∀ a ∈ free, key - a ∈ free → g (key - a) = g a) :
    ∑ a, smooth free key d a * g a = ∑ a, d a * g a := by
  refine sum_eq_of_pairs key fun a => ?_
  simp only [smooth, sub_sub_cancel, and_comm (a := key - a ∈ free)]
  split_ifs with h
  · rw [same a h.1 h.2]
    ring
  · rfl

/-- The squared length that is lost is proportional to the number of free positions. -/
theorem ex_sum_smooth_sq (total : ∑ a, d a = 0) (support : ∀ a ∉ free, d a = 0) :
    ((unif (ZMod M)).ex fun key => ∑ a, smooth free key d a ^ 2) = (1 - #free / (2 * M)) * ∑ a, d a ^ 2 := by
  let loss (a b : ZMod M) : ℝ := if a ∈ free ∧ b ∈ free then (d a - d b) ^ 2 / 4 else 0
  have one (key) : ∑ a, smooth free key d a ^ 2 = ∑ a, (d a ^ 2 - loss a (key - a)) := sum_eq_of_pairs key fun a => by
    simp only [smooth, loss, sub_sub_cancel, and_comm (a := key - a ∈ free)]
    split_ifs <;> ring
  have sum₁ : ∑ a ∈ free, d a = 0 := (sum_subset (subset_univ _) fun a _ => support a).trans total
  have sum₂ : ∑ a ∈ free, d a ^ 2 = ∑ a, d a ^ 2 := sum_subset (subset_univ _) fun a _ h => by simp [support a h]
  have all : ∑ key, ∑ a, loss a (key - a) = #free / 2 * ∑ a, d a ^ 2 :=
    calc ∑ key, ∑ a, loss a (key - a) = ∑ a, ∑ b, loss a b :=
          sum_comm.trans (sum_congr rfl fun a _ => (Equiv.subRight a).sum_comp (loss a))
      _ = ∑ a ∈ free, ∑ b ∈ free, (d a - d b) ^ 2 / 4 := by simp [loss, ite_and]
      _ = _ := by
        simp only [sub_sq, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum₁, sum₂, mul_zero]
        ring
  have pos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp only [one, sum_sub_distrib, Law.ex_sub, Law.ex_const]
  rw [ex_unif, all, ZMod.card]
  field_simp

/-- A test of the watched cards `x` and of one more card hardly depends on which free position that card has. -/
def Flat (c : ℝ) (ψ : (ι → ZMod M) → ZMod M → ℝ) : Prop :=
  ∀ (x : ι → ZMod M) (d : ZMod M → ℝ), ∑ a, d a = 0 → (∀ i, d (x i) = 0) → (∑ a, d a * ψ x a) ^ 2 ≤ c * ∑ a, d a ^ 2

theorem flat_of_abs_le_one {ψ : (ι → ZMod M) → ZMod M → ℝ} (h : ∀ x a, |ψ x a| ≤ 1) : Flat M ψ := fun x d _ _ => by
  have : ∑ a, ψ x a ^ 2 ≤ M := (sum_le_sum fun a _ => (sq_le_one_iff_abs_le_one _).2 (h x a)).trans (by simp)
  rw [mul_comm]
  exact (sum_mul_sq_le_sq_mul_sq univ d (ψ x)).trans (mul_le_mul_of_nonneg_left this (sum_nonneg fun _ _ => sq_nonneg _))

/-- **A round before the test makes it flatter by a factor of 3/4.** -/
theorem Flat.one_more_round [Fintype ι] {c : ℝ} {ψ : (ι → ZMod M) → ZMod M → ℝ} (flat : Flat c ψ) (hc : 0 ≤ c)
    (half : 2 * Fintype.card ι ≤ M) :
    Flat (c * (3 / 4)) fun x a => (unif (Coins M)).ex fun r => ψ (round r ∘ x) (round r a) := fun x d total watched => by
  let free := (univ.image x)ᶜ
  have mem {a} : a ∈ free ↔ ∀ i, x i ≠ a := by simp [free]
  let test (r : Coins M) := ∑ a, smooth free r.1 d a * ψ (round r ∘ x) (round r a)
  have averaged : (unif (Coins M)).ex test =
      ∑ a, d a * (unif (Coins M)).ex fun r => ψ (round r ∘ x) (round r a) := by
    simp only [← Law.ex_const_mul, ← Law.ex_sum, ex_unif_pair]
    refine Law.ex_congr _ fun key => ?_
    simp only [test, Law.ex_sum, Law.ex_const_mul]
    exact sum_smooth_mul key fun a ha hb => ex_partner ψ fun i => ⟨mem.1 ha i, mem.1 hb i⟩
  have moved (r : Coins M) : test r ^ 2 ≤ c * ∑ a, smooth free r.1 d a ^ 2 := by
    have := flat (round r ∘ x) fun a => smooth free r.1 d ((round r).symm a)
    rw [← Equiv.sum_comp (round r), ← Equiv.sum_comp (round r) fun a => smooth free r.1 d ((round r).symm a) * ψ (round r ∘ x) a,
      Equiv.sum_comp (round r).symm fun a => smooth free r.1 d a ^ 2] at this
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    refine this (by simpa [total] using sum_smooth_mul (free := free) (d := d) r.1 (g := fun _ => 1) fun _ _ _ => rfl) fun i => ?_
    rw [smooth, ite_eq_right fun h => mem.1 h.1 i rfl, watched]
  have many : (M : ℝ) ≤ 2 * #free := by
    have : #(univ.image x) ≤ Fintype.card ι := card_image_le
    have : #free = M - #(univ.image x) := by rw [card_compl, ZMod.card]
    exact_mod_cast (by omega : M ≤ 2 * #free)
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have quarter : 1 / 4 ≤ (#free : ℝ) / (2 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [← averaged, mul_assoc]
  calc (unif (Coins M)).ex test ^ 2 ≤ (unif (Coins M)).ex fun r => c * ∑ a, smooth free r.1 d a ^ 2 :=
        (Law.ex_sq_le _ _).trans (Law.ex_mono _ moved)
    _ = c * ((1 - #free / (2 * M)) * ∑ a, d a ^ 2) := by
      simp only [ex_unif_pair, Law.ex_const, Law.ex_const_mul]
      rw [ex_sum_smooth_sq total fun a ha => ?_]
      obtain ⟨i, rfl⟩ : ∃ i, x i = a := by simpa [mem] using ha
      exact watched i
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)) hc

end SmallMemory.SwapOrNot
