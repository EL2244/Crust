import TwoWeak.Background.Factors
import TwoWeak.Shuffle.SwapOrNot

/-!
# One card spreads over the free positions

This is the argument of Hoang, Morris and Rogaway. The directions are drawn from a subspace `W`, and the cards in `A`, which fill
at least half of `W`, are not watched. When two of them are paired, their coins are unknown, so any weights on these cards may be
averaged over the pairs. Each round then shrinks the variance of the weights by a quarter.
-/

noncomputable section
namespace TwoWeak.Shuffle
open Equiv Finset
variable {n : ℕ} {A : Finset (Block n)} {W : AddSubgroup (Block n)} {π π' : Perm (Block n)} {K x y y' : Block n}
  {w : Block n → ℝ}

/-- The shuffle with the given directions and uniform coins. -/
def shuffled : List (Block n) → Law (Perm (Block n))
  | [] => .pure 1
  | K :: l => (unif (Block n → Bool)).bind fun F => (shuffled l).map (· * swapOrNot K F)

/-- `f` depends only on the positions of the cards outside `A`. -/
def IsBlindTo (A : Set (Block n)) (f : Perm (Block n) → ℝ) : Prop :=
  ∀ π π' : Perm (Block n), (∀ z ∉ A, π z = π' z) → f π = f π'

/-- If `x` is the only card of `A` that `f` watches, then after the swap it is `y`. -/
theorem IsBlindTo.relabel {f : Perm (Block n) → ℝ} (blind : IsBlindTo (A \ {x}) f) (hy : y ∈ A) (hy' : y' ∈ A)
    (agree : ∀ z ∉ A, π z = π' z) (same : π y = π' y') : f (π * swap x y) = f (π' * swap x y') :=
  blind _ _ fun z hz => by
    obtain rfl | ne := eq_or_ne z x
    · simpa using same
    · have out : z ∉ A := fun h => hz ⟨h, ne⟩
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne ne fun e => out (e ▸ hy),
        swap_apply_of_ne_of_ne ne fun e => out (e ▸ hy'), agree z out]

/-- The card of `A` with which `y` is paired in the direction `K`, or `y` itself if there is none. -/
def partner (A : Finset (Block n)) (π : Perm (Block n)) (K y : Block n) : Block n :=
  if π.symm (π y + K) ∈ A then π.symm (π y + K) else y

/-- Being partners is mutual. -/
theorem sum_partner (g : Block n → Block n → ℝ) : ∑ y ∈ A, g (partner A π K y) y = ∑ y ∈ A, g y (partner A π K y) := by
  have mem (y) (hy : y ∈ A) : partner A π K y ∈ A := by unfold partner; split_ifs <;> assumption
  have twice (y) (hy : y ∈ A) : partner A π K (partner A π K y) = y := by
    by_cases h : π.symm (π y + K) ∈ A <;> simp [partner, h, hy]
  exact sum_nbij' _ _ mem mem twice twice fun y hy => by rw [twice y hy]

/-- The weights after averaging over the pairs. -/
def averaged (A : Finset (Block n)) (π : Perm (Block n)) (K : Block n) (w : Block n → ℝ) (y : Block n) : ℝ :=
  (w y + w (partner A π K y)) / 2

theorem sum_averaged_mul {m : Block n → ℝ} (even : ∀ y ∈ A, m (partner A π K y) = m y) :
    ∑ y ∈ A, averaged A π K w y * m y = ∑ y ∈ A, w y * m y := by
  have moved : ∑ y ∈ A, w (partner A π K y) * m y = ∑ y ∈ A, w y * m y :=
    (sum_partner fun a b => w a * m b).trans (sum_congr rfl fun y hy => by rw [even y hy])
  simp only [averaged, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib, moved]
  ring

theorem sum_averaged_sq :
    ∑ y ∈ A, averaged A π K w y ^ 2 = ∑ y ∈ A, w y ^ 2 - (∑ y ∈ A, (w y - w (partner A π K y)) ^ 2) / 4 := by
  have each (y) : averaged A π K w y ^ 2 = (w y ^ 2 + w (partner A π K y) ^ 2) / 2 - (w y - w (partner A π K y)) ^ 2 / 4 := by
    rw [averaged]; ring
  simp only [each, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_partner fun a _ => w a ^ 2]
  ring

theorem card_le_two_pow (A : Finset (Block n)) : (A.card : ℝ) ≤ 2 ^ n := by exact_mod_cast A.card_le_univ.trans_eq (by simp)

/-- A round in a direction of `W` moves no card into or out of `W`. -/
theorem swapOrNot_mem (hK : K ∈ W) (F : Block n → Bool) : swapOrNot K F x ∈ W ↔ x ∈ W := by
  rw [swapOrNot_apply]
  split_ifs
  exacts [Iff.rfl, W.add_mem_cancel_right hK]

/-- A list of `r` independent uniform directions in `W`. -/
def directions (W : AddSubgroup (Block n)) (r : ℕ) : Law (List (Block n)) := factors (fun _ => (unif W).map (↑)) r

variable (half : Nat.card W ≤ 2 * A.card)
include half

/-- A round in a random direction shrinks the variance of the weights by a quarter. -/
theorem ex_sum_averaged_sq_le (inside : ∀ y ∈ A, π y ∈ W) (total : ∑ y ∈ A, w y = 0) :
    ((unif W).ex fun K => ∑ y ∈ A, averaged A π K w y ^ 2) ≤ 3 / 4 * ∑ y ∈ A, w y ^ 2 := by
  classical
  have meets (y) (hy : y ∈ A) : ∑ y' ∈ A, (w y - w y') ^ 2 ≤ ∑ K : W, (w y - w (partner A π K y)) ^ 2 := by
    have sub : A.map (π.trans (Equiv.addRight (π y))).toEmbedding ⊆ univ.filter (· ∈ W) := fun K hK => by
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hK
      simpa using W.add_mem (inside y' hy') (inside y hy)
    rw [← sum_subtype (univ.filter (· ∈ W)) (by simp) fun K => (w y - w (partner A π K y)) ^ 2]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    rw [sum_map]
    exact sum_le_sum fun y' hy' => by simp [partner, add_comm (π y), hy']
  have pairs : ∑ y ∈ A, ∑ y' ∈ A, (w y - w y') ^ 2 = 2 * A.card * ∑ y ∈ A, w y ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, total, sum_const, nsmul_eq_mul, mul_zero]
    ring
  have gain : ∑ y ∈ A, w y ^ 2 ≤ (unif W).ex fun K => ∑ y ∈ A, (w y - w (partner A π K y)) ^ 2 := by
    rw [ex_unif, le_div_iff₀' (by positivity), sum_comm, Fintype.card_eq_nat_card]
    refine le_trans ?_ (pairs.ge.trans (sum_le_sum meets))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast half) (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [sum_averaged_sq, Law.ex_sub, Law.ex_const, Law.ex_div_const]
  linarith

/-- After `r` rounds, a test that watches one card `y` of `A` hardly notices which: its acceptance probability has little
correlation with any large weights `w y` of sum zero. The test may depend on the directions. -/
theorem spreading (r : ℕ) {f : List (Block n) → Perm (Block n) → ℝ} (blind : ∀ l, IsBlindTo (A \ {x}) (f l))
    (range : ∀ l π, f l π ∈ Set.Icc 0 1) (inside : ∀ y ∈ A, π y ∈ W) (total : ∑ y ∈ A, w y = 0) :
    ∑ y ∈ A, w y * ((directions W r).ex fun l => (shuffled l).ex fun σ => f l (σ * π * swap x y)) ≤
      (3 / 4) ^ r * ∑ y ∈ A, w y ^ 2 + A.card := by
  induction r generalizing f π w with
  | zero =>
    have each (y) (_ : y ∈ A) : w y * f [] (π * swap x y) ≤ w y ^ 2 + 1 := by
      obtain ⟨low, high⟩ := range [] (π * swap x y)
      linarith [sq_nonneg (w y - f [] (π * swap x y) / 2), pow_le_one₀ (n := 2) low high]
    simpa [directions, shuffled, sum_add_distrib] using sum_le_sum each
  | succ r ih =>
    let m (K : Block n) (F : Block n → Bool) (y : Block n) : ℝ :=
      (directions W r).ex fun l => (shuffled l).ex fun σ => f (K :: l) (σ * (swapOrNot K F * π) * swap x y)
    have first (y) : ((directions W (r + 1)).ex fun l => (shuffled l).ex fun σ => f l (σ * π * swap x y)) =
        (unif W).ex fun K => (unif _).ex (m K · y) := by
      simp only [m, directions, factors_succ, shuffled, Law.ex_bind, Law.ex_map, mul_assoc]
      exact Law.ex_congr _ fun K => Law.ex_comm _ _ _
    -- Turning over the coin of a pair of unwatched cards exchanges their roles.
    have even (K) (y) (hy : y ∈ A) : (unif _).ex (m K · (partner A π K y)) = (unif _).ex (m K · y) := by
      unfold partner
      split_ifs with paired
      · refine Eq.trans (Law.ex_congr _ fun F => ?_) (ex_unif_equiv (Equiv.addRight fun z => decide (z = π y)) _)
        change _ = m K (fun z => F z ^^ decide (z = π y)) y
        simp only [m, swapOrNot_turn]
        refine Law.ex_congr _ fun l => Law.ex_congr _ fun σ => (blind _).relabel paired hy (fun z out => ?_) (by simp)
        have fixed : swap (π y) (π y + K) (π z) = π z :=
          swap_apply_of_ne_of_ne (fun e => out (π.injective e ▸ hy)) fun e => out (by simpa [← e] using paired)
        simp only [Perm.mul_apply, fixed]
      · rfl
    have round (K) (hK : K ∈ W) :
        ∑ y ∈ A, w y * (unif _).ex (m K · y) ≤ (3 / 4) ^ r * ∑ y ∈ A, averaged A π K w y ^ 2 + A.card := by
      rw [← sum_averaged_mul (m := fun y => (unif _).ex (m K · y)) (even K)]
      simp only [← Law.ex_const_mul (unif (Block n → Bool)), ← Law.ex_sum]
      refine Law.ex_le_const _ fun F => ih (fun l => blind (K :: l)) (fun l => range (K :: l)) (fun y hy => ?_) ?_
      · exact (swapOrNot_mem hK F).2 (inside y hy)
      · simpa [total] using sum_averaged_mul (A := A) (π := π) (K := K) (w := w) (m := fun _ => 1) fun _ _ => rfl
    simp only [first, ← Law.ex_const_mul (unif W), ← Law.ex_sum]
    refine ((unif W).ex_mono fun K => round K K.2).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, pow_succ, mul_assoc]
    gcongr
    exact ex_sum_averaged_sq_le half inside total

/-- The watched card can be exchanged for a random card of `A`. -/
theorem exchange (sub : ∀ y ∈ A, y ∈ W) (nonempty : A.Nonempty) (hx : x ∈ A) (s : ℕ) {f : List (Block n) → Perm (Block n) → ℝ}
    (blind : ∀ l, IsBlindTo (A \ {x}) (f l)) (range : ∀ l π, f l π ∈ Set.Icc 0 1) :
    ((directions W (5 * s)).ex fun l => (shuffled l).ex (f l)) ≤
      ((directions W (5 * s)).ex fun l => (shuffled l).ex fun σ => (unifOn A nonempty).ex fun y => f l (σ * swap x y)) +
        (2 ^ n + 1) / 2 ^ s := by
  let accepts (y : Block n) : ℝ := (directions W (5 * s)).ex fun l => (shuffled l).ex fun σ => f l (σ * swap x y)
  -- The weights are the difference between the card `x` and a random card, magnified by `2 ^ s`.
  let v (y : Block n) : ℝ := (if y = x then 1 else 0) - 1 / A.card
  have weighted (g : Block n → ℝ) : ∑ y ∈ A, v y * g y = g x - (∑ y ∈ A, g y) / A.card := by
    simp [v, sub_mul, sum_sub_distrib, hx, ← mul_sum, div_eq_inv_mul]
  have total : ∑ y ∈ A, v y = 0 := by simpa [nonempty.card_pos.ne'] using weighted fun _ => 1
  have small : ∑ y ∈ A, v y ^ 2 ≤ 1 := by
    simp only [sq, weighted, total]
    simp [v]
  have decay : (3 / 4 : ℝ) ^ (5 * s) * (2 ^ s) ^ 2 ≤ 1 := by
    rw [pow_mul, ← pow_mul 2, mul_comm s, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have spread := spreading half (5 * s) (π := 1) (w := fun y => 2 ^ s * v y) blind range sub
    (by rw [← mul_sum, total, mul_zero])
  simp only [mul_one, mul_assoc (2 ^ s : ℝ), mul_pow, ← mul_sum] at spread
  have gap : accepts x - (unifOn A nonempty).ex accepts ≤ (2 ^ n + 1) / 2 ^ s := by
    rw [le_div_iff₀' (by positivity), ex_unifOn, ← weighted]
    linarith [mul_le_one₀ decay (sum_nonneg fun y _ => sq_nonneg (v y)) small, card_le_two_pow A]
  simp only [accepts, swap_self, Law.ex_comm (unifOn A _)] at gap
  exact sub_le_iff_le_add'.1 gap

end TwoWeak.Shuffle
