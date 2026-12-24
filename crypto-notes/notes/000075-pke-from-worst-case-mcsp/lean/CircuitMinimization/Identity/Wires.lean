import CircuitMinimization.Identity.Grid
import CircuitMinimization.Identity.Grouping
import CircuitMinimization.Identity.Shift

/-! # All the wires, as a short sum of products

Every cut of the layout into slices cuts almost all of its arcs. Nevertheless the condition that all arcs are consistent is a sum of few
products, each of which has one factor for each slice in some direction. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

variable {Q J n₀ : ℕ} (w : ℕ)

/-- A bundle of parallel arcs, one out of every cell, is given by their offset and their number. -/
abbrev Bundle (Q J n₀ : ℕ) : Type := Cell Q J × Fin n₀

def bundle (a : Arc Q J n₀) : Bundle Q J n₀ := (a.2.1 + a.1, a.2.2)

/-- The bit that each cell sends along a bundle. -/
def sent (α : End Q J n₀ → F2) (b : Bundle Q J n₀) (c : Cell Q J) : F2 := α (tail (c, c + b.1, b.2))

/-- For each bundle, the part of low rank in what the cells should receive. -/
def lowRank (α : End Q J n₀ → F2) (b : Bundle Q J n₀) : Cell Q J → F2 := remainder b.1 w (sent α b)

/-- The term that hops in the directions T, in the check on the arc a. The parts of low rank are given as z. -/
def term (z : Bundle Q J n₀ → Cell Q J → F2) (a : Arc Q J n₀) (T : Finset (Fin Q)) (α : End Q J n₀ → F2) : F2 :=
  weight w T * sent α (bundle a) (a.2.1 + hop (bundle a).1 T) + if T = ∅ then z (bundle a) a.2.1 + α (head a) + 1 else 0

theorem sum_term (a : Arc Q J n₀) (α : End Q J n₀ → F2) :
    ∑ T, term w (lowRank w α) a T α = if α (head a) = α (tail a) then 1 else 0 := by
  have arrives : α (tail a) = sent α (bundle a) (a.2.1 + (bundle a).1) := by
    simp only [sent, bundle]
    rw [LinearBits.add_add_cancel_right, LinearBits.add_add_cancel_left]
  rw [F2.ite_eq, arrives, shift_eq (bundle a).1 w (sent α (bundle a))]
  simp only [term, lowRank, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- A term is computed in the slice of the tail if it hops across the cut, and in the slice of the head if it does not. -/
theorem local_term (z : Bundle Q J n₀ → Cell Q J → F2) (q : Fin Q) (a : Arc Q J n₀) (T : Finset (Fin Q)) :
    Local (fun e : End Q J n₀ => e.1 q) (if q ∈ T then a.1 q else a.2.1 q) (term w z a T) := fun α α' same => by
  refine congrArg₂ (· + ·) (congrArg _ (same _ ?_)) ?_
  · by_cases mem : q ∈ T
    · simp only [Set.mem_ofPred, tail, hop, bundle, Pi.add_apply, ite_eq_left mem, LinearBits.add_add_cancel_left]
    · simp only [Set.mem_ofPred, tail, hop, Pi.add_apply, ite_eq_right mem, add_zero]
  · split_ifs with stays
    · rw [same (head a) (by simp [head, stays])]
    · rfl

/-- Each slice can compute its share of the parts of low rank. -/
theorem sum_shares (q : Fin Q) (α : End Q J n₀ → F2) :
    ∑ g : V J, lowRank w (fun e => if e.1 q = g then α e else 0) = lowRank w α := by
  funext b
  rw [Finset.sum_apply]
  refine (map_sum (remainder b.1 w) _ _).symm.trans (congrArg _ (funext fun c => ?_))
  rw [Finset.sum_apply]
  simp only [sent, sum_ite_eq, mem_univ, ite_true]

/-- The terms of one direction form a short sum. We guess the shares of the parts of low rank, the arcs that hop in this direction, and
the traffic in each slice. -/
theorem isShortSum_direction [Nonempty (Fin Q)] {r θ : ℕ} (rank : ∀ γ : Cell Q J, #(univ.image (remainder γ w)) ≤ 2 ^ r)
    (enough : w * arcs Q J n₀ / Q ≤ θ) (q : Fin Q) :
    IsShortSum (fun e : End Q J n₀ => e.1 q)
      (2 ^ (r * Fintype.card (Bundle Q J n₀) * 2 ^ J) *
        (#{C : Finset (Arc Q J n₀) | #C ≤ θ} * (arcs Q J n₀ + 1) ^ (Q * 2 ^ J)))
      fun α => part (term w (lowRank w α)) q α := by
  have given (z : V J → Bundle Q J n₀ → Cell Q J → F2) := isShortSum_part (φ := term w (∑ g, z g)) (w := w) (θ := θ) q
    (fun a => a.1 q) (fun a => a.2.1 q)
    (fun a T α long => by
      rw [term, weight_eq_zero w long, zero_mul, zero_add, ite_eq_right]
      rintro rfl
      simp at long)
    (local_term w _ q) (by rwa [card_arc, Fintype.card_fin])
  refine (IsShortSum.guess (Fintype.piFinset fun b : Bundle Q J n₀ => univ.image (remainder b.1 w))
    (fun g α => lowRank w fun e => if e.1 q = g then α e else 0)
    (fun g α α' same => congrArg (lowRank w) (funext fun e => by split_ifs with here; exacts [same e here, rfl]))
    (fun g α => Fintype.mem_piFinset.2 fun b => mem_image_of_mem _ (mem_univ _)) given).congr ?_ fun α => by rw [sum_shares]
  rw [card_arc, Fintype.card_fin, show Fintype.card (V J) = 2 ^ J by simp, Fintype.card_piFinset, pow_mul 2, pow_mul 2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (prod_le_pow_card _ _ _ fun b _ => rank b.1) _)

/-! ## Counting the products -/

theorem pow_le_two_rpow {x k : ℕ} {y : ℝ} (pos : 0 < x) (h : k * Real.logb 2 x ≤ y) : ((x ^ k : ℕ) : ℝ) ≤ 2 ^ y := by
  rw [← Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 (Nat.pow_pos pos)), Nat.cast_pow, Real.logb_pow]
  exact h

/-- There are at most (4Q)^θ ways to choose at most θ out of Qθ things. -/
theorem card_small_sets {W : Type} [Fintype W] {θ : ℕ} (pos : 0 < Q) (h : Fintype.card W ≤ Q * θ) :
    #{C : Finset W | #C ≤ θ} ≤ (4 * Q) ^ θ := by
  have posQ : (0 : ℝ) < Q := Nat.cast_pos.2 pos
  have binomial := Fintype.prod_add (R := ℝ) (fun _ : W => (Q : ℝ)⁻¹) fun _ => 1
  simp only [prod_const, one_pow, mul_one, card_univ] at binomial
  rw [← Nat.cast_le (α := ℝ), natCast_card_filter]
  calc _ ≤ ∑ C : Finset W, (Q : ℝ)⁻¹ ^ #C * (Q : ℝ) ^ θ := sum_le_sum fun C _ => by
        split_ifs with small
        · rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos posQ _), one_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.2 pos) small
        · positivity
    _ ≤ Real.exp (Q : ℝ)⁻¹ ^ (Q * θ) * (Q : ℝ) ^ θ := by
        rw [← sum_mul, ← binomial]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans
          (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) h)
    _ ≤ _ := by
        rw [pow_mul, ← Real.exp_nat_mul, mul_inv_cancel₀ posQ.ne', ← mul_pow]
        push_cast
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) posQ.le) _

/-- The logarithm of the number of products, for N arcs, Q directions, K slices in each direction and hops of length w. -/
def logProducts (N Q K w : ℝ) : ℝ :=
  (w * N / Q + 1) * (Real.logb 2 Q + 3) + 2 * K * N * Real.exp (-(w ^ 2 / (2 * Q))) + Q * K * Real.logb 2 (N + 1) + Real.logb 2 Q

/-- **Theorem 10.3.** That all arcs are consistent is a short sum of products. Each product has a direction, and one factor for each
slice in that direction, which sees only the ends in the slice. -/
theorem wires_are_short_sum (Q J n₀ : ℕ) {w : ℕ} (pos : 0 < Q) (hops : 0 < w) :
    ∃ (I : Type) (_ : Fintype I) (direction : I → Fin Q) (F : ∀ i g, ({e : End Q J n₀ // e.1 (direction i) = g} → F2) → F2),
      (Fintype.card I : ℝ) ≤ 2 ^ logProducts (arcs Q J n₀) Q (2 ^ J) w ∧
      ∀ α, (if Consistent α then 1 else 0) = ∑ i, ∏ g, F i g fun e => α e.1 := by
  have : Nonempty (Fin Q) := ⟨⟨0, pos⟩⟩
  have posQ : (0 : ℝ) < Q := Nat.cast_pos.2 pos
  choose I fin F few loc eq using isShortSum_direction (J := J) (n₀ := n₀) w (fun γ => card_image_remainder γ w)
    (Nat.le_add_right (w * arcs Q J n₀ / Q) 1)
  choose F' same using fun q i g => (loc q i g).exists_eq
  refine ⟨Σ q, I q, inferInstance, fun i => i.1, fun i => F' i.1 i.2, ?_, fun α => ?_⟩
  · have sets := card_small_sets (W := Arc Q J n₀) (θ := w * arcs Q J n₀ / Q + 1) pos
      (card_arc.le.trans ((Nat.le_mul_of_pos_left _ hops).trans (Nat.lt_mul_div_succ _ pos).le))
    have total := sum_le_card_nsmul univ _ _ fun q _ =>
      (few q).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sets))
    rw [← Fintype.card_sigma, card_univ, Fintype.card_fin, smul_eq_mul] at total
    have times {a b : ℕ} {x y : ℝ} (ha : (a : ℝ) ≤ 2 ^ x) (hb : (b : ℝ) ≤ 2 ^ y) : ((a * b : ℕ) : ℝ) ≤ 2 ^ (x + y) := by
      rw [Real.rpow_add two_pos, Nat.cast_mul]
      exact mul_le_mul ha hb (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)
    have order (a b c d : ℕ) : a * (b * (c * d)) = c * b * d * a ^ 1 := by ring
    rw [order] at total
    refine (Nat.cast_le.2 total).trans (times (times (times (pow_le_two_rpow (by omega) ?_) (pow_le_two_rpow two_pos ?_))
      (pow_le_two_rpow (Nat.succ_pos _) (by push_cast; exact le_rfl))) (pow_le_two_rpow pos (by simp)))
    · have : Real.logb 2 (4 * Q : ℕ) = Real.logb 2 Q + 2 := by
        rw [show ((4 * Q : ℕ) : ℝ) = Q * 2 ^ 2 by push_cast; ring, Real.logb_mul posQ.ne' (by positivity), Real.logb_pow]
        simp
      have log0 := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)
      rw [this, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (add_le_add (Nat.cast_div_le.trans (by rw [Nat.cast_mul])) le_rfl) (by linarith) (by linarith) (by positivity)
    · rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul, Nat.cast_mul, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans (le_of_eq ?_)
      rw [← card_arc, show Fintype.card (Arc Q J n₀) = Fintype.card (Cell Q J) * Fintype.card (Bundle Q J n₀) from
        Fintype.card_prod _ _]
      push_cast
      ring
  · have expanded := sum_part (term w (lowRank w α)) α
    simp only [sum_term] at expanded
    rw [Fintype.prod_boole] at expanded
    rw [Fintype.sum_sigma]
    refine Eq.trans (by unfold Consistent; congr!) (expanded.symm.trans (sum_congr rfl fun q _ => (eq q α).trans ?_))
    exact sum_congr rfl fun i _ => prod_congr rfl fun g _ => same q i g α

end CircuitMinimization.Identity
