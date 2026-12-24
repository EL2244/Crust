import ShannonKEM.DecryptionFailures.OneBlock.Moments.Tables
import ShannonKEM.DecryptionFailures.OneBlock.TieBreaking
/-! This file relates the rank of the correct symbol 0 of an inner block, and the reliability of
the block, to the number of wrong symbols with a small metric. If the correct symbol has metric at
most `d`, then `many`, `many2` and `joint2` bound the probability, over the tie-breaking value, of
an event on which its rank exceeds `r`, in terms of counts of such symbols or of pairs of them. The
theorems `strong` and `weak` give conditions under which such a symbol exists: the reliability is
high but the correct symbol is not ranked first, or the reliability is low although the correct
symbol has a small metric. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open Classical Counting ReedSolomon
variable {ι : Type} [Fintype ι] {h r d s0 g y : ℕ} {s : Symbol h → ℕ}
/-- The symbol `a` precedes 0 in a tie, for the tie-breaking value `p`. -/
def win (a p : Symbol h) : Prop := val (a + p) < val p
/-- That happens with probability at most 1/2. -/
theorem tie (a : Symbol h) : Pr (win a) * 2 ≤ 1 := by
  have i (p) : a + (a + p) = p := funext fun _ => (by decide : ∀ a b : Bit, a + (a + b) = b) _ _
  have e := avg_inv (a + ·) (a + ·) i i fun p => ind (win a p)
  have k : (avg fun p => ind (win a (a + p)) + ind (win a p)) ≤ 1 := avg_le_const fun p => by
    by_cases q : win a p
    · rw [ind_neg (p := win a _) (by unfold win at *; rw [i]; omega), Rat.zero_add]; exact ind_le_one _
    · rw [ind_neg q, Rat.add_zero]; exact ind_le_one _
  rw [avg_add, e, ← Pr] at k; keep k; lin
/-- Markov's inequality for a count, in which the members of `P` count fully and the other members
of `P'` by half, since they have to win a tie. -/
theorem halve {E : Symbol h → Prop} {P P' : ι → Prop} (Q : Symbol h → ι → Prop) (e : ∀ p, E p → r ≤ cn (Q p)) (a : ∀ p i, Q p i → P' i) (c : ∀ i, ¬ P i → ∃ a, ∀ p, Q p i → win a p) :
    Pr E * (2 * r : ℕ) ≤ (cn P : ℕ) + (cn P' : ℕ) := by
  have k := markov (f := fun p => (cn (Q p) : ℕ)) (fun _ => Rat.natCast_nonneg) fun p q => Rat.natCast_le_natCast.2 (e p q)
  rw [avg_congr fun p => cn_eq _, avg_sum] at k
  have t : (∑ i, avg fun p => ind (Q p i)) * 2 ≤ (cn P : ℕ) + (cn P' : ℕ) := by
    rw [cn_eq, cn_eq, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have x : (avg fun p => ind (Q p i)) ≤ ind (P' i) := avg_le_const fun p => ind_le (a p i)
    have z := ind_le_one (P' i)
    by_cases q : P i
    · rw [ind_pos q]; keep x z; lin
    · obtain ⟨b, w⟩ := c i q
      have y := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (avg_le fun p => ind_le (w p)) (by decide)) (tie b)
      rw [ind_neg q]
      by_cases o : P' i
      · rw [ind_pos o]; keep y; lin
      · rw [ind_neg o] at x ⊢; keep x; lin
  rw [Rat.natCast_mul, show ((2 : ℕ) : ℚ) = 2 from rfl]
  linarith only [k, t]
/-- From `a` elements of one kind and `r + 1` of another, one can form `a r` pairs of distinct
elements. -/
theorem pairs {p q : ι → Prop} {a : ℕ} (x : a ≤ cn q) (z : r + 1 ≤ cn p) : a * r ≤ cn fun i : ι × ι => i.1 ≠ i.2 ∧ q i.1 ∧ p i.2 := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ x) (Rat.natCast_le_natCast.1 ?_)
  rw [Rat.natCast_mul, cn_eq, cn_eq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases o : q i
  · have z := Rat.natCast_le_natCast.2 z
    have t : (∑ j, ind (p j)) ≤ ∑ j, (ind (i ≠ j ∧ q i ∧ p j) + ind (j = i)) := Finset.sum_le_sum fun j _ => by
      by_cases e : j = i
      · rw [ind_pos e, ind_neg fun w : i ≠ j ∧ _ => w.1 e.symm, Rat.zero_add]; exact ind_le_one _
      · rw [ind_neg e, Rat.add_zero]; exact ind_le fun w => ⟨Ne.symm e, o, w⟩
    rw [Finset.sum_add_distrib, Fintype.sum_eq_single (f := (fun j => ind (j = i))) i (fun _ q => ind_neg q), ind_pos rfl] at t
    rw [Nat.cast_succ, cn_eq] at z
    rw [ind_pos o]; dsimp only; keep z t; lin
  · rw [ind_neg o, Rat.zero_mul]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _
/-- A wrong symbol of metric below `y`. -/
def near (s : Symbol h → ℕ) (y : ℕ) (a : Symbol h) : Prop := a ≠ 0 ∧ s a < y
/-- The number of ordered pairs of distinct wrong symbols of metrics below `y` and `y'`. -/
def duo (s : Symbol h → ℕ) (y y' : ℕ) : ℕ := cn fun i : Symbol h × Symbol h => i.1 ≠ i.2 ∧ near s y i.1 ∧ near s y' i.2
/-- The wrong symbol `a` is competing: its metric is below `d`, or equals `d` and it wins the tie. -/
def hit (s : Symbol h → ℕ) (d : ℕ) (p a : Symbol h) : Prop := near s (d + 1) a ∧ (¬ near s d a → win a p)
/-- Only competing symbols come before the correct one. -/
theorem hits (z : s 0 ≤ d) (p) : symbolRank s p 0 ≤ cn (hit s d p) := by
  rw [symbolRank_eq]
  refine cn_inj id (fun _ _ => id) fun a q => ?_
  have n : a ≠ 0 := by rintro rfl; omega
  rw [zero_add] at q
  exact ⟨⟨n, show s a < _ by omega⟩, fun w => (q.resolve_left fun e => w ⟨n, show s a < _ by omega⟩).2⟩
/-- If the block is reliable and still misranks the correct symbol, some wrong symbol has a much
smaller metric. -/
theorem strong (z : s 0 ≤ d ∨ s0 ≤ d) {p} (i : 1 ≤ symbolRank s p 0) (w : g < reliability s0 s) : g < min d s0 ∧ 1 ≤ cn (near s (min d s0 - g)) := by
  obtain ⟨b, q⟩ := some_of (i.trans_eq (symbolRank_eq ..))
  have k2 := (kth_spec (cn_two (p := fun a => s a ≤ s 0) (a := b) (b := 0) (by rintro rfl; omega) (by omega) (Nat.le_refl _))).1
  obtain ⟨a, p⟩ := some_of (kth_spec (cn_one (p := fun a => s a ≤ s 0) (Nat.le_refl _))).2
  rw [reliability] at w
  exact ⟨by omega, cn_one (a := a) ⟨by rintro rfl; omega, by omega⟩⟩
/-- If the block is unreliable, some wrong symbol has a metric of at most `d + g`. -/
theorem weak (h0 : 0 < h) (z : s 0 ≤ d) (q : d + g < s0) (w : reliability s0 s ≤ g) : 1 ≤ cn (near s (d + 1 + g)) := by
  obtain ⟨a, n, p⟩ := other_of (kth_spec (cn_two (p := fun a => s a ≤ s 0 + s fun _ => 1) (a := fun _ => 1) (b := 0) (fun e => absurd (congrFun e ⟨0, h0⟩) (by decide : (1 : Bit) ≠ 0))
    (Nat.le_add_left ..) (Nat.le_add_right ..))).2 0
  have := (kth_spec (cn_one (p := fun a => s a ≤ d) z)).1
  rw [reliability] at w
  exact cn_one (a := a) ⟨n, by omega⟩
variable (z : s 0 ≤ d) {E : Symbol h → Prop} (e : ∀ p, E p → r + 1 ≤ symbolRank s p 0)
include z e
/-- A high rank needs many competing symbols: the first moment. -/
theorem many : Pr E * (2 * (r + 1) : ℕ) ≤ (cn (near s d) : ℕ) + (cn (near s (d + 1)) : ℕ) :=
  halve (hit s d) (fun p q => Nat.le_trans (e p q) (hits z p)) (fun _ _ q => q.1) fun a n => ⟨a, fun _ q => q.2 n⟩
/-- It also needs many pairs of them: the second moment. -/
theorem many2 : Pr E * (2 * ((r + 1) * r) : ℕ) ≤ (duo s d d : ℕ) + (duo s (d + 1) (d + 1) : ℕ) :=
  halve _ (fun p q => pairs (Nat.le_trans (e p q) (hits z p)) (Nat.le_trans (e p q) (hits z p))) (fun _ _ q => ⟨q.1, q.2.1.1, q.2.2.1⟩) fun a n =>
    if o : near s d a.1 then ⟨a.2, fun _ q => q.2.2.2 fun w => n ⟨q.1, o, w⟩⟩ else ⟨a.1, fun _ q => q.2.1.2 o⟩
/-- If in addition some wrong symbol has a metric below `y`, count the pairs that contain such a
symbol. -/
theorem joint2 (x : ∀ p, E p → 1 ≤ cn (near s y)) : Pr E * (2 * (1 * r) : ℕ) ≤ (duo s y d : ℕ) + (duo s y (d + 1) : ℕ) :=
  halve _ (fun p q => pairs (x p q) (Nat.le_trans (e p q) (hits z p))) (fun _ _ q => ⟨q.1, q.2.1, q.2.2.1⟩) fun a n => ⟨a.2, fun _ q => q.2.2.2 fun w => n ⟨q.1, q.2.1, w⟩⟩
end ShannonKEM.Slots.InnerBlock
