import ShannonKEM.Specification.Fields.MinimumDistance
/-! This file shows how the quantities used by the message decoder behave when the metric of an
inner block is translated by a symbol: the reliability is unchanged (`sure_shift`), and that symbol
gets the rank that zero has under the original metric with the tie-breaking value translated in the
same way (`idx_shift`). For a linear code, `ahead_shift` shows that if the zero coefficient vector
satisfies `Nearest`, then so does any coefficient vector once the metrics are translated by its
codeword. The file also proves that counts and minima are invariant under an involution, and a union
bound for two events. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting Sum Scheme
variable {κ α Ω : Type} {h u n m e lm J : ℕ} {δ ε : ℚ}
theorem cn_flip (φ : α → α) (q : ∀ a, φ (φ a) = a) (p : α → Prop) : Nat.card {a // p (φ a)} = Nat.card {a // p a} :=
  Nat.card_congr (Equiv.subtypeEquivOfSubtype (Function.Involutive.toPerm φ q))
theorem least_flip (φ : α → α) (q : ∀ a, φ (φ a) = a) (f : α → ℕ) : ⨅ a, f (φ a) = ⨅ i, f i :=
  (Function.Involutive.surjective q).iInf_comp f
/-- Translating the metric by `a0` gives `a0` the rank that zero has, for the translated tie-breaking
value. -/
theorem idx_shift (s : Symbol h → ℕ) (p a0 : Symbol h) : symbolRank (fun a => s (a + a0)) p a0 = symbolRank s (p + a0) 0 := by
  rw [symbolRank_eq, symbolRank_eq, ← cn_flip (· + a0) (add_add · a0) fun b => s b < s 0 ∨ s b = s 0 ∧ val (b + (p + a0)) < val (0 + (p + a0))]
  simp only [add_add_add_comm _ a0 p a0, add_self, add_zero, zero_add]
  rw [add_comm p a0]
/-- Translating the metric does not change the reliability of a block. -/
theorem sure_shift (s0 : ℕ) (s : Symbol h → ℕ) (a0 : Symbol h) : reliability s0 (fun a => s (a + a0)) = reliability s0 s := by
  simp only [reliability, kthMetric_eq, fun y => cn_flip (· + a0) (add_add · a0) fun a => s a ≤ y]
/-- If the zero polynomial is the nearest, then so is `c` for the metrics translated by its codeword. -/
theorem ahead_shift {k : ℕ} {w : (Fin k → Symbol h) → Fin n → Symbol h} (q : Lin e w) (s : Fin n → Symbol h → ℕ) (c) (a : Nearest w s fun _ => 0) : Nearest w (fun i a => s i (a + w c i)) c := by
  intro c' ne
  simpa only [← q.add, add_self (c _)] using
    a (fun j => c' j + c j) fun x => ne (funext fun j => eq_of (congrFun x j))
attribute [local irreducible] avg
/-- The union bound for two conditions that together imply `p`. -/
theorem pr_or {p q r : α → Prop} (k : ∀ a, q a → r a → p a) (x : (Pr fun a => ¬ q a) ≤ δ) (y : (Pr fun a => ¬ r a) ≤ ε) : (Pr fun a => ¬ p a) ≤ δ + ε :=
  ((avg_le fun a => ind_or fun no => not_and_or.1 fun both => no (k a both.1 both.2)).trans_eq
    (avg_add _ _)).trans (add_le_add x y)
end ShannonKEM.ReedSolomon
