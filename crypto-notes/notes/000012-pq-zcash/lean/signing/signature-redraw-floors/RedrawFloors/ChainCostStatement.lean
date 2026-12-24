import RedrawFloors.ChainInstanceStatement
/-! # Statements: the costs in Proposition 23, with their constants

Each o(1) is read as: for all ε > 0 and C with log Q ≤ C lam, there is a K that serves as the threshold
in w → ∞ and in each ≪.  The level is n, values have b bits, and the arity is 2 ^ h. -/
open Real
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Balanced)

/-- An answer is a value, an index and a digest. -/
abbrev Triple (b L h c k' : ℕ) := Word b × Idx L h × (Fin k' → Word c)

/-- The parameters of the page meet the conditions on covering and on the load of an index. -/
def PageShape : Prop := ∀ (b L h c r k' : ℕ), 1 ≤ h → 1 ≤ L → 1 ≤ b → r = L + ⌈(b : ℝ) / h⌉₊ →
  k' = ⌈b / logb 2 r⌉₊ → r ^ 2 ≤ 2 ^ c →
  2 ^ b * r ^ k' ≤ (2 ^ c) ^ k' ∧ 2 ^ b * (2 ^ h) ^ L ≤ (2 ^ h) ^ r

/-- Part (i). -/
def CostAdaptive : Prop := ∀ (ε : ℝ) (C : ℕ), 0 < ε → ∃ K : ℝ, ∀ n qs h w : ℕ,
  1 ≤ h → K ≤ w → K * (h * logb 2 w) ≤ logb 2 qs → logb 2 qs ≤ C * n →
  ∃ (b L c k k' l : ℕ) (enc : Word b → Fin k → Fin (w + 1)),
    b ≤ (1 + ε) * n ∧ k ≤ (1 + ε) * n / logb 2 w ∧ L ≤ (1 + ε) * logb 2 qs / h ∧
    k' * (c + 1) ≤ 12 * n ∧ keyCost c k' ≤ 40 * (C + 5) ^ 2 * n ^ 3 ∧
    l ≤ (1 + ε) * (n ^ 2 * logb 2 qs / (h * logb 2 w)) ∧ Fintype.card (Sig L h c (Fin k) (Fin k') (Word b)) ≤ 2 ^ l ∧
    ∀ (M : Type) [Fintype M] [Nonempty M],
      let sc := CHAIN (fun y : Triple b L h c k' => y.1) (fun y => y.2.1) (fun y => y.2.2) enc M
      sc.Bounds (nodeCost h w k) (3 + L * nodeCost h w k + keyCost c k') (verCost L h c k' (k * w)) ∧
        sc.alpha = 1 ∧ sc.Levels n qs

set_option synthInstance.maxSize 2000 in
/-- Part (ii), with w = ⌈2 log (k + 1)⌉. -/
def CostFixed : Prop := ∀ (ε : ℝ) (C : ℕ), 0 < ε → ∃ K : ℝ, ∀ n qs h : ℕ,
  1 ≤ h → K * h ≤ logb 2 qs → logb 2 qs ≤ C * n →
  ∃ (b L c k k' w l : ℕ) (enc : Word b → Fin (k + 1) → Fin (w + 1))
    (lst : Word b → Fin (2 * (k + 1)) → Fin (k + 1) × Fin (w + 1)),
    b ≤ (1 + ε) * n ∧ 2 * (k + 1) ≤ (1 + ε) * n ∧ w = Nat.clog 2 ((k + 1) ^ 2) ∧ L ≤ (1 + ε) * logb 2 qs / h ∧
    k' * (c + 1) ≤ 12 * n ∧ keyCost c k' ≤ 40 * (C + 5) ^ 2 * n ^ 3 ∧
    l ≤ (1 + ε) * (n ^ 2 * logb 2 qs / h) ∧
    Fintype.card (SigF L h c (Fin (2 * (k + 1))) (Fin k') (Word b)) ≤ 2 ^ l ∧
    ∀ (M : Type) [Fintype M] [Nonempty M],
      let sc := CHAINF (fun y : Triple b L h c k' => y.1) (fun y => y.2.1) (fun y => y.2.2) enc lst M
      sc.Bounds (nodeCost h w (k + 1)) (3 + L * nodeCost h w (k + 1) + keyCost c k') (verCost L h c k' (k + 1)) ∧
        sc.DetQuery ∧ sc.alpha = 1 ∧ sc.Levels n qs

/-- Part (iii) with the encoding of (i). -/
def CostSlot : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n w : ℕ, K ≤ w → K * logb 2 w ≤ n →
  ∃ (b k l : ℕ) (enc : Word b → Fin k → Fin (w + 1)),
    k ≤ (1 + ε) * n / logb 2 w ∧ l ≤ (1 + ε) * (n ^ 2 / logb 2 w) ∧
    Fintype.card (Word b) * Fintype.card (Word b × (Fin k → Word b)) ≤ 2 ^ l ∧
    ∀ (M : Type) [Fintype M] [Nonempty M],
      (SLOT id enc M).Bounds (k * (w + 1) + 2) (k * (w + 1) + 2) (k * w + 2) ∧
        (SLOT id enc M).alpha = 1 ∧ (SLOT id enc M).Levels n 1 ∧ (SLOT id enc M).LevelAny n 1
end Chain
end PlainSigFloors
