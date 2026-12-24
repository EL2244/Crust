import PlantedClique.Key.Amplification
import PlantedClique.Machines.Filter
import PlantedClique.Machines.TakingTurns
import PlantedClique.TensorPca.Precision.Steps

/-!
# Two machines can carry out a run in finite precision

We go through `Rounded.run` again and say who does each step. This checks that each party uses only what it knows, that
Eve's view contains every message, and that all steps take time `m ^ O(1)`, with an exponent that does not depend on the
network. The machines sample each step to any desired statistical distance. The number of messages is counted only up to
a constant factor.

Each step is a function of the party's memory. That is a nested pair, whose second component it learned last.
-/

noncomputable section

namespace PlantedClique.Pca.Rounded

open CliqueToHypergraph Complexity Cryptography Finset Matrix

variable {α : Type} {e : α → Tree} {k n r t w S : α → ℕ} {C X Y : α → Type} [∀ a, Coded (C a)] [∀ a, Fintype (C a)]
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {H : ∀ a, Network (k a)}

/-- The machines have the sizes of a conversation in unary, and its `t` turns fit in the `r` that they may take. -/
structure Sizes (e : α → Tree) (r n w S t : α → ℕ) : Prop where
  base : PTime e n
  lost : PTime e w
  places : PTime e S
  turns : PTime e t
  rows : PTime e fun a => n a ^ (t a + 1)
  pos : ∀ a, 0 < n a
  odd : ∀ a, t a % 2 = 1
  few : ∀ a, t a ≤ r a

theorem Sizes.weaken (h : Sizes e r n w S t) : Sizes (ext e X) (r ·.1) (n ·.1) (w ·.1) (S ·.1) (t ·.1) :=
  ⟨h.base.weaken, h.lost.weaken, h.places.weaken, h.turns.weaken, h.rows.weaken, (h.pos ·.1), (h.odd ·.1), (h.few ·.1)⟩

/-! ## One node -/

/-- The parties can take their turns. Each ends with the last basis and its own secret. -/
private theorem Sizes.feasible_speaking (h : Sizes e r n w S t) :
    Feasible e r fun a (x : Sent (n a) (w a) (t a) × Held (n a) (S a) (t a + 1)) y =>
      (takeTurns (speak (n a) (w a) (S a)) (t a) (x.1, x.2, y)).map fun (sent, B, his, hers) =>
        (sent, (B, hers), (B, his)) := by
  obtain ⟨hn, hw, hS, ht, rows, pos, odd, few⟩ := h
  -- No dimension exceeds `n ^ (t + 1)`.
  have size (c d : ℕ) (le : c + d ≤ 2 := by omega) :
      Listed (ext e fun a => Fin (t a + c)) fun p => Fin (n p.1 ^ (p.2.val + d)) :=
    .fin <| hn.weaken.powNat (by ptime) (rows.weaken.pbound.of_le fun p => Nat.pow_le_pow_right (pos _) (by omega))
  refine .takeTurns (I := fun a t => (Fin (n a ^ (t + 1)) × Fin (n a ^ t)) × Fin (2 * ((t + 1) * w a) + 1))
    (J := fun a t => Fin (n a ^ t) × Fin (2 * S a + 1)) t (fun a => speak (n a) (w a) (S a)) ht odd few
    (.prod (.prod (size 1 1) (size 1 0)) (by ptime)) (.prod (size 2 0) (by ptime)) ?_
  -- One turn is a projection and an announcement.
  exact papprox_announce (by ptime) (by ptime) ((size 0 1).pull _ ptree_ext) ((size 0 0).pull _ ptree_ext)
    (.mulVec (((size 0 2).pull _ ptree_ext).pull _ ptree_ext) (by polytime) (by polytime))

/-- The parties take turns, and then each takes the sign of a number. -/
theorem Sizes.feasible_turns (h : Sizes e r n w S t) :
    Feasible e r fun a (x : Sent (n a) (w a) (t a) × Held (n a) (S a) (t a + 1)) y =>
      Rounded.turns (n a) (w a) (S a) (t a) (x.1, x.2, y) := by
  have ⟨hn, hw, hS, _, _, _, _, _⟩ := h
  -- The two dimensions of the last basis.
  have rows := hn.powConst (0 + 1)
  have columns := hn.powConst 0
  have steps := h.feasible_speaking
    |>.alice (fun a (_, x) => Rounded.sign (S a) (∑ i, entries x i)) (by polytime)
    |>.bob (fun a (B, y) => Rounded.sign (S a) (∑ i, ((mat (entries B))ᵀ *ᵥ entries y) i)) (by polytime)
  exact steps.finish (fun _ sent => sent) (fun _ (_, α) => α) (fun _ (_, β) => β) fun _ _ _ => rfl

/-- The conversation at one node, about tensors that the parties compute from their inputs. -/
theorem Sizes.feasible_conversation (h : Sizes e r n w S t) {s : α → ℝ} {φ : ∀ a, X a → C a → ℝ}
    {ψ : ∀ a, Y a → C a → ℝ} (hC : Listed e C) (hX : Bounded e X) (hY : Bounded e Y) (hs : RealTime e s)
    (hφ : RealTime (ext e fun a => X a × C a) fun p => φ p.1 p.2.1 p.2.2)
    (hψ : RealTime (ext e fun a => Y a × C a) fun p => ψ p.1 p.2.1 p.2.2) :
    Feasible e r fun a x y => Rounded.conversation (n a) (w a) (S a) (t a) (s a) (φ a x) (ψ a y) := by
  have ⟨hn, hw, hS, ht, rows, pos, _, _⟩ := h
  have columns : PTime e fun a => n a ^ t a :=
    hn.powNat ht (rows.pbound.of_le fun a => Nat.pow_le_pow_right (pos a) (Nat.le_succ _))
  -- Alice draws her direction and sends her first message.
  have first := (Feasible.start e r X Y)
    |>.alice (fun a _ => Rounded.sphere (S a) (Fin (n a ^ (t a + 1)))) (by polytime)
    |>.alice (fun a (x, c) => Rounded.withNoise (S a) ((t a + 3) * w a)
        (√((n a : ℝ) ^ (t a + 1)) • vecMulVec (entries c) (φ a x))) (by dsimp only; polytime)
    |>.aliceSends fun _ (_, Y) => Y
  -- Bob draws his direction and replies.
  have second := first
    |>.bob (fun a _ => Rounded.sphere (S a) (Fin (n a ^ t a))) (by polytime)
    |>.bob (fun a ((y, Y), d) => Rounded.withNoise (S a) ((t a + 2) * w a)
        (s a • vecMulVec (entries d) (mat (entries Y) *ᵥ ψ a y))) (by dsimp only; polytime)
    |>.bobSends fun _ (_, X) => X
  -- Alice computes the polar factor of the reply, and they take turns.
  have last := second
    |>.alice (fun a (_, X) => roundedMatrix ((t a + 1) * w a) (Rounded.polar (mat (entries X))ᵀ)) (by polytime)
    |>.call h.feasible_turns (fun _ ((((_, c), _), _), B) => (B, c)) fun _ ((_, d), _) => d
  exact last.finish (fun _ (Y, X, turns) => ((((), Y), X), turns)) (fun _ (_, α) => α) (fun _ (_, β) => β)
    fun _ _ _ => rfl

/-! ## All nodes -/

/-- The machines have the sizes of the conversations in a run with `k` nodes. -/
abbrev RunSizes (e : α → Tree) (r k n : α → ℕ) : Prop :=
  Sizes e r n (fun a => lostPlaces (k a) (n a)) (fun a => places (k a) (n a)) fun a => turnCount (k a)

/-- All these sizes are polynomial in the side `m` of the tensors. -/
theorem sizes_of_side (hk : PTime e k) (hn : PTime e n) (hm : PTime e fun a => side (k a) (n a)) (nodes : ∀ a, 1 ≤ k a)
    (pos : ∀ a, 0 < n a) (few : ∀ a, turnCount (k a) ≤ r a) : RunSizes e r k n :=
  have rows := (hm.powConst 3).congr fun a => (side_pow_three (nodes a) (n a)).symm
  ⟨hn, by polytime, by polytime, by polytime, rows, pos, fun a => turnCount_odd (nodes a), few⟩

/-- The rounded edge vectors of a signal. -/
private abbrev Signal {k : ℕ} (H : Network k) (n : ℕ) : Type := H.Edge → Digits (places k n) (Fin (side k n))

/-- The node `u` of a run. Each party knows its signal and its sign for `u`, and Alice the coins of her strength. -/
private def atNode {k : ℕ} (H : Network k) (n : ℕ) (u : Fin k) :
    Signal H n × Bool × (Fin (900 * k ^ 2) → Bool) → Signal H n × Bool → Law (NodeView k n × Bool × Bool)
  | (x, a, halve), (y, b) => Rounded.conversation n (lostPlaces k n) (places k n) (turnCount k) (bobStrength k n / 3)
    ((filterStrength (1 / (n : ℝ) ^ 4) halve * sgn a) • nodeTensor H (fun i => entries (x i)) u)
    (sgn b • nodeTensor H (fun i => entries (y i)) u)

variable (sizes : RunSizes e r k n) (hk : PTime e k) (hm : PTime e fun a => side (k a) (n a)) (hH : PTime e H)

include sizes hk hm hH

private theorem feasible_atNode : Feasible (ext e fun a => Fin (k a)) (r ·.1) fun p => atNode (H p.1) (n p.1) p.2 := by
  have ⟨hn, _, hS, _, _, _, _, _⟩ := sizes
  have edges : Listed e fun a => (H a).Edge := by polytime
  exact sizes.weaken.feasible_conversation (.piConst _ (.fin hm.weaken)) (by ptime) (by ptime) (by polytime)
    (by polytime) (by polytime)

/-- Two machines can carry out a run in finite precision, in `O(r)` messages. -/
theorem feasible_run : Feasible e r fun a (_ _ : Unit) => run (H a) (n a) := by
  have := sizes.places
  have edges : Listed e fun a => (H a).Edge := by polytime
  have nodes := Feasible.pi (fun a => atNode (H a) (n a)) (feasible_atNode sizes hk hm hH)
  -- Alice draws the coins of the filter. Both draw their signs and their signals, and converse at all nodes.
  have steps := (Feasible.start e r (fun _ => Unit) fun _ => Unit)
    |>.alice (fun a _ => filterCoins (k a) (900 * k a ^ 2))
    |>.alice (fun a _ => unif (Fin (k a) → Bool))
    |>.bob (fun a _ => unif (Fin (k a) → Bool))
    |>.alice (fun a _ => (Rounded.sphere (places (k a) (n a)) (Fin (side (k a) (n a)))).iid (H a).Edge)
    |>.bob (fun a _ => (Rounded.sphere (places (k a) (n a)) (Fin (side (k a) (n a)))).iid (H a).Edge)
    |>.call nodes (fun _ (((_, halve, _), a), x) u => (x, a u, halve)) fun _ ((_, b), y) u => (y, b u)
  exact steps.finish (fun _ view => ((), view))
    (fun _ ((((_, _, τ), a), _), α) => τ == signProduct fun u => a u == α u)
    (fun _ (((_, b), _), β) => signProduct fun u => b u == β u) fun _ _ _ => rfl

end PlantedClique.Pca.Rounded
