import PlantedClique.Key.Amplification
import PlantedClique.Key.Decoys
import PlantedClique.Key.Steps
import PlantedClique.Machines.TakingTurns

/-!
# Two machines can carry out the protocol of one pattern

The run and the key bit were defined as experiments, in which all secrets are in one place. Here we go through them
again and say who does each step. This checks that each party uses only what it knows, that Eve's view contains every
message, and that all steps take time `m ^ O(1)`. The rules are those of `Machines/Feasible.lean`.

Each step is a function of the parameter `a` and of the party's memory. The memory begins as the party's input, and
whatever the party draws or hears is paired onto it from the right. So a party with the memory `(_, z)` has just
learned `z`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cryptography Finset Matrix

variable {α : Type} {e : α → Tree} {r : α → ℕ} {A B : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]

namespace Params

variable {L : α → Params}

/-! ## One edge -/

/-- The rounds of **Step 3** are feasible, since one round is. -/
theorem feasible_rounds (hL : PTime e L) (few : ∀ a, (L a).R ≤ r a) :
    Feasible e r fun a => turnsExperiment (L a).speak (L a).R := by
  have odd (a) : (L a).R % 2 = 1 := by have := (L a).R_add_one; omega
  refine .takeTurns (I := fun a t => (L a).Dim t × (L a).Dim (t + 1)) (J := fun a t => (L a).Dim t × Fin (L a).K)
    (fun a => (L a).R) (fun a => (L a).speak) (by ptime) odd few ?messages ?secrets ?round
  case messages => refine .prod (.fin ?_) (.fin ?_) <;> exact ptime_dim hL.weaken _ fun _ => by omega
  case secrets => exact .prod (.fin (ptime_dim hL.weaken _ fun _ => by omega)) (by ptime)
  case round => exact papprox_speak (by ptime) (by ptime) (fun _ => Fin.isLt _) (by ptime) (by ptime)

/-- The conversation on one edge is feasible, if Alice can compute her signal from her input, and Bob his signal and his
signed strength from his. -/
theorem feasible_edge (hL : PTime e L) (few : ∀ a, (L a).R ≤ r a) {φ : ∀ a, A a → (L a).Cell → ℝ}
    {ψ : ∀ a, B a → (L a).Cell → ℝ} {θ : ∀ a, B a → ℝ} (hA : Bounded e A) (hB : Bounded e B)
    (hφ : RealTime (ext e fun a => A a × (L a).Cell) fun ⟨a, x, cell⟩ => φ a x cell)
    (hψ : RealTime (ext e fun a => B a × (L a).Cell) fun ⟨a, y, cell⟩ => ψ a y cell)
    (hθ : RealTime (ext e B) fun ⟨a, y⟩ => θ a y) :
    Feasible e r fun a x y => ((L a).edge (φ a x) (ψ a y) (θ a y)).map fun (view, sign) => (view, sign, ()) := by
  dsimp only at hφ hψ hθ
  have := ptime_dim hL (fun a => (L a).R) (by simp)
  have := ptime_dim hL (fun a => (L a).R + 1) (by simp)
  -- Step 1. Alice draws a secret and sends her first message.
  have first := (Feasible.start e r A B)
    |>.alice (fun a input => (L a).aliceOpens (φ a input))
    |>.aliceSends fun _ (_, Y, _) => Y
  -- Step 2. Bob draws a secret and replies.
  have second := first
    |>.bob (fun a (input, Y) => (L a).bobReplies (ψ a input) (θ a input) Y)
    |>.bobSends fun _ (_, X, _) => X
  -- Step 3. They take turns.
  have third := second
    |>.call (feasible_rounds hL few) (fun _ ((_, _, secret), X) => (X, secret)) fun _ (_, _, secret) => secret
  -- Step 4. Bob reveals his last secret, and Alice draws her sign.
  have fourth := third
    |>.bobSends (fun _ (_, _, secret) => secret)
    |>.alice (fun a ((_, Z, hers), his) => randomSign ((L a).value (t := 0) (Z, his, hers) / (L a).ν)) (by polytime)
  refine fourth.finish (fun _ (Y, X, turns, secret) => (((((), Y), X), turns), secret)) (fun _ (_, sign) => sign)
    (fun _ _ => ()) fun a x y => ?_
  -- This is `edge`, except that Bob draws his secret after Alice's first message and not before.
  simp only [edge, opening, finish, aliceOpens, bobReplies, turnsExperiment, Law.pure_bind, Law.map_bind, Law.bind_bind,
    Law.bind_map, Law.map_map]
  exact Law.bind_congr _ fun _ => Law.bind_comm _ _ _

/-! ## One run -/

/-- The edge `i` of a run. Alice knows whether the run is real, and the coins of her signal. Bob knows the coins of his
signal and of his strength, and his sign for the edge. -/
def edgeOfRun (L : Params) (H : Pattern L.v) (i : H.edges) :
    Bool × H.Coins L.m → H.Coins L.m × (Fin L.ℓ → Bool) × Bool → Law (L.View × Bool × Unit)
  | (real, hers), (his, halve, b) =>
    (L.edge (if real then H.signalOf L.s hers i else 0) (H.signalOf L.s his i)
      (filterStrength (1 / L.n) halve * sgn b)).map fun (view, sign) => (view, sign, ())

/-- **Construction 9.3** is feasible. Alice's input says whether the run is real. -/
theorem feasible_run {H : ∀ a, Pattern (L a).v} (hL : PTime e L) (hH : PTime e H) (few : ∀ a, (L a).R ≤ r a) :
    Feasible e r fun a real (_ : Unit) => (L a).run (H a) real := by
  have edges := Feasible.pi (e := e) (r := r) (fun a => (L a).edgeOfRun (H a)) <|
    feasible_edge hL.weaken (few ·.1) (by ptime) (by ptime) (by polytime) (by polytime) (by polytime)
  -- Both draw the coins of a signal, and Bob draws his signs and the coins of the filter. They converse on all edges.
  have steps := (Feasible.start e r (fun _ => Bool) fun _ => Unit)
    |>.alice (fun a _ => unif ((H a).Coins (L a).m))
    |>.bob (fun a _ => unif ((H a).Coins (L a).m))
    |>.bob (fun a _ => unif ((H a).edges → Bool))
    |>.bob (fun a _ => filterCoins #(H a).edges (L a).ℓ)
    |>.call edges (fun _ memory _ => memory) fun _ (((_, signal), b), halve, _) i => (signal, halve, b i)
  -- Each multiplies its signs.
  refine steps.finish (fun _ view => ((), view)) (fun _ (_, a) => signProduct a)
    (fun _ (((_, b), _, τ), _) => τ == signProduct b) fun a real _ => ?_
  have signal : (L a).aliceSignal (H a) real = law fun ω i => if real then (H a).signalOf (L a).s ω i else 0 := by
    cases real
    exacts [(law_const _).symm, rfl]
  simp only [run, signal, filterLaw_eq, edgeOfRun, Law.pi_map]
  rfl

end Params

/-! ## One key bit -/

/-- **Construction 12.1** is feasible, for any feasible run and polynomially many blocks and decoys. -/
theorem Feasible.keyBit {V : α → Type} [∀ a, Bits (V a)] {run : ∀ a, Bool → Law (V a × Bool × Bool)}
    {blocks decoys : α → ℕ} (h : Feasible e r fun a real (_ : Unit) => run a real) (hblocks : PTime e blocks)
    (hdecoys : PTime e decoys) : Feasible e r fun a (_ _ : Unit) => keyBit (run a) (blocks a) (decoys a) := by
  intro hr
  have runs :=
    pi (fun a (_ : Fin (blocks a) × Fin (decoys a + 1)) real (_ : Unit) => run a real) (h.pull _ ptree_ext hr)
  -- Alice draws the places of the real runs, and Bob his key. After the runs he sends its products with his signs.
  have steps := (start e r (fun _ => Unit) fun _ => Unit)
    |>.alice (fun a _ => unif (Fin (blocks a) → Fin (decoys a + 1)))
    |>.bob (fun _ _ => unif Bool)
    |>.call runs (fun _ (_, place) (g, i) => i = place g) (fun _ _ _ => ())
    |>.bobSends fun _ ((_, β), b) q => β == b q
  -- Alice takes the vote, in integers.
  refine steps.finish (fun _ view => (((), fun (g, i) => (view g i).1), fun (g, i) => (view g i).2))
    (fun _ (((_, place), a), heard) => 0 ≤ ∑ g, if heard (g, place g) == a (g, place g) then 1 else (-1 : ℤ))
    (fun _ ((_, β), _) => β) (fun a _ _ => ?_) (by polytime) (by ptime) (by intro; fun_prop) hr
  have vote (b : Fin (blocks a) → Bool) : 0 ≤ ∑ g, sgn (b g) ↔ 0 ≤ ∑ g, if b g then 1 else (-1 : ℤ) := by
    simp [sgn, ← Int.cast_nonneg_iff (R := ℝ)]
  simp only [PlantedClique.keyBit, vote, Law.pi_uncurry]
  rfl

end PlantedClique
