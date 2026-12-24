import Vrf.Hash.Clock.Statement
/-! # Statements that fix the game, and witnesses for the premises -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

/-- A scheme with two slots that signs the message true alone, and whose verifier always gives the verdict b. -/
@[reducible] def toy (b : Bool) : Evolving Empty (fun _ => Unit) Bool :=
  ⟨Unit, Unit, Unit, Unit, 2, pure ((), ()), pure, fun _ _ m => pure (if m then some () else none, ()), fun _ _ _ _ => pure b⟩
/-- The chance of the thief that makes the requests l and presents slot t with the message m. -/
def plays (b : Bool) (l : List (Ask Bool)) (t : ℕ) (m : Bool) : ℝ := (toy b).forges Env.closed fun _ =>
  l.foldr (fun c k => .ask (.inr c) fun _ => k) (.ret (t, m, ()))
/-- The public data is a bit, and the verifier accepts that bit alone. -/
@[reducible] def badge : Evolving Empty (fun _ => Unit) Bool :=
  ⟨Bool, Unit, Unit, Bool, 1, (·, ()) <$> sample (unif Bool), pure, fun _ _ _ => pure (none, ()), fun p _ _ x => pure (x == p)⟩
/-- The state counts ticks and signatures, a signature is the state, and the verifier accepts the number 2 alone. -/
@[reducible] def tally : Evolving Empty (fun _ => Unit) Bool :=
  ⟨Unit, ℕ, ℕ, ℕ, 4, pure ((), 0), fun u => pure (u + 1), fun _ u _ => pure (some u, u + 1), fun _ _ _ x => pure (x == 2)⟩
/-- What the thief receives: the owner's public data, the signatures of all slots, and the present state. -/
def Receives : Prop := badge.forges Env.closed (fun p => .ret (0, true, p)) = 1 ∧
  tally.forges Env.closed (fun _ => .ask (.inr (.sign true)) fun _ => .ask (.inr .tick) fun _ =>
    .ask (.inr (.sign true)) fun σ : Option ℕ => .ret (0, false, σ.getD 0)) = 1 ∧
  tally.forges Env.closed (fun _ => .ask (.inr (.sign true)) fun _ => .ask (.inr .tick) fun _ =>
    .ask (.inr .steal) fun u : ℕ => .ret (0, false, u)) = 1
def Pins : Prop := Receives ∧
  -- With no theft each slot counts, up to the last, and the verifier must accept.
  (plays true [] 0 true = 1 ∧ plays true [] 1 true = 1 ∧ plays true [] 2 true = 0 ∧ plays false [.tick] 0 true = 0) ∧
  -- A signed pair does not count. Its message in another slot does, and so does another message in its slot.
  (plays true [.sign true] 0 true = 0 ∧ plays true [.sign true] 1 true = 1 ∧ plays true [.sign true] 0 false = 1 ∧
    plays true [.tick, .sign true] 0 true = 1 ∧ plays true [.tick, .sign true] 1 true = 0 ∧
    plays true [.sign true, .sign true] 0 true = 0 ∧ plays true [.sign true, .sign true] 1 true = 0) ∧
  -- After a theft the slots that have passed count, and no other.
  (plays true [.steal] 0 true = 0 ∧ plays true [.tick, .steal] 0 true = 1 ∧ plays true [.tick, .steal] 1 true = 0) ∧
  -- A signature closes its slot, a refusal does not, and no request after a theft does.
  plays true [.sign true, .steal] 0 false = 1 ∧ plays true [.sign false, .steal] 0 true = 0 ∧
    plays true [.sign false, .tick, .steal] 0 false = 1 ∧ plays true [.steal, .tick] 0 true = 0 ∧
    plays true [.steal, .sign true] 0 false = 0

/-- Messages of at most L bytes. -/
abbrev Short (L : ℕ) := {m : Bytes // m.length ≤ L}
def Point.forget {s : Shape} {n L : ℕ} : Point s (Str n × Short L) → Point s (Str n × Bytes)
  | .next x => .next x | .seed x o => .seed x o | .clock x o => .clock x o | .start x i => .start x i
  | .step k i j x => .step k i j x | .tick k j x => .tick k j x | .digest k r t m c => .digest k r t (m.1, m.2) c
  | .leaf k v r => .leaf k v r | .node a l r => .node a l r
/-- The premises of the theorems hold together for the inputs of ref.py, with a program other that calls the oracle. -/
def Meets : Prop := ∀ (s : Shape) (n L : ℕ) (ρ : Half), L + 4 < 2 ^ 64 → Finite (Short L) ∧
  ∃ (e : Point s (Str n × Short L) ↪ Bytes) (t : Top ↪ Bytes), (∀ p, e p = p.forget.bytes ρ) ∧ (∀ x, t x = x.bytes) ∧
    Disjoint (Set.range e) (Set.range t) ∧ let other : Calls Bytes (Node × (ℕ → Node)) := (fun x => (x, fun _ => x)) <$> call []
    Off e other ∧ Off t other
/-- Each type in a claim has a member, and some quantum thief makes one query in superposition. -/
def Lives : Prop := Nonempty Shape ∧ ∀ (s : Shape) (X Msg Msg' : Type) [Nonempty X] [Nonempty Msg] (H : Point s Msg' → Calls X Node)
  (T : Mount s X Msg Msg') [Nonempty T.Extra], Nonempty (Point s Msg') ∧ Nonempty (Sig s) ∧ Nonempty (State s) ∧
    (∃ A : (clocked H T).Thief, (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ ∀ i, ¬ Law.Calls Sum.isLeft (A i) 0) ∧
    ∃ A : Attacker (clocked H T).Pub (X ⊕ Ask Msg) (Two (fun _ => Node) (clocked H T).Reply) (clocked H T).Forgery,
      A.Caps Sum.isLeft 1 1 1 0 ∧ ∀ i, ¬ (A.tree i).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) 0 1 0
end Vrf.Hash.Clock
