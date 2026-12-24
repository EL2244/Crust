import Vrf.Hash.Statement.Trace
import Vrf.Hash.Lottery.Statement.Model
/-! # The lottery under a fixed hash

Each claim holds for every hash g, or two of the points that the named runs hash collide. -/
namespace Vrf.Hash.Lottery
open Common
abbrev Fn := Point Node Node Draw → Node
/-- Two points of the list have one hash. -/
def Clash (g : Fn) (l : List (Point Node Node Draw)) : Prop := ∃ a ∈ l, ∃ b ∈ l, Collides g (a, b)
namespace Terms
variable (T : Terms) (g : Fn) (pk account : Node) (β : Beacons)
/-- The points that the verifier hashes. -/
def checked (t : Fin T.slots) (r : Rate) (π : Ticket) : List (Point Node Node Draw) := (T.verify (noted g) pk account β t r π).2
/-- The outputs that a ticket at the position p shows: those of p and the earlier positions of its chain. -/
def shown (p : T.shape.Pos) (π : Ticket) (x : T.shape.Pos × Draw) : Node :=
  ChainTree.output (M := Id) g T.shape pk x.1 (ChainTree.down (M := Id) g (p.2.val - x.1.2.val) π.1) x.2
/-- Makes the key, and climbs from each of the first m values of a chain as if it were the head. -/
def audit {M : Type → Type _} [Monad M] (H : Point Node Node Draw → M Node) (seed : Node) : M Node := do
  let pk ← ChainTree.key H T.shape seed
  let _ ← (List.range (2 ^ T.h)).mapM fun c => do
    let path ← siblings (ChainTree.par H) (ChainTree.secret H T.shape seed · 0) T.h c
    (List.range T.m).mapM fun d => do climb (ChainTree.par H) 0 c (← ChainTree.secret H T.shape seed c d) path
  pure pk
end Terms

/-- **Correctness.** An honest ticket is accepted with its output, unless points that the seed fixes collide. -/
def Correct : Prop := ∀ (T : Terms) (g : Fn) seed, let pk := ChainTree.key (M := Id) g T.shape seed
  Clash g (T.audit (noted g) seed).2 ∨ ∀ account β t r y π,
    T.claim (M := Id) g seed pk account β t r = some (y, π) → T.verify (M := Id) g pk account β t r π = some y
/-- **One schedule.** Under any key, an accepted ticket opens a position of its window in the chain tree. Each ticket that is
accepted for this slot or an earlier one of the window, at any rate, has the output of the schedule that the first one shows. -/
def OneSchedule : Prop := ∀ (T : Terms) (g : Fn) pk account β t r π y, T.verify (M := Id) g pk account β t r π = some y →
  ∃ n < T.m, let p := T.position (t / T.window) n
    ChainTree.opens (M := Id) g T.shape pk p π = true ∧ T.allows r ∧ T.admits r y ∧
    T.candidate (M := Id) (T.shown g pk p π) account β t = some ⟨t, n, y⟩ ∧
    ∀ t' r' π' y', t' ≤ t → t'.val / T.window = t / T.window → T.verify (M := Id) g pk account β t' r' π' = some y' →
      (∃ n' ≤ n, T.candidate (M := Id) (T.shown g pk p π) account β t' = some ⟨t', n', y'⟩) ∨
      Clash g (T.checked g pk account β t r π ++ T.checked g pk account β t' r' π')
/-- **Uniqueness.** A slot has one ticket and one output, whatever the rates. -/
def Unique : Prop := ∀ (T : Terms) (g : Fn) pk account β t r r' π π' y y', T.verify (M := Id) g pk account β t r π = some y →
  T.verify (M := Id) g pk account β t r' π' = some y' →
  (π = π' ∧ y = y') ∨ Clash g (T.checked g pk account β t r π ++ T.checked g pk account β t r' π')
/-- **The cap on tickets.** At most m slots of a window have accepted tickets. -/
def Capped : Prop := ∀ (T : Terms) (g : Fn) pk account β (w : ℕ) (l : List (Fin T.slots × Rate × Terms.Ticket)),
  (l.map Prod.fst).Nodup → (∀ c ∈ l, c.1 / T.window = w ∧ T.verify (M := Id) g pk account β c.1 c.2.1 c.2.2 ≠ none) →
  l.length ≤ T.m ∨ Clash g (l.flatMap fun c => T.checked g pk account β c.1 c.2.1 c.2.2)
/-- **Withholding and rates.** A claim is read from the whole schedule, which takes no rate and no record of what was shown.
A verdict, a claim and a candidate read the beacons from the start of the window up to the slot, and no other. -/
def Steady : Prop := ∀ (T : Terms) (g : Fn) seed pk account β (t : Fin T.slots),
  let all : List Candidate := T.schedule (M := Id) (T.outputs (M := Id) g seed pk) account β T.slots (T.start 0)
  (∀ r y π, T.claim (M := Id) g seed pk account β t r = some (y, π) ↔ T.allows r ∧ T.admits r y ∧
    ∃ n, ⟨t, n, y⟩ ∈ all ∧ π = ChainTree.prove (M := Id) g T.shape seed (T.position (t / T.window) n)) ∧
  all.Pairwise (·.slot < ·.slot) ∧
  ∀ β', (∀ k, t / T.window * T.window / T.epoch ≤ k → k ≤ t / T.epoch → β k = β' k) →
    (∀ out, T.candidate (M := Id) out account β t = T.candidate (M := Id) out account β' t) ∧
    (∀ r, T.claim (M := Id) g seed pk account β t r = T.claim (M := Id) g seed pk account β' t r) ∧
    ∀ r π, T.verify (M := Id) g pk account β t r π = T.verify (M := Id) g pk account β' t r π
/-- The crate's inputs of SHA-256 keep the points apart. -/
def Encoded : Prop := Function.Injective bytes
end Vrf.Hash.Lottery
