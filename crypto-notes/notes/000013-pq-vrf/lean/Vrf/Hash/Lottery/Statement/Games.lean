import Vrf.Hash.Bias.Statement.Paths
import Vrf.Hash.Statement.Schemes
import Vrf.Hash.Lottery.Statement.Law
/-! # Correctness, uniqueness and bias with a random oracle -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook
variable {X : Type} (T : Terms) (e : Point Node Node Draw ↪ X)
namespace Terms
/-- A slot, a rate and a ticket. -/
abbrev Claim := Fin T.slots × Rate × Ticket
/-- The calls of a verifier, and of key generation. -/
def checks : ℕ := 2 * T.shape.L + (T.m + 1) * (T.h + 2) + T.window
def makes : ℕ := 2 ^ T.h * (T.shape.L + 2)
/-- The accepted slots with their outputs. on gives the key, the account and the beacons of a name. -/
def accepted {ι : Type} {k : ℕ} (on : ι → Node × Node × Beacons) (l : Fin k → ι × T.Claim) :
    Program X Node (List ((ι × ℕ) × Node)) :=
  (fun v => (List.ofFn v).reduceOption) <$> each k fun j => let c := l j; let u := on c.1
    Option.map ((c.1, c.2.1), ·) <$> T.verify (oracle e) u.1 u.2.1 u.2.2 c.2.1 c.2.2.1 c.2.2.2
/-- A sees an honest seed, and names an account, beacons, a slot and a rate. The owner claims, and V does not return its output. -/
def errsWith (V : (pk account : Node) → Beacons → Fin T.slots → Rate → Ticket → Program X Node (Option Node))
    (A : Node → Program X Node (Node × Beacons × Fin T.slots × Rate)) : ℝ := pr (random do
  let seed ← sample (unif Node); let pk ← ChainTree.key (oracle e) T.shape seed; let (a, β, t, r) ← A seed
  match ← T.claim (oracle e) seed pk a β t r with
  | some (y, π) => (· ≠ some y) <$> V pk a β t r π
  | none => pure False) id
/-- **An honest ticket that fails.** -/
def errs : (Node → Program X Node (Node × Beacons × Fin T.slots × Rate)) → ℝ := T.errsWith e (T.verify (oracle e))
/-- Two outputs for a slot, or more than m slots of a window. -/
def Forked (l : List ((Unit × ℕ) × Node)) : Prop := (∃ t y y', (t, y) ∈ l ∧ (t, y') ∈ l ∧ y ≠ y') ∨
  ∃ w, T.m < ((l.map (·.1.2)).toFinset.filter (· / T.window = w)).card
/-- **A fork.** The owner names any key, account and beacons, and k tickets. -/
def forks (k : ℕ) (A : Program X Node ((Node × Node × Beacons) × (Fin k → Unit × T.Claim))) : ℝ :=
  pr (random (A >>= fun σ => T.accepted e (fun _ => σ.1) σ.2)) T.Forked

/-- a keys with their accounts, and a note. -/
abbrev Entry (a : ℕ) (N : Type) := (Fin a → Node × Node) × N
/-- A pattern of wins, which may read what was registered and the beacons. -/
abbrev Pattern (a : ℕ) (N : Type) := Entry a N × Beacons → List ((Fin a × ℕ) × Node) → Prop
variable {a k : ℕ} {N Show : Type} (χ : Entry a N → PMF Beacons) (W : Pattern a N)
/-- The owner registers, gets all beacons, and shows what V accepts. The pairs of key and account must differ. -/
def steersWith (V : Entry a N × Beacons → Show → Program X Node (List ((Fin a × ℕ) × Node))) :
    Bias.Owner X Node (Entry a N) Beacons Show → ℝ := Bias.steers χ V fun f l => Function.Injective f.1.1 ∧ W f l
/-- **Bias.** The owner shows k tickets. -/
def steers (k : ℕ) : Bias.Owner X Node (Entry a N) Beacons (Fin k → Fin a × T.Claim) → ℝ :=
  steersWith χ W fun f => T.accepted e fun i => ((f.1.1 i).1, (f.1.1 i).2, f.2)
/-- The same run, where each key holds an ideal lottery and the owner may show any of its candidates. -/
def allowed : Bias.Owner X Node (Entry a N) Beacons Show → ℝ := Bias.late χ fun f _ =>
  (fun L => Function.Injective f.1.1 ∧ ∃ w, W f w ∧ ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ L z.1.1) <$> sample (each a fun _ => T.lottery)
end Terms

/-- Whatever A asks of the oracle, an honest ticket that fails needs a collision among N points. -/
def NoFalse : Prop := ∀ (X : Type) (T : Terms) (e : Point Node Node Draw ↪ X) A,
  let N : ℝ := T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)); T.errs e A ≤ N ^ 2 / 2 ^ 256
def NoFork : Prop := ∀ (X : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (k : ℕ),
  Bias.Both (fun _ => true) (fun A q => let N : ℝ := q + k * T.checks; T.forks e k A ≤ 3 * N ^ 2 / 2 ^ 256)
    fun A q => let N : ℝ := q + k * T.checks; T.forks e k A ≤ 30 * N ^ 3 / 2 ^ 256
/-- The beacons have any joint law in which no epoch's beacon takes a value with a chance above μ. An epoch's number is in
each draw, so μ is paid once and not for each beacon. -/
def Unbiased : Prop := ∀ (X N : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (a k : ℕ) (χ : Terms.Entry a N → PMF Beacons)
  (W : Terms.Pattern a N) (μ : ℝ), 0 ≤ μ → (∀ f, ∀ j < T.slots / T.epoch, ∀ b, pr (χ f) (· j = b) ≤ μ) →
  let P (b : Bool) A (q : ℕ) := Bias.Within (q + k * T.checks + a) (3 / 2 ^ 256) μ b (T.steers e χ W k A)
    (T.allowed χ W A + a * T.slots * T.slip)
  Bias.Both Sum.isLeft (P false) (P true)
end Vrf.Hash.Lottery
