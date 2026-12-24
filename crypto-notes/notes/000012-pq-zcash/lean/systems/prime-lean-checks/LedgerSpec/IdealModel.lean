import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import LedgerSpec.Statement
/-! IDEAL MODEL, classical, no level. H is a random function on calls. A is ANY tree of calls (no time bound, all keys known, honest parties' calls included)
that hands over chain, derivation and names: that it can hand over the derivation is the hypothesis, not a result. Nothing here is about a real hash, or about
circuits that compute it. The two tests only refuse, so taking all is the widest case (Widest), also for tests that read H. Forge has no bound anywhere; in
Joined, A itself names the presses and the safe keys. Extracted needs H inside circuits, Rare a random H: two worlds, so Joined is evidence; it omits claims
on longer logs (Unblocked, Keys, Coined, Free, Stands, Screens). q counts hash calls, repeats included, and few nodes can make many. -/
open Classical
namespace PrimeDesign
variable {α : Type}
/-- Signature tests pass; H is the table of answers drawn so far. -/
def lazy (tb : List (Call × W)) : Env := ⟨fun u => (tb.lookup u).getD 0, fun _ _ _ _ => true⟩
/-- The chance that the program returns a value that is bad on the last table: a new call gets a uniform word, a repeat its old answer. -/
noncomputable def Pg.chance (bad : Env → α → Prop) : Pg α → List (Call × W) → ℝ
  | done a, tb => if bad (lazy tb) a then 1 else 0
  | fail, _ => 0
  | ask u k, tb => match tb.lookup u with
    | some w => (k w).chance bad tb
    | none => (∑ i ∈ Finset.range (2 ^ 256), (k (num i)).chance bad ((u, num i) :: tb)) / 2 ^ 256
  | sig _ _ _ _ k, tb | say _ _ k, tb => k.chance bad tb
/-- At most q calls, with at most n input words in all, whatever the answers. -/
def Pg.Short : Pg α → Nat → Nat → Prop
  | ask u k, q, n => 0 < q ∧ u.2.length ≤ n ∧ ∀ w, (k w).Short (q - 1) (n - u.2.length)
  | sig _ _ _ _ k, q, n | say _ _ k, q, n => k.Short q n
  | _, _, _ => True
variable (hist : Cfg → Hist)
def Widest : Prop := ∀ c E acc bs D N r, (world c (hist c) acc bs D N).run E = some r → let w := world c (hist c) (fun _ _ _ => true) bs D N
  w.run ⟨E.H, fun _ _ _ _ => true⟩ = some r ∧ w.log ⟨E.H, fun _ _ _ _ => true⟩ = (world c (hist c) acc bs D N).log E
/-- A, then world on what it gave: the outcomes Pair and Slip are rare. q and n count both, repeats and all of eval's calls too. The constants are crude. -/
def Rare : Prop := ∀ c (A : Pg (List Str × Dag (hist c) × Named)) (q n : Nat), c.Ok →
  let w := fun x : List Str × Dag (hist c) × Named => world c (hist c) (fun _ _ _ => true) x.1 x.2.1 x.2.2
  let p : Pg (List Str × Dag (hist c) × Named) := do let x ← A; let _ ← w x; pure x
  p.Short q n → p.chance (fun E x => Pair E ((w x).log E) ∨ Slip ((w x).log E)) [] ≤ (q * (q + n + 1) / 2 ^ 256 + 4 * c.room * q / 2 ^ 192 : ℝ)
/-- Safe and Rare joined: that for some tests (which may read H) the chain is taken, Extracted holds and a claim fails, is as rare. -/
def Joined : Prop := ∀ c (A : Pg (List Str × Dag (hist c) × Named)) (q n : Nat), c.Ok →
  let w := fun acc (x : List Str × Dag (hist c) × Named) => world c (hist c) acc x.1 x.2.1 x.2.2
  let p : Pg (List Str × Dag (hist c) × Named) := do let x ← A; let _ ← w (fun _ _ _ => true) x; pure x
  p.Short q n → p.chance (fun E x => ∃ vf acc r, let E : Env := ⟨E.H, vf⟩; let L := (w acc x).log E; (w acc x).run E = some r ∧
    Extracted r acc x.1 ∧ ¬ ∃ B, Funds c E L r B ∧ Kept c E r B ∧ (Forge L r x.2.2.safe ∨ Auth c E L r x.2.2.safe B)) [] ≤
    (q * (q + n + 1) / 2 ^ 256 + 4 * c.room * q / 2 ^ 192 : ℝ)
/-- The program's hash calls with its result dropped: signature tests and says are skipped, and a failure or a value both end in done (). Scarce: any program, also one that fails, under any signature test: a pair in its log is rare (not joined to Live). Shorts: every program is Short. -/
def Pg.whole : Pg α → Pg Unit
  | ask u k => ask u fun w => (k w).whole | sig _ _ _ _ k | say _ _ k => k.whole | _ => done ()
def Scarce : Prop := ∀ (α : Type) (p : Pg α) (q n : Nat), p.Short q n →
  p.whole.chance (fun E _ => ∃ vf, Pair E (p.log ⟨E.H, vf⟩)) [] ≤ (q * (q + n + 1) / 2 ^ 256 : ℝ)
def Shorts : Prop := ∀ (α : Type) (p : Pg α), ∃ q n, p.Short q n
/-- chance is a probability: the sure event has chance 1, a new call gives each word with chance 2^-256, two different calls agree with chance 2^-256,
and a repeat gets its old answer. -/
def Fair : Prop := (∀ (α : Type) (p : Pg α) tb, p.whole.chance (fun _ _ => True) tb = 1) ∧
  (∀ u w, (Pg.ask u .done).chance (fun E x => x = w ∧ E.H u = w) [] = 1 / 2 ^ 256) ∧
  (∀ u v, u ≠ v → (Pg.ask u fun _ => .ask v .done).chance (fun E _ => E.H u = E.H v) [] = 1 / 2 ^ 256) ∧
  ∀ u, (Pg.ask u fun w => .ask u fun w' => .done (w, w')).chance (fun _ x => x.1 = x.2) [] = 1
end PrimeDesign
