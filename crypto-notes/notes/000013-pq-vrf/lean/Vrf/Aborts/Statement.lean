import Vrf.Qrom.Statement.Hide
/-! # Fiat-Shamir with aborts: a prover of finite precision against a simulator that programs what it shows

An *attempt* draws a state, hashes a point that the state fixes, and gives a verdict. Some verdicts show the state, and the others
only name the step that dropped it. The player is all that surrounds the attempts: an attacker inside the honest code. This is
steps 2 to 4 of Theorem 4 of d-lattice. -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Quantum Core Qrom
variable {Z X Y Req S Vd W : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]

inductive Call (Z X Req : Type) | other (z : Z) | hash (x : X) | attempt (r : Req)
abbrev Call.Reply (V : Z → Type) (Y Vd : Type) : Call Z X Req → Type | .other z => V z | .hash _ => Y | .attempt _ => Vd
abbrev Player (V : Z → Type) (X Y Req Vd : Type) := Prog (Call Z X Req) (Call.Reply V Y Vd) Prop
abbrev Below (V : Z → Type) (X Y : Type) := Prog (Z ⊕ X) (Two V fun _ => Y)
/-- How an attempt draws its state, and its verdict on the hash's answer. -/
structure Prover (Y Req S Vd : Type) where
  (start : Req → PMF S) (verdict : Req → S → Y → PMF Vd)
variable (point : Req → S → X) (shown : Vd → Bool) (E : Env Z V) (first : Prog Z V W) (rest : W → Player V X Y Req Vd)
/-- The other oracles, beside the random oracle. -/
def world : Env (Z ⊕ X) (Two V fun _ : X => Y) := beside E (.random fun _ => unif Y)
/-- The real game. -/
def real (F : Prover Y Req S Vd) : ℝ := (world E).Pr do
  (rest (← left first)).via (R' := Two V fun _ : X => Y) fun
    | .other z => call (R := Two V _) (.inl z)
    | .hash x => call (R := Two V fun _ => Y) (.inr x)
    | .attempt r => do let y ← sample (F.start r); sample (F.verdict r y (← call (R := Two V fun _ => Y) (.inr (point r y))))
/-- An attempt on a fresh answer: the verdict, with the point and the answer if the state is shown. -/
def Prover.joint (G : Prover Y Req S Vd) (r : Req) : PMF (Vd × Option (X × Y)) := do
  let y ← G.start r; let a ← unif Y; let v ← G.verdict r y a
  pure (v, if shown v then some (point r y, a) else none)
/-- The simulator's host holds the programmed points, newest first, and counts attempts. -/
def host (sim : Req → PMF (Vd × Option (X × Y))) :
    (c : Call Z X Req) → List (X × Y) × ℕ → Below V X Y (c.Reply V Y Vd × List (X × Y) × ℕ)
  | .other z, s => (·, s) <$> call (R := Two V _) (.inl z)
  | .hash x, s => (·, s) <$> ((s.1.find? (·.1 = x)).elim (call (R := Two V fun _ => Y) (.inr x)) fun e => pure e.2)
  | .attempt r, s => (fun e => (e.1, e.2.toList ++ s.1, s.2 + 1)) <$> sample (sim r)
def run (sim : Req → PMF (Vd × Option (X × Y))) : PMF (Prop × List (X × Y) × ℕ) :=
  (world E).law do (rest (← left first)).serve (host sim) ([], 0)
/-- The simulated game, and the mean number of its attempts. -/
def simulated (sim : Req → PMF (Vd × Option (X × Y))) : ℝ := mass (run E first rest sim) {r | r.1}
def attempts (sim : Req → PMF (Vd × Option (X × Y))) : ℝ := (mean (run E first rest sim) (·.2.2)).toReal
/-- Each attempt that the player asks for meets `P`. -/
def Only (P : Req → Prop) : Player V X Y Req Vd → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask c k => (∀ r, c = .attempt r → P r) ∧ ∀ a, Only P (k a)

/-- F is the prover as it runs, and G the exact one. A first step, such as key generation, gives w. If w is good, points have mass
at most ε w under G, F is within η₁ and η₂ of G, and `sim` has the law of G's attempts. Each verdict that hides the state lies in `hidden`, of size ν. The
player makes q quantum queries to the hash in d rounds, h classical ones and n attempts. -/
def Claim : Prop := ∀ (Z X Y Req S Vd W : Type) (V : Z → Type) [Fintype Y] [Nonempty Y] (point : Req → S → X) (shown : Vd → Bool)
  (E : Env Z V) (first : Prog Z V W) (rest : W → Player V X Y Req Vd) (F G : Prover Y Req S Vd) sim (good : W → Prop)
  (ε : W → ℝ) (e η₁ η₂ : ℝ) (hidden : Finset Vd) (q d h n : ℕ), Tabled E all → (∀ v, ¬ shown v → v ∈ hidden) →
  (∀ w, Counted (fun c => !c matches .attempt _) (· matches .hash _) 1 q d h (rest w)) →
  (∀ w, Law.Calls (· matches .attempt _) (rest w) n) → 0 ≤ e → 0 ≤ η₁ → 0 ≤ η₂ →
  mean (E.law first) (fun w => if good w then .ofReal (ε w) else 0) ≤ .ofReal e →
  (∀ w, good w → Only (fun r => Spread ((G.start r).map (point r)) (ε w) ∧ statDist (F.start r) (G.start r) ≤ η₁ ∧
    (∀ y a, statDist (F.verdict r y a) (G.verdict r y a) ≤ η₂) ∧ G.joint point shown r = sim r) (rest w)) →
  let gap := |real point E first rest F - simulated E first rest sim|
  let base := mass (E.law first) {w | ¬ good w} + (η₁ + η₂) * attempts E first rest sim
  gap ≤ base + 3 * √((work q d h + n) * (2 * hidden.card + 1) * n * e) ∧
  (q = 0 → gap ≤ base + (h + n) * (2 * hidden.card + 1) * n * e)
end Vrf.Aborts
