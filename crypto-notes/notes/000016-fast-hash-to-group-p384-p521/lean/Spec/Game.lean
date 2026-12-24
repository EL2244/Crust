import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-!
# The indifferentiability game

Definitions only. A program may ask an oracle, draw from any discrete distribution, and compute without
limit. Random oracles are sampled lazily, so the set of messages may be infinite.
-/
namespace HashToGroup.Game
open Function

/-- Programs with questions in Q, answers in A q and result in α. -/
inductive Prog (Q : Type) (A : Q → Type) (α : Type) : Type 1
  | ret : α → Prog Q A α
  | ask : (q : Q) → (A q → Prog Q A α) → Prog Q A α
  | rand : {Ω : Type} → PMF Ω → (Ω → Prog Q A α) → Prog Q A α

/-- The program asks at most n questions, whatever the answers and the coins. -/
def Prog.Asks {Q A α} : Prog Q A α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ _, 0 => False
  | .ask _ k, n + 1 => ∀ a, (k a).Asks n
  | .rand _ k, n => ∀ ω, (k ω).Asks n

/-- An oracle with state σ. -/
abbrev Oracle (Q : Type) (A : Q → Type) (σ : Type) := (q : Q) → σ → PMF (A q × σ)

/-- The law of the result and of the oracle's last state. -/
noncomputable def Prog.run {Q A α σ} (O : Oracle Q A σ) : Prog Q A α → σ → PMF (α × σ)
  | .ret a, s => PMF.pure (a, s)
  | .ask q k, s => (O q s).bind fun r => (k r.1).run O r.2
  | .rand p k, s => p.bind fun ω => (k ω).run O s

variable {M X Y : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- A random oracle from M to X: a repeated question gets the stored answer, a new one a uniform answer. -/
noncomputable def randomOracle : Oracle M (fun _ => X) (M → Option X) := fun m T =>
  match T m with
  | some x => PMF.pure (x, T)
  | none => (PMF.uniformOfFintype X).map fun x => (x, update T m (some x))

/-- The two interfaces: inl m asks the primitive (answer in X), inr m the construction (answer in Y). -/
abbrev Answer (M X Y : Type) : M ⊕ M → Type
  | .inl _ => X
  | .inr _ => Y

/-- A distinguisher. -/
abbrev Distinguisher (M X Y : Type) := Prog (M ⊕ M) (Answer M X Y) Bool

/-- A simulator: a program for each question to the primitive, with its own state and access to an oracle
from M to Y. It is run on questions to the primitive only and sees nothing else. -/
structure Simulator (M X Y : Type) where
  State : Type
  init : State
  step : M → State → Prog M (fun _ => Y) (X × State)

/-- The real world: a random oracle h, and the construction m ↦ f (h m). -/
noncomputable def realWorld (f : X → Y) : Oracle (M ⊕ M) (Answer M X Y) (M → Option X)
  | .inl m, T => randomOracle m T
  | .inr m, T => (randomOracle m T).map fun r => (f r.1, r.2)

/-- The ideal world: the simulator with access to a random oracle F, and F itself. -/
noncomputable def idealWorld (S : Simulator M X Y) :
    Oracle (M ⊕ M) (Answer M X Y) (S.State × (M → Option Y))
  | .inl m, (s, T) => ((S.step m s).run randomOracle T).map fun r => (r.1.1, r.1.2, r.2)
  | .inr m, (s, T) => (randomOracle m T).map fun r => (r.1, s, r.2)

/-- The probability that the program returns true. -/
noncomputable def Prog.accept {Q A σ} (D : Prog Q A Bool) (O : Oracle Q A σ) (s : σ) : ℝ :=
  (((D.run O s).map Prod.fst) true).toReal

/-- The advantage of D in telling the two worlds apart, all tables being empty at the start. -/
noncomputable def advantage (f : X → Y) (S : Simulator M X Y) (D : Distinguisher M X Y) : ℝ :=
  |D.accept (realWorld f) (fun _ => none) - D.accept (idealWorld S) (S.init, fun _ => none)|

/-- m ↦ f (h m) is indifferentiable from a random oracle to Y, with simulator S and error ε a question. -/
def Indifferentiable (f : X → Y) (S : Simulator M X Y) (ε : ℝ) : Prop :=
  ∀ (q : ℕ) (D : Distinguisher M X Y), D.Asks q → advantage f S D ≤ q * ε

/-- The simulator made from a sampler with uniform coins in Ω: on a new question m it asks F(m) once,
samples, and remembers the answer. -/
noncomputable def samplerSim {Ω : Type} [Fintype Ω] [Nonempty Ω] (sample : Y → Ω → X) : Simulator M X Y where
  State := M → Option X
  init := fun _ => none
  step m s :=
    match s m with
    | some x => .ret (x, s)
    | none => .ask m fun y => .rand (PMF.uniformOfFintype Ω) fun ω =>
        .ret (sample y ω, update s m (some (sample y ω)))

open scoped Classical in
/-- Statistical distance between (x, f x) for uniform x and (sample y ω, y) for uniform y and ω. -/
noncomputable def jointDist {Ω : Type} [Fintype Ω] (f : X → Y) (sample : Y → Ω → X) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, |(if f x = y then 1 else 0 : ℝ) / Fintype.card X
    - (Finset.univ.filter fun ω => sample y ω = x).card / (Fintype.card Y * Fintype.card Ω)|

end HashToGroup.Game
