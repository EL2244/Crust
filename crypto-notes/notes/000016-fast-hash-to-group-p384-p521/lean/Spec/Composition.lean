import Spec.Game

/-!
# Security games that use the construction

Definitions only. A game asks the construction and calls an adversary; the adversary asks the primitive and
keeps one state through all calls (a single-stage game). To use an oracle of the game, such as a signer, the
adversary replies with its query and is called again with the answer. Budgets hold for all answers and coins.
-/
namespace HashToGroup.Game

section Programs
variable {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type}

/-- One program, then another on its result. -/
def Prog.bind : Prog Q A α → (α → Prog Q A β) → Prog Q A β
  | .ret a, f => f a
  | .ask q k, f => .ask q fun a => (k a).bind f
  | .rand p k, f => .rand p fun ω => (k ω).bind f

/-- Every question q is answered by the program g q, which keeps a state. -/
def Prog.via (g : (q : Q) → σ → Prog Q' A' (A q × σ)) : Prog Q A α → σ → Prog Q' A' (α × σ)
  | .ret a, s => .ret (a, s)
  | .ask q k, s => (g q s).bind fun r => (k r.1).via g r.2
  | .rand p k, s => .rand p fun ω => (k ω).via g s

/-- Every question q is asked as e q, and the answer is read through back q. -/
def Prog.rename (e : Q → Q') (back : (q : Q) → A' (e q) → A q) : Prog Q A α → Prog Q' A' α
  | .ret a => .ret a
  | .ask q k => .ask (e q) fun a => (k (back q a)).rename e back
  | .rand p k => .rand p fun ω => (k ω).rename e back

/-- The questions, q counted w q times, number at most n, whatever the answers and the coins. -/
def Prog.Cost (w : Q → ℕ) : Prog Q A α → ℕ → Prop
  | .ret _, _ => True
  | .ask q k, n => w q ≤ n ∧ ∀ a, (k a).Cost w (n - w q)
  | .rand _ k, n => ∀ ω, (k ω).Cost w n

end Programs

variable {I M X Y Z : Type} {R : I → Type}

/-- An adversary: on a call i it replies in R i, with its own state and access to an oracle from M to X. -/
structure Adversary (R : I → Type) (M X : Type) where
  State : Type
  init : State
  step : (i : I) → State → Prog M (fun _ => X) (R i × State)

/-- The two interfaces of a game: inl i calls the adversary, inr m asks the construction. -/
abbrev Reply (R : I → Type) (M Z : Type) : I ⊕ M → Type
  | .inl i => R i
  | .inr _ => Z

/-- A game; true means that the adversary has won. -/
abbrev SecurityGame (R : I → Type) (M Z : Type) := Prog (I ⊕ M) (Reply R M Z) Bool

/-- The adversary whose questions are answered by the simulator. -/
def Adversary.compose (A : Adversary R M X) (S : Simulator M X Y) : Adversary R M Y where
  State := A.State × S.State
  init := (A.init, S.init)
  step i s := ((A.step i s.1).via S.step s.2).bind fun r => .ret (r.1.1, r.1.2, r.2)

/-- A call runs the adversary, whose questions go to the left; a question of the game goes to the right. -/
def Adversary.serve (A : Adversary R M X) :
    (q : I ⊕ M) → A.State → Prog (M ⊕ M) (Answer M X Z) (Reply R M Z q × A.State)
  | .inl i, s => (A.step i s).rename .inl fun _ x => x
  | .inr m, s => .ask (.inr m) fun z => .ret (z, s)

/-- Game and adversary as one program. -/
def against (G : SecurityGame R M Z) (A : Adversary R M X) : Prog (M ⊕ M) (Answer M X Z) Bool :=
  (G.via A.serve A.init).bind fun r => .ret r.1

/-- Weight a for the left interface and b for the right one. -/
def weights {Q Q' : Type} (a b : ℕ) : Q ⊕ Q' → ℕ
  | .inl _ => a
  | .inr _ => b

/-- The rest of the game is the same program after answers of the construction that r relates. -/
def Respects (r : Z → Z → Prop) : SecurityGame R M Z → Prop
  | .ret _ => True
  | .ask (.inl _) k => ∀ a, Respects r (k a)
  | .ask (.inr _) k => (∀ z z', r z z' → k z = k z') ∧ ∀ z, Respects r (k z)
  | .rand _ k => ∀ ω, Respects r (k ω)

open scoped Classical in
/-- An example: the adversary names a message and wins if the answer of the construction lies in B. -/
noncomputable def targetGame (B : Finset Z) : SecurityGame (fun _ : Unit => M) M Z :=
  .ask (.inl ()) fun m : M => .ask (.inr m) fun z : Z => .ret (decide (z ∈ B))

open scoped Classical in
/-- The adversary names a message m and a number k, and wins if the answer of the construction on m is k P. -/
noncomputable def logGame [AddCommGroup Z] (P : Z) : SecurityGame (fun _ : Unit => M × ℤ) M Z :=
  .ask (.inl ()) fun a : M × ℤ => .ask (.inr a.1) fun z : Z => .ret (decide (z = a.2 • P))

/-- A program for the logarithm of Q to the base P. Its oracle is its own table of random numbers r, and it
answers the questions of the adversary by Q + r P. -/
def logSolver [AddCommGroup Z] (n : ℕ) (P Q : Z) (A : Adversary (fun _ : Unit => M × ℤ) M Z) :
    Prog M (fun _ => Fin n) ℤ :=
  ((A.step () A.init).rename id fun _ (r : Fin n) => Q + r.1 • P).bind fun a => .ask a.1.1 fun r => .ret (a.1.2 - r.1)

variable [DecidableEq M] [Fintype X] [Nonempty X]

/-- The world of a game: the adversary asks a random oracle h, and the construction is m ↦ f (h m). -/
noncomputable def gameWorld (f : X → Z) (A : Adversary R M X) :
    Oracle (I ⊕ M) (Reply R M Z) (A.State × (M → Option X))
  | .inl i, (s, T) => ((A.step i s).run randomOracle T).map fun r => (r.1.1, r.1.2, r.2)
  | .inr m, (s, T) => (randomOracle m T).map fun r => (f r.1, s, r.2)

/-- The probability that the adversary wins. With f the identity, game and adversary share one random oracle. -/
noncomputable def win (f : X → Z) (G : SecurityGame R M Z) (A : Adversary R M X) : ℝ :=
  G.accept (gameWorld f A) (A.init, fun _ => none)

end HashToGroup.Game
