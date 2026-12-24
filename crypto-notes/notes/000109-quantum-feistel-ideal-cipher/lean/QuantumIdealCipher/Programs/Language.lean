import QuantumIdealCipher.Oracles.Entries
import QuantumIdealCipher.Background.Forms

/-! # A language for test circuits

The simulator and the map between the worlds are written in a small reversible language, which `Compiler` turns into
test circuits. It stands for the paper's conventions on pseudocode (Section 9.1).

Its symbolic meaning, `Runs`, hides three things: scratch registers, a pool of fresh uniform words, and the table of the
compressed oracle that answers the queries. The oracle appears as one total function on formal sums, fixed in advance,
and a fresh word may be given any name under which it would be uniform. So no change of variables is ever needed. -/

noncomputable section
namespace QuantumIdealCipher

/-- A program with an oracle of shape `σ`, a control register `C`, word registers `W`, and read-only control data in
`E`. An instruction that overwrites something also says how to get it back. -/
inductive Program (σ : Shape) (C W : Type) : Type → Type 1
  | skip {E} : Program σ C W E
  | seq {E} (p q : Program σ C W E) : Program σ C W E
  /-- Runs `p` backwards. -/
  | inv {E} (p : Program σ C W E) : Program σ C W E
  /-- Calls `p` with the argument `f e`. -/
  | call {E E'} (p : Program σ C W E') (f : E → E') : Program σ C W E
  /-- Runs `p` if the condition holds. It must still hold afterwards. -/
  | when {E} (cond : E → C → Bool) (p : Program σ C W E) : Program σ C W E
  /-- Applies `f` to the control value. `undo` must give back the old value. -/
  | control {E} (f undo : E → C → C) : Program σ C W E
  /-- Replaces each word by a sum of words. `undo` must give back the old words. -/
  | assign {E} (M undo : E → C → W → Form W) : Program σ C W E
  /-- Puts a fresh uniform word in a register that holds zero. -/
  | draw {E} (i : W) : Program σ C W E
  /-- Adds the oracle's answer at a point, if one is given, to the registers `target`. The point must not change. -/
  | query {E} (point : E → C → Option (Point σ (Form W))) (target : Fin σ.width → W) : Program σ C W E
  /-- Makes tests of one kind, computes a value from the outcomes by `before`, and runs `body` with that value. To
  erase it, the tests are made again, and `after` must give the same value. -/
  | observe {E I J : Type} [Fintype I] [Fintype J] (kind : TestKind) (test : E → C → I → Form W)
      (before after : E → C → (I → Bool) → J) (body : Program σ C W (E × J)) : Program σ C W E

@[inherit_doc Program] scoped infixr:30 " ;; " => Program.seq

namespace Program
variable {σ : Shape} {C W V E ι : Type}

/-- Runs `body i` for each `i` in a list that is fixed in advance. -/
def each : List ι → (ι → Program σ C W E) → Program σ C W E
  | [], _ => .skip
  | i :: l, body => body i ;; each l body

/-! ## Costs -/

/-- Adds up a price for each query, for each draw, and for each batch of tests according to their kind and number. -/
def price {M : Type} [AddCommMonoid M] (perQuery perDraw : M) (perBatch : TestKind → ℕ → M) :
    {E : Type} → Program σ C W E → M
  | _, .seq p q => p.price perQuery perDraw perBatch + q.price perQuery perDraw perBatch
  | _, .inv p | _, .call p _ | _, .when _ p => p.price perQuery perDraw perBatch
  | _, .draw _ => perDraw
  | _, .query _ _ => perQuery
  | _, @observe _ _ _ _ I _ _ _ kind _ _ _ body =>
    perBatch kind (Fintype.card I) + body.price perQuery perDraw perBatch
  | _, .skip | _, .control _ _ | _, .assign _ _ => 0

/-- The number of queries. -/
def queries (p : Program σ C W E) : ℕ := p.price 1 0 fun _ _ => 0

/-- The number of fresh words. -/
def draws (p : Program σ C W E) : ℕ := p.price 0 1 fun _ _ => 0

/-- A batch of `d` tests costs `√d`, and is made twice. -/
def cost (p : Program σ C W E) (kind : TestKind) : ℝ := p.price 0 0 fun k d => if k = kind then 2 * √d else 0

/-! ## Symbolic meaning -/

variable [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V] (O : Oracle σ V) (K : Submodule F2 V)

/-- The outcome of a uniformity test, when the words in the hidden table of the oracle count among the other words. -/
def Uniform (x : W → V) (u : Form W) : Prop :=
  ∃ f : V →ₗ[F2] F2, (∀ v ∈ K, f v = 0) ∧ (∀ i, f (x i) = u i) ∧
    ∀ e ∈ O.held (K ⊔ .span F2 (Set.range x)), ∀ p, f (e.word p) = 0

open Classical in
/-- The outcome of a test on the words `x`. -/
def outcome : TestKind → (W → V) → Form W → Bool
  | .equality, x, a => combine x a = 0
  | .uniformity, x, u => Uniform O K x u

/-- With the oracle `O`, and the words in `K` known outside, the program takes one symbolic state to another. -/
def Runs : {E : Type} → Program σ C W E → E → C × (W → V) → C × (W → V) → Prop
  | _, .skip, _, s, t => t = s
  | _, .seq p q, e, s, t => ∃ m, p.Runs e s m ∧ q.Runs e m t
  | _, .inv p, e, s, t => p.Runs e t s
  | _, .call p f, e, s, t => p.Runs (f e) s t
  | _, .when cond p, e, s, t => if cond e s.1 then p.Runs e s t ∧ cond e t.1 else t = s
  | _, .control f undo, e, s, t => t = (f e s.1, s.2) ∧ undo e t.1 = s.1
  | _, .assign M undo, e, s, t =>
    t.1 = s.1 ∧ (∀ i, t.2 i = combine s.2 (M e s.1 i)) ∧ ∀ i, s.2 i = combine t.2 (undo e s.1 i)
  | _, .draw i, _, s, t => s = (t.1, Function.update t.2 i 0) ∧ Uniform O K t.2 (.reg i)
  | _, .query point target, e, s, t => t.1 = s.1 ∧
    match point e s.1 with
    | none => t.2 = s.2
    | some z => z.map (combine t.2) = z.map (combine s.2) ∧
      ∀ i, t.2 i = s.2 i + ∑ l, if target l = i then O.answer (z.map (combine s.2)) l else 0
  | _, @observe _ _ _ _ _ _ _ _ kind test before after body, e, s, t =>
    ∃ j, before e s.1 (fun i => outcome O K kind s.2 (test e s.1 i)) = j ∧ body.Runs (e, j) s t ∧
      after e t.1 (fun i => outcome O K kind t.2 (test e t.1 i)) = j

/-- The program takes every state in `P` to one in `Q`, and every state in `Q` is reached in this way. The
second half makes the notion symmetric, so that it also says what the program does when it is run backwards. -/
def Takes (p : Program σ C W E) (e : E) (P Q : C × (W → V) → Prop) : Prop :=
  (∀ s, P s → ∃ t, Q t ∧ p.Runs O K e s t) ∧ ∀ t, Q t → ∃ s, P s ∧ p.Runs O K e s t

end Program
end QuantumIdealCipher
