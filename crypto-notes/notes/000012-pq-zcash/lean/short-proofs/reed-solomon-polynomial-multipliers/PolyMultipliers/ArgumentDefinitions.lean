import PolyMultipliers.ProtocolDefinitions
/-!
# Definitions for the non-interactive argument

Only definitions. An answer of the random oracle is a label in `Lab` and further bits in `Ext`.
-/
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels
section Oracle
variable {Tr Str Ans Col Lab Ext Pos : Type}

/-- A format for a protocol: how each message is parsed from a string (which also holds the nonce),
and how each challenge is decoded from an answer. Both may fail. -/
def Proto.Format (Str Ans : Type) : Proto Tr → Type
  | .done _ => Unit
  | .send Msg next => (Str → Option Msg) × ∀ m, Format Str Ans (next m)
  | @coin _ _ Ch _ next => (Ans → Option Ch) × ∀ c, Format Str Ans (next c)

/-- A position in a protocol: what is left to run, with its format. -/
abbrev Node (Tr Str Ans : Type) : Type 1 := Σ π : Proto Tr, π.Format Str Ans

/-- One round: parse the messages up to the next challenge from `s`, decode the challenge from `a`. -/
def Proto.step (s : Str) (a : Ans) : (π : Proto Tr) → π.Format Str Ans → Option (Node Tr Str Ans)
  | .done _, _ => none
  | .send _ next, f => (f.1 s).bind fun m => step s a (next m) (f.2 m)
  | @coin _ _ _ _ next, f => (f.1 a).map fun c => ⟨next c, f.2 c⟩

/-- In every round an answer decodes to each challenge with probability at most `γ / |Ch|`
(`γ = 2^(-g)` for `g` bits of grinding), and `γ` times the round's error is at most `ε`. -/
def Proto.Ground [Fintype Ans] (ε : ℝ) : (π : Proto Tr) → π.Format Str Ans → Prop
  | .done _, _ => True
  | .send _ next, f => ∀ m, Ground ε (next m) (f.2 m)
  | @coin _ ε' Ch _ next, f => (∃ γ : ℝ≥0, γ * ε' ≤ ε ∧
      ∀ c, Pr (fun a => f.1 a = some c) ≤ γ / Fintype.card Ch) ∧ ∀ c, Ground ε (next c) (f.2 c)

/-- Tagged queries. `first` is the chain query of round 1, whose message is the Merkle root. -/
inductive Query (Col Lab Str : Type)
  | leaf (c : Col)
  | node (depth : ℕ) (left right : Lab)
  | init
  | first (prev root : Lab) (s : Str)
  | chain (i : ℕ) (prev : Lab) (s : Str)

/-- The list of queries and answers, newest first. -/
abbrev Log (Col Lab Ext Str : Type) : Type := List (Query Col Lab Str × Lab × Ext)

/-- A deterministic algorithm that asks an oracle with inputs `Inp` and answers `Ans`. -/
inductive Prog (Inp Ans : Type)
  | stop
  | ask (x : Inp) (next : Ans → Prog Inp Ans)

/-- It makes at most `n` queries. -/
def Prog.Bound {Inp : Type} : Prog Inp Ans → ℕ → Prop
  | .stop, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, n + 1 => ∀ a, Bound (next a) n

/-- The query list of a run with the oracle `H`; `tag` reads an input as a tagged query. -/
def Prog.run {Inp : Type} (tag : Inp → Query Col Lab Str) (H : Inp → Lab × Ext) :
    Prog Inp (Lab × Ext) → Log Col Lab Ext Str → Log Col Lab Ext Str
  | .stop, log => log
  | .ask x next, log => run tag H (next (H x)) ((tag x, H x) :: log)

variable (log : Log Col Lab Ext Str)

/-- The log holds a Merkle path from the label, at the given depth, along the bits, to a column. -/
inductive Path : ℕ → Lab → List Bool → Col → Prop
  | leaf {d c a} : (.leaf c, a) ∈ log → Path d a.1 [] c
  | node {d l r a b p c} : (.node d l r, a) ∈ log → Path (d + 1) (bif b then r else l) p c →
      Path d a.1 (b :: p) c

/-- The log holds a chain of `i` rounds with the given root that ends in the label and position. -/
inductive Chain (start : Node Tr Str (Lab × Ext)) (root : Lab) :
    ℕ → Lab → Node Tr Str (Lab × Ext) → Prop
  | first {a₀ s a p} : (.init, a₀) ∈ log → (.first a₀.1 root s, a) ∈ log →
      start.1.step s a start.2 = some p → Chain start root 1 a.1 p
  | chain {i l p s a p'} : Chain start root i l p → (.chain i l s, a) ∈ log →
      p.1.step s a p.2 = some p' → Chain start root (i + 1) a.1 p'

/-- The oracle that the extractor reads off the log, with default columns where descent fails. -/
noncomputable def descent [Inhabited Col] (path : Pos → List Bool) (root : Lab) (x : Pos) : Col :=
  if h : ∃ c, Path log 0 root (path x) c then h.choose else default

/-- The log holds a proof that the verifier accepts: a complete chain that ends in the transcript
`tr`, and paths to columns at the positions `reads tr` on which `acc` holds. -/
def Accepts (start : Node Tr Str (Lab × Ext)) (path : Pos → List Bool) (reads : Tr → Set Pos)
    (acc : Tr → (Pos → Col) → Prop) (root : Lab) (tr : Tr) : Prop :=
  (∃ i l, Chain log start root i l ⟨.done tr, ()⟩) ∧
    ∃ cols, (∀ x ∈ reads tr, Path log 0 root (path x) (cols x)) ∧ acc tr cols
end Oracle

section Clear
variable {B K L W M Ch Q St Col : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-- The clear part of a transcript of the compiled proof. -/
structure Transcript (K L W M Ch Q St : Type) [Field K] [Field L] (s N : ℕ) where
  χ : Ch
  g : Fin s → M → degreeLT K N
  st : St
  fin : Final (W × M) L
  q : Q

/-- The compiled proof without its oracle. -/
noncomputable def clear (K : Type) [Field K] (s N : ℕ) (ε₁ : ℝ≥0)
    (π : Ch → St → Proto (Final (W × M) L)) (εq : ℝ≥0) (Q : Type) [Fintype Q] :
    Proto (Transcript K L W M Ch Q St s N) :=
  .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π χ st).bind fun o =>
  .coin εq Q fun q => .done ⟨χ, g, st, o, q⟩

/-- The state of the oracle verifier for the columns `cols`; a column holds offsets and rows. -/
noncomputable def Transcript.state {N : ℕ} (tr : Transcript K L W M Ch Q St s N)
    (z : Ch → Fin s → W → K[X]) (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (cols : Dom → Col) : State St W M L Dom :=
  ⟨tr.st, fun i c x => row (cols x) i c, agree (fun a c x => off (cols x) a c)
    (fun i c x => row (cols x) i c) (z tr.χ) fun a c => tr.g a c, tr.fin⟩
end Clear
end PolyMultLevels
