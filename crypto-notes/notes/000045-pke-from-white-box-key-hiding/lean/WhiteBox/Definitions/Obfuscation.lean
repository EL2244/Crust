import WhiteBox.Definitions.Settings

/-! # One-way functions and obfuscation as oracles (Section 8.2) -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-! ## Circuits with oracle gates -/

/-- A query to the one-way function, to the obfuscator, or to the evaluator of obfuscated programs. -/
inductive Query (α : Type)
  | f (x : α)
  | obf (C r : α)
  | eval (h x : α)

def Query.map {α β : Type} (φ : α → β) : Query α → Query β
  | f x => f (φ x)
  | obf C r => obf (φ C) (φ r)
  | eval h x => eval (φ h) (φ x)

/-- A gate is the NAND of two wires, or bit `i` of the answer to a query whose arguments are lists of wires. -/
inductive OracleGate
  | nand (i j : ℕ)
  | query (q : Query (List ℕ)) (i : ℕ)

/-- The wires of a circuit are numbered: first the inputs, and then the gates. -/
structure OracleCircuit where
  inputs : ℕ
  gates : List OracleGate
  outputs : List ℕ

/-- The bits of `x` at the given positions. A position that does not exist holds 0. -/
def bitsAt (x : BitString) (positions : List ℕ) : BitString := positions.map (x.getD · false)

/-- The value of a gate, given the values of the earlier wires. -/
def OracleGate.value (Γ : Query BitString → BitString) (wires : BitString) : OracleGate → Bool
  | nand i j => !(wires.getD i false && wires.getD j false)
  | query q i => (Γ (q.map (bitsAt wires))).getD i false

/-- The function `C^Γ`. -/
def OracleCircuit.run (C : OracleCircuit) (Γ : Query BitString → BitString) (x : BitString) : BitString :=
  bitsAt (C.gates.foldl (fun wires g => wires ++ [g.value Γ wires]) (bitsAt x (List.range C.inputs))) C.outputs

/-! The description `encode C` of a circuit lists its parts. Wire numbers are written in unary, so its length `codeLength C`
depends on the wiring. Any two circuits can be padded to the same length with one idle gate each. -/

instance {α : Type} [Coded α] : Coded (Query α) :=
  .comap (β := α ⊕ α × α ⊕ α × α) (fun | .f x => .inl x | .obf C r => .inr (.inl (C, r)) | .eval h x => .inr (.inr (h, x)))
    (by rintro (_ | _ | _) (_ | _ | _) <;> simp)

instance : Coded OracleGate :=
  .comap (β := ℕ × ℕ ⊕ Query (List ℕ) × ℕ) (fun | .nand i j => .inl (i, j) | .query q i => .inr (q, i))
    (by rintro (_ | _) (_ | _) <;> simp)

instance : Coded OracleCircuit :=
  .comap (fun C : OracleCircuit => (C.inputs, C.gates, C.outputs)) (by rintro ⟨⟩ ⟨⟩; simp)

/-! ## Obfuscation oracles -/

/-- An obfuscation oracle `Γ = (f, Obf, Eval)`. The circuits that it obfuscates may have gates for all three functions. The
lengths of the outputs are those of the oracle that the proof builds. They are stated here so that a construction may rely on
them, and so that every answer is short enough to read. -/
structure ObfuscationOracle where
  ask : Query BitString → BitString
  eval_obf : ∀ (C : OracleCircuit) r x, ask (.eval (ask (.obf (encode C) r)) x) = C.run ask x
  length_f : ∀ x, (ask (.f x)).length = 2 * x.length
  length_obf : ∀ C r, (ask (.obf C r)).length = C.length + 4 * r.length + 1
  length_eval : ∀ h x, (ask (.eval h x)).length ≤ h.length

open Classical in
/-- A machine reads the answers of `Γ` bit by bit, asking whether bit `i` of the answer to `q` is `b`. -/
def ObfuscationOracle.oracle (Γ : ObfuscationOracle) : Oracle :=
  fun z => ∃ (q : Query BitString) (i : ℕ) (b : Bool), z = encode (q, i, b) ∧ (Γ.ask q)[i]? = some b

/-! ## Their security -/

/-- A uniform string of `n` bits. -/
def randomString (n : ℕ) : Law BitString := law fun r : Fin n → Bool => List.ofFn r

/-- A **polynomial-query adversary** is a probabilistic oracle machine that always halts, after any amount of time.
Whatever its coins `ρ` and the answers, its queries and its output have polynomial total length. -/
structure QueryAdversary (α β : Type) [Primcodable α] [Coded α] [Coded β]
    extends OracleAlgorithm (α × BitString) BitString Bool β where
  coins : α → ℕ
  computable :
    Computable coins ∧ Computable rounds ∧ Computable₂ query ∧ Computable₂ fun x answers => encode (output x answers)
  cost : ∃ c : ℕ, ∀ x ρ answers, ρ.length = coins x → answers.length ≤ rounds (x, ρ) →
    rounds (x, ρ) + (query (x, ρ) answers).length + codeLength (output (x, ρ) answers) ≤ (codeLength x + 1) ^ c

/-- The distribution of its output on the input `x`, with the oracle `O`. -/
def QueryAdversary.result {α β : Type} [Primcodable α] [Coded α] [Coded β] (A : QueryAdversary α β) (O : Oracle) (x : α) :
    Law β := (randomString (A.coins x)).map fun ρ => A.run O (x, ρ)

/-- Its output if its coins are read from `ρ`. -/
def QueryAdversary.runOn {α β : Type} [Primcodable α] [Coded α] [Coded β] (A : QueryAdversary α β) (O : Oracle)
    (ρ : BitString) (x : α) : β := A.run O (x, bitsAt ρ (List.range (A.coins x)))

namespace ObfuscationOracle
variable (Γ : ObfuscationOracle)

/-- The probability that `A` inverts `f` on a uniform input of `t` bits. -/
def inversion (t : ℕ) (A : BitString → Law BitString) : ℝ :=
  (randomString t).ex fun x => (A (Γ.ask (.f x))).pr fun x' => Γ.ask (.f x') = Γ.ask (.f x)

open Classical in
/-- The expected payoff in the indistinguishability game. The adversary chooses two circuits and keeps a state. If the
circuits have the same length and the same function, it receives an obfuscation of one of them, and wins or loses 1 by its
guess. -/
def payoff (t : ℕ) (choose : Law (OracleCircuit × OracleCircuit × BitString))
    (guess : BitString → BitString → Law Bool) : ℝ :=
  choose.ex fun (C₀, C₁, state) =>
    if codeLength C₀ = codeLength C₁ ∧ C₀.run Γ.ask = C₁.run Γ.ask then
      (unif Bool).ex fun β => (randomString t).ex fun r =>
        (guess state (Γ.ask (.obf (encode (if β then C₁ else C₀)) r))).ex fun β' => if β' = β then 1 else -1
    else 0

/-- The function `f` is one-way, and `Obf` is an indistinguishability obfuscator, for polynomial-query adversaries with the
oracles `Γ` and `B`. The state that `choose` passes to `guess` is part of its output, and so has polynomial length. The two
stages have coins of their own, or they share all their coins, however many, so that `guess` can recover all that `choose`
knew. -/
structure Withstands (B : Oracle) : Prop where
  oneWay : ∀ A : QueryAdversary (ℕ × BitString) BitString,
    Negligible fun t => Γ.inversion t fun y => A.result (Γ.oracle.join B) (t, y)
  obfuscates : ∀ (choose : QueryAdversary ℕ (OracleCircuit × OracleCircuit × BitString))
      (guess : QueryAdversary (ℕ × BitString × BitString) Bool),
    Negligible fun t =>
      Γ.payoff t (choose.result (Γ.oracle.join B) t) fun state h => guess.result (Γ.oracle.join B) (t, state, h)
  obfuscatesWithMemory : ∀ (choose : QueryAdversary ℕ (OracleCircuit × OracleCircuit × BitString))
      (guess : QueryAdversary (ℕ × BitString × BitString) Bool),
    Negligible fun t => (randomString (choose.coins t)).ex fun ρ =>
      Γ.payoff t (.pure (choose.run (Γ.oracle.join B) (t, ρ))) fun state h =>
        .pure (guess.runOn (Γ.oracle.join B) ρ (t, state, h))

/-- The output of `f` on a uniform input looks uniform to the same adversaries. -/
def IsPseudorandom (B : Oracle) : Prop :=
  ∀ D : QueryAdversary (ℕ × BitString) Bool, Negligible fun t =>
    ((randomString t).ex fun x => (D.result (Γ.oracle.join B) (t, Γ.ask (.f x))).pr (· = true)) -
      (randomString (2 * t)).ex fun y => (D.result (Γ.oracle.join B) (t, y)).pr (· = true)

end ObfuscationOracle
end WhiteBox
