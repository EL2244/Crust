import Mathlib
import Shared.Complexity.Definitions.Classes
import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Definitions

Attackers, families of functions with a secret, and obfuscators.

The following come from the shared library. `Str n` is the type of `n`-bit strings, and a `Law` is a finite probability
distribution. `PolyTime`, `Efficient`, `Samplable` and `PPT` speak of one Turing machine, which has fair coins in the last
two, and which is given natural numbers in unary. A `Netlist` describes a circuit whose gates have two inputs. `Negligible`
is Mathlib's `SuperpolynomialDecay`.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-! ## Attackers -/

/-- A randomized algorithm with an input in `X` and an oracle from `Q` to `R`. It chooses each query, and in the end its
output, from its input, its coins and the answers so far. A machine with a query tape has this form, since it can be run
again from the start on the recorded answers. This is the library's `OracleAlgorithm`, with coins, and in a form that lets
the types of queries and answers depend on the security parameter. -/
structure OracleMachine (X Q R : Type) where
  (coins rounds : ℕ)
  query : X × Str coins × List R → Q
  output : X × Str coins × List R → F2

namespace OracleMachine

/-- The list of all the answers that the oracle `O` gives, on the input `x` and the coins `ρ`. -/
def answers {X Q R : Type} (M : OracleMachine X Q R) (x : X) (ρ : Str M.coins) (O : Q → R) : List R :=
  (fun sofar => sofar ++ [O (M.query (x, ρ, sofar))])^[M.rounds] []

/-- The probability that the output is 1. -/
def accepts {X Q R : Type} (M : OracleMachine X Q R) (x : X) (O : Q → R) : ℝ :=
  (unif (Str M.coins)).pr fun ρ => M.output (x, ρ, M.answers x ρ O) = 1

/-- A probabilistic polynomial-time oracle algorithm. It is told a parameter `a`, such as `1ⁿ`. -/
structure IsEfficient {α : Type} [Coded α] {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)]
    (M : ∀ a, OracleMachine (X a) (Q a) (R a)) : Prop where
  coins : PolyTime fun a => (M a).coins
  rounds : PolyTime fun a => (M a).rounds
  query : Efficient fun a => (M a).query
  output : Efficient fun a => (M a).output

end OracleMachine

/-- Most results have two versions: one for attackers without advice, and one for attackers with advice. -/
inductive Attackers
  | uniform
  | nonuniform

/-- The attackers can run the oracle algorithm `M`. A nonuniform attacker receives, beside the parameter, a string of
polynomial length that may depend on the parameter in any way. -/
def Attackers.CanRun {α : Type} [Coded α] {X Q R : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)] :
    Attackers → (∀ a, OracleMachine (X a) (Q a) (R a)) → Prop
  | .uniform, M => OracleMachine.IsEfficient M
  | .nonuniform, M => ∃ (advice : α → List Bool) (c : ℕ), (∀ a, (advice a).length ≤ poly c (codeLength a)) ∧
      OracleMachine.IsEfficient fun p : {p : α × List Bool // p.2 = advice p.1} => M p.val.1

/-- **The assumption.** Some polynomial-time function is one-way: against probabilistic polynomial time in the uniform
version, and against circuits of polynomial size in the nonuniform one. -/
def OneWayFunctionsExist (𝒜 : Attackers) : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), Efficient f ∧
    match 𝒜 with
    | .uniform => UniformlyOneWay (a := fun n => n) f
    | .nonuniform => Polynomially fun n => OneWay (f n)

/-! ## Families of functions with a secret -/

/-- The fraction of the inputs on which two functions differ. -/
def distance {X Y : Type} [Finite X] [Nonempty X] (f g : X → Y) : ℝ := (unif X).pr fun x => f x ≠ g x

/-- Oracle access to `F n w r` hides the secret `w`: no attacker tells it from an independent string `w'`. The secret and the
rest `r` of the key are uniform. -/
def HidesSecret (𝒜 : Attackers) {K X Y : ℕ → Type} [∀ n, Finite (K n)] [∀ n, Nonempty (K n)] [∀ n, Coded (X n)]
    [∀ n, Coded (Y n)] (F : ∀ n, Str n → K n → X n → Y n) : Prop :=
  ∀ D : ∀ n, OracleMachine (Str n) (X n) (Y n), 𝒜.CanRun D → Negligible fun n =>
    (unif (Str n)).ex fun w => (unif (Str n)).ex fun w' => (unif (K n)).ex fun r =>
      (D n).accepts w (F n w r) - (D n).accepts w' (F n w r)

/-- A family of functions on bit strings. At the security parameter `n`, a key consists of an `n`-bit secret and `rest n`
further bits. -/
structure Family where
  (rest inputs outputs : ℕ → ℕ)
  eval : ∀ n, Str n × Str (rest n) → Str (inputs n) → Str (outputs n)

namespace Family

/-- The keys `κ`. The secret is `κ.1`. -/
abbrev Key (F : Family) (n : ℕ) : Type := Str n × Str (F.rest n)

/-- The family is computable in polynomial time. The number of inputs grows strictly, and so determines `n`. -/
structure IsEfficient (F : Family) : Prop where
  rest : PolyTime F.rest
  inputs : PolyTime F.inputs
  outputs : PolyTime F.outputs
  eval : Efficient fun n => Function.uncurry (F.eval n)
  grows : StrictMono F.inputs

/-- Queries do not reveal the secret. -/
def Hides (F : Family) (𝒜 : Attackers) : Prop := HidesSecret 𝒜 fun n w r => F.eval n (w, r)

/-- One probabilistic polynomial-time algorithm reads the secret, with probability `1 - 2⁻ⁿ`, for every key and from every
circuit, of any size, that is wrong on at most a fraction `δ n` of the inputs. -/
def Extractable (F : Family) (δ : ℕ → ℝ) : Prop :=
  ∃ Ext : ∀ n, Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) → Law (Str n), PPT Ext ∧
    ∀ n (κ : F.Key n) C, distance C.run (F.eval n κ) ≤ δ n → 1 - 1 / 2 ^ n ≤ (Ext n C).pr (· = κ.1)

end Family

/-- A family as in Section 3: a function `eval n k ρ` for each key `k` and each seed `ρ`, and a test for errors that does not
need the seed. The test `errs n k x y y'` looks at the answers `y` and `y'` to the two queries `x` and `partner n k x`. -/
structure CheckedFamily where
  (rest seed inputs outputs : ℕ → ℕ)
  eval : ∀ n, Str n × Str (rest n) → Str (seed n) → Str (inputs n) → Str (outputs n)
  partner : ∀ n, Str n × Str (rest n) → Str (inputs n) → Str (inputs n)
  errs : ∀ n, Str n × Str (rest n) → Str (inputs n) → Str (outputs n) → Str (outputs n) → Bool

namespace CheckedFamily

/-- The keys `k`. The secret is `k.1`. -/
abbrev Key (f : CheckedFamily) (n : ℕ) : Type := Str n × Str (f.rest n)

/-- The family and its test are computable in polynomial time. The number of inputs grows strictly, and so determines `n`. -/
structure IsEfficient (f : CheckedFamily) : Prop where
  rest : PolyTime f.rest
  seed : PolyTime f.seed
  inputs : PolyTime f.inputs
  outputs : PolyTime f.outputs
  eval : Efficient fun n (p : f.Key n × Str (f.seed n) × Str (f.inputs n)) => f.eval n p.1 p.2.1 p.2.2
  partner : Efficient fun n => Function.uncurry (f.partner n)
  errs : Efficient fun n (p : f.Key n × Str (f.inputs n) × Str (f.outputs n) × Str (f.outputs n)) =>
    f.errs n p.1 p.2.1 p.2.2.1 p.2.2.2
  grows : StrictMono f.inputs

/-- The error rate of any function `g` with respect to the key `k` (Definition 3.1). -/
def errorRate (f : CheckedFamily) {n : ℕ} (k : f.Key n) (g : Str (f.inputs n) → Str (f.outputs n)) : ℝ :=
  (unif (Str (f.inputs n))).pr fun x => f.errs n k x (g x) (g (f.partner n k x))

/-- The members of the family have no errors, and a change in some answers adds at most as many errors (equation 3.4). -/
structure MeasuresErrors (f : CheckedFamily) : Prop where
  zero : ∀ n k ρ, f.errorRate k (f.eval n k ρ) = 0
  lipschitz : ∀ n (k : f.Key n) g g', f.errorRate k g ≤ f.errorRate k g' + distance g g'

/-- Queries do not reveal the secret. -/
def Hides (f : CheckedFamily) (𝒜 : Attackers) : Prop :=
  HidesSecret 𝒜 fun n w (r : Str (f.rest n) × Str (f.seed n)) => f.eval n (w, r.1) r.2

/-- One probabilistic polynomial-time algorithm reads the whole key, with probability `9 / 10`, for every key and from every
circuit, of any size, whose error rate is at most `δ n`. -/
def Extractable (f : CheckedFamily) (δ : ℕ → ℝ) : Prop :=
  ∃ Ext : ∀ n, Netlist (Fin (f.inputs n)) (Fin (f.outputs n)) → Law (f.Key n), PPT Ext ∧
    ∀ n (k : f.Key n) C, f.errorRate k C.run ≤ δ n → 9 / 10 ≤ (Ext n C).pr (· = k)

end CheckedFamily

/-! ## Obfuscators -/

/-- A circuit with any numbers of inputs and outputs. -/
abbrev AnyCircuit : Type := Σ inputs outputs : ℕ, Netlist (Fin inputs) (Fin outputs)

namespace AnyCircuit

abbrev inputs (C : AnyCircuit) : ℕ := C.1
abbrev outputs (C : AnyCircuit) : ℕ := C.2.1
abbrev gates (C : AnyCircuit) : ℕ := C.2.2.1

/-- The size `|C|`. -/
def size (C : AnyCircuit) : ℕ := C.inputs + C.gates + C.outputs

/-- The function `[C]`. -/
def run (C : AnyCircuit) : Str C.inputs → Str C.outputs := Netlist.run C.2.2

end AnyCircuit

/-- The probability `p C` can be matched with oracle access alone, for all circuits in the class `𝒞`. The simulator is told the
number of inputs, the number of outputs and the size, in unary. -/
def Simulable (𝒜 : Attackers) (𝒞 : Set AnyCircuit) (p : AnyCircuit → ℝ) : Prop :=
  ∃ (S : ∀ shape : ℕ × ℕ × ℕ, OracleMachine Unit (Str shape.1) (Str shape.2.1)) (ν : ℕ → ℝ), 𝒜.CanRun S ∧ Negligible ν ∧
    ∀ C ∈ 𝒞, |p C - (S (C.inputs, C.outputs, C.size)).accepts () C.run| ≤ ν C.size

/-- **Definition 7.1.** The randomized map `O` is a virtual black-box obfuscator for the class `𝒞`, with error `ε`. It need not
be efficient. Only adversaries without advice have to be simulated, and `𝒜` says whether the simulator may have advice. -/
structure IsObfuscator (𝒜 : Attackers) (𝒞 : Set AnyCircuit) (ε : ℝ)
    (O : ∀ C : AnyCircuit, Law (Netlist (Fin C.inputs) (Fin C.outputs))) : Prop where
  /-- The result has polynomially many gates. -/
  small : ∃ c, ∀ C ∈ 𝒞, ∀ C' ∈ (O C).support, C'.1 ≤ poly c C.size
  /-- On a uniform input, it is wrong with probability at most `ε`. -/
  correct : ∀ C ∈ 𝒞, ((O C).ex fun C' => distance C'.run C.run) ≤ ε
  /-- Whatever bit an efficient adversary computes from it can be simulated. -/
  blackBox : ∀ A : AnyCircuit → Law F2, Samplable A →
    Simulable 𝒜 𝒞 fun C => (O C).ex fun C' => (A ⟨C.inputs, C.outputs, C'⟩).pr (· = 1)

/-! ## Obfuscators with a random oracle

The oracle takes strings of one length `ℓ` to bits. Since `ℓ` may be any polynomial, queries of several lengths and answers of
several bits can be encoded in this form. -/

/-- A circuit with `a` inputs, `b` outputs and oracle gates: the number of gates, the gates, and for each gate that is to call
the oracle instead of applying its operation, the `ℓ` wires that carry its query. -/
abbrev OracleNetlist (ℓ a b : ℕ) : Type :=
  Σ s, Gates (Fin a) (Fin b) s × (Fin s → Option (Fin ℓ → Fin a ⊕ F2 ⊕ Fin s))

namespace OracleNetlist

variable {ℓ a b : ℕ} (C : OracleNetlist ℓ a b) (R : Str ℓ → F2) (x : Str a)

/-- The value of a gate. As in a `Netlist`, a wire from a gate that does not precede it counts as zero. -/
def value (g : Fin C.1) : F2 :=
  let read (v : Fin a ⊕ F2 ⊕ Fin C.1) : F2 := v.elim x (Sum.elim id fun g' => if g' < g then value g' else 0)
  match C.2.2 g with
  | some wires => R fun i => read (wires i)
  | none => C.2.1.op g (read (C.2.1.left g)) (read (C.2.1.right g))
termination_by g

/-- The output on the input `x`, with the oracle `R`. -/
def run : Str b := fun k => (C.2.1.out k).elim x (Sum.elim id (value C R x))

end OracleNetlist

/-- A randomized algorithm that queries the oracle and turns a circuit into a circuit with oracle gates. -/
structure OracleObfuscator where
  queryLength : AnyCircuit → ℕ
  algorithm : ∀ C, Law (QueryAlg (Str (queryLength C)) F2 (OracleNetlist (queryLength C) C.inputs C.outputs))

/-- The joint distribution of the random oracle and the obfuscation of `C`. -/
def OracleObfuscator.experiment (O : OracleObfuscator) (C : AnyCircuit) :
    Law ((Str (O.queryLength C) → F2) × OracleNetlist (O.queryLength C) C.inputs C.outputs) :=
  (O.algorithm C).bind fun B => (randomOracle _ _).map fun R => (R, B.run R)

set_option synthInstance.maxSize 512 in
/-- A virtual black-box obfuscator with error `ε` in the random oracle model. This asks less than Canetti, Kalai and Paneth
do: the obfuscator is limited in its queries but not in its time, and only adversaries without advice have to be simulated.
The simulator may have advice. -/
structure IsOracleObfuscator (𝒞 : Set AnyCircuit) (ε : ℝ) (O : OracleObfuscator) : Prop where
  /-- The length of the queries, their number, and the number of gates of the result are polynomial. -/
  small : ∃ c, ∀ C ∈ 𝒞, O.queryLength C ≤ poly c C.size ∧
    ∀ B ∈ (O.algorithm C).support, B.AtMost (poly c C.size) ∧ ∀ R, (B.run R).1 ≤ poly c C.size
  /-- On a uniform input, the result is wrong with probability at most `ε`. -/
  correct : ∀ C ∈ 𝒞, ((O.experiment C).ex fun (R, C') => distance (C'.run R) C.run) ≤ ε
  /-- The adversary receives the obfuscated circuit as its parameter, and queries the same oracle. -/
  blackBox : ∀ A : ∀ C' : Σ ℓ a b, OracleNetlist ℓ a b, OracleMachine Unit (Str C'.1) F2, OracleMachine.IsEfficient A →
    Simulable .nonuniform 𝒞 fun C => (O.experiment C).ex fun (R, C') => (A ⟨_, _, _, C'⟩).accepts () R

end ApproximateObfuscation
