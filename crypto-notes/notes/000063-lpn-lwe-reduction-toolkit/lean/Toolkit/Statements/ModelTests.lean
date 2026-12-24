import Shared.Complexity.Definitions.WordRAM
import Shared.Cryptography.Definitions.Attackers
import Toolkit.Statements.Example
/-!
# Tests of the model of programs

The paper charges one step for a ring operation, and lets a program draw from a distribution exactly. Neither Boolean
circuits nor the word RAM do this, so `Program` is a model of its own. For the ring `ZMod q`, these statements place it
between circuits and the word RAM with advice, up to constant factors, run the reductions on the word RAM around an
arbitrary solver, and show that the prices in the hypotheses of the theorems can be met. The last one follows the chain of
the introduction from one of these models to the other. No other statement depends on this file.
-/
namespace Toolkit
open Complexity Cryptography

/-- The operations of an ordinary machine that works modulo `q`, and exact draws at one step for each cell drawn. -/
inductive ordinary (q : ℕ) : ∀ (X Y : Type) [Layout X] [Layout Y], (X → Law Y) → ℕ → Prop
  | add : ordinary q (ZMod q × ZMod q) (ZMod q) (fun x => pure (x.1 + x.2)) 1
  | sub : ordinary q (ZMod q × ZMod q) (ZMod q) (fun x => pure (x.1 - x.2)) 1
  | mul : ordinary q (ZMod q × ZMod q) (ZMod q) (fun x => pure (x.1 * x.2)) 1
  | eq : ordinary q (ZMod q × ZMod q) Bool (fun x => pure (decide (x.1 = x.2))) 1
  | digit (a b : ℕ) : ordinary q (ZMod q) (ZMod q) (fun x => pure (x.val / a % b : ℕ)) 1
  | bit : ordinary q (ZMod 2) (ZMod q) (fun x => pure x.val) 1
  | draw {Y : Type} [Layout Y] (μ : Law Y) : ordinary q Unit Y (fun _ => μ) (cells Y)

/-- **The hypotheses can be met.** Over `ZMod q`, the ordinary operations offer everything that the theorems ask for, at
no more than the prices in the numerical cases (in `FastProduct.Sized`, where the field is arbitrary, for primes up to
`2 ^ 128`). For the draws this holds by definition: what an exact sampler costs in practice is left to the reader, as it is
in the paper. -/
def PricesAreMet : Prop :=
  ∀ (q : ℕ) [NeZero q],
    Arith (ordinary q) (ZMod q) ∧
    (∀ β, ExtractsDigits (ordinary q) q β 1) ∧
    Computes (ordinary q) (fun x : ZMod 2 => (x.val : ZMod q)) 1 ∧
    (∀ (Y : Type) [Layout Y] (μ : Law Y), Draws (ordinary q) μ (cells Y)) ∧
    ∀ ρ bits, PrimePower q ρ → q ≤ 2 ^ bits → Inverts (ordinary q) (ZMod q) (2 * bits)

/-- `InBinary q X`: a value of the type `X` consists of residues and bits, each in a cell of its own, and a circuit reads
the residues in binary. This covers the instances of every target over `ZMod q`: samples, hints, keys and matrices. -/
inductive InBinary (q : ℕ) [NeZero q] : ∀ (X : Type) [Layout X] [Bits X], Prop
  | residue : InBinary q (ZMod q)
  | bit : InBinary q (ZMod 2)
  | pair {X Y : Type} [Layout X] [Layout Y] [Bits X] [Bits Y] : InBinary q X → InBinary q Y → InBinary q (X × Y)
  | array {X : Type} [Layout X] [Bits X] (ι : Type) [Finite ι] : InBinary q X → InBinary q (ι → X)

/-- **Programs compute what they should.** A Boolean circuit of `S` gates is a program of `O(S)` steps, if it decides, and
of `O(S + n log q)` steps, if it answers with `n` residues. So a problem that is `Hard` is hard for circuits. -/
def CircuitsArePrograms : Prop :=
  ∀ (B : Operations) (q n S c : ℕ) [NeZero q] [Arith B (ZMod q)] (X : Type) [Layout X] [Bits X],
    InBinary q X → ExtractsDigits B q 2 c →
    (∀ D : X → Bool, HasCirc D S → Computes B D ((S + 1) * (2 * c + 20))) ∧
    ∀ A : X → Fin n → ZMod q, HasCirc A S → Computes B A ((S + n * (Nat.clog 2 q + 1)) * (2 * c + 20))

/-- `Written q X words`: `words` writes a value of the type `X` entry by entry, with one word for each residue, bit or
position in a vector. This covers samples, secrets, hints and keys. -/
inductive Written (q : ℕ) : ∀ (X : Type) [Layout X], (X → List ℕ) → Prop
  | residue : Written q (ZMod q) fun x => [x.val]
  | bit : Written q (ZMod 2) fun x => [x.val]
  | bool : Written q Bool fun x => [x.toNat]
  | position {n : ℕ} : n ≤ q ^ 2 → Written q (Fin n) fun x => [x.val]
  | pair {X Y : Type} [Layout X] [Layout Y] {f g} :
      Written q X f → Written q Y g → Written q (X × Y) fun x => f x.1 ++ g x.2
  | array {X : Type} [Layout X] {f} (n : ℕ) :
      Written q X f → Written q (Fin n → X) fun x => (List.finRange n).flatMap (f ∘ x)
  | blocks {X : Type} [Layout X] {f} (n k : ℕ) :
      Written q X f → Written q (Fin n × Fin k → X) fun x => (List.finRange n ×ˢ List.finRange k).flatMap (f ∘ x)

/-- **Programs cannot cheat, and their steps are real steps.** A program of `c` steps over the ordinary operations runs on a
word RAM in time `15 c`, apart from its written input and output. Its intermediate values may have any types. The machine
is for fixed parameters, and is given the program's draws and constants as advice: a random stream of words that does not
depend on the input. -/
def ProgramsRunOnRAM : Prop :=
  ∀ (q c w : ℕ) [NeZero q] (X Y : Type) [Layout X] [Layout Y] (input : X → List ℕ) (output : Y → List ℕ) (f : X → Law Y),
    let time := 15 * (c + cells X + cells Y)
    Written q X input → Written q Y output → Program (ordinary q) f c → 2 * q ^ 2 + time < 2 ^ w →
    ∃ (machine : WordRAM.Program) (advice : Law (List ℕ)), machine.length ≤ time ∧
      ∀ x y, (advice.pr fun stream => machine.Outputs w (input x) stream y time) = (f x).pr (output · = y)

/-- What the machine has printed after `time` steps, on the input `x` and with a stream drawn from `advice`. -/
noncomputable def printed (machine : WordRAM.Program) (advice : Law (List ℕ)) (w time : ℕ) (x : List ℕ) : Law (List ℕ) :=
  advice.map fun stream => (machine.run w x stream time).output

/-- `CallsOnRAM w n M k time`: the map `M` runs word RAMs with advice one after another, for `time` steps in all, and calls the
solver between them, at most `k` times. The query is the first `n` words that a machine prints. The input of the next machine
is the rest of these words, followed by the answer. -/
inductive CallsOnRAM (w n : ℕ) : ((List ℕ → Law (List ℕ)) → List ℕ → Law (List ℕ)) → ℕ → ℕ → Prop
  | done (machine : WordRAM.Program) (advice) {k time} :
      machine.length ≤ time → CallsOnRAM w n (fun _ => printed machine advice w time) k time
  | call (machine : WordRAM.Program) (advice) {rest k time time'} :
      machine.length ≤ time → CallsOnRAM w n rest k time' →
      CallsOnRAM w n (fun solver x => do
        let words ← printed machine advice w time x
        let answer ← solver (words.take n)
        rest solver (words.drop n ++ answer)) (k + 1) (time + time')

/-- **The same holds for reductions, whatever the solver is.** An oracle program with `k` calls and `c` further steps runs on
word RAMs in time `(7 k + 15) c`, apart from what it reads and writes. The solver is any randomized map on words that answers
as `D` does, so it may be a machine with loops and memory of its own, or a quantum one. -/
def ReductionsRunOnRAM : Prop :=
  ∀ (q k c w : ℕ) [NeZero q] (X Y X' Y' : Type) [Layout X] [Layout Y] [Layout X'] [Layout Y']
    (query : X → List ℕ) (answer : Y → List ℕ) (input : X' → List ℕ) (output : Y' → List ℕ)
    (W : (X → Law Y) → X' → Law Y'),
    let time := (7 * k + 15) * (c + cells X' + cells X + k * cells Y + cells Y')
    Written q X query → Written q Y answer → Written q X' input → Written q Y' output →
    Calls (ordinary q) W k c → 2 * q ^ 2 + time < 2 ^ w →
    ∃ M, CallsOnRAM w (cells X) M k time ∧
      ∀ (D : X → Law Y) (solver : List ℕ → Law (List ℕ)), (∀ x, solver (query x) = (D x).map answer) →
        ∀ x, M solver (input x) = (W D x).map output

/-- No word RAM with words of `w` bits and with advice, whose size and time are at most `time`, has advantage above `ε` on
the decision problem `P`. It accepts by printing `1`. This is an assumption for short words: a very long word holds a table
of all the answers. -/
def HardForRAM {X : Type} (P : Decision X) (input : X → List ℕ) (w time : ℕ) (ε : ℝ) : Prop :=
  ∀ (machine : WordRAM.Program) (advice : Law (List ℕ)), machine.length ≤ time →
    let accepts (x : X) := advice.pr fun stream => machine.Outputs w (input x) stream [1] time
    |P.real.ex accepts - P.random.ex accepts| ≤ ε

/-- **The chain of the introduction, without programs.** If the plain problem is hard for the word RAM with advice, then no
circuit of `S` gates tells the public key from uniform, in the sense of the shared library. -/
def PublicKeyOnMachines : Prop :=
  ∀ (ψ : Law (ZMod (2 ^ 16))) (input : Samples (ZMod (2 ^ 16)) (Fin 2048) (Fin 1024) → List ℕ) (S w : ℕ) (ε : ℝ),
    let source := Plain _ 1024 2048 (ψ.iid _)
    let cut := inRing (ZMod (2 ^ 16)) (gaussian 13)
    let short := { Plain _ 1042 996 (cut.iid _) with secret := cut.iid _ }
    let time := 15 * (22 * S + 2 ^ 38 + 2 ^ 22)
    TrueGaussian ψ → Written (2 ^ 16) _ input → 2 ^ 33 + time < 2 ^ w → HardForRAM source.decision input w time ε →
    short.manySecrets 8 ≈[S, 9.2 * ε + 2⁻¹ ^ 124] unif _

end Toolkit
