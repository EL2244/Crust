import Shared.Algebra.Codes.Defs
import Shared.Complexity.Bits.Basic
import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.Definitions.Protocols

/-! # Hard codes, bit agreement, and solvers that call an eavesdropper

Machines are Turing machines, and they read numbers and residues in unary unless the type says `Binary`. Circuits have
gates of fan-in two. Both get their randomness from fair coins. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

/-! ## Codes and masks -/

/-- Square matrices. A code of length `n` and any dimension is given by such a matrix, whose rows span it. -/
abbrev Mat (F : Type) (n : ℕ) : Type := Matrix (Fin n) (Fin n) F

section
variable {F : Type} [Field F] {n : ℕ}

/-- A mask is a monomial matrix: it permutes the columns and multiplies each by a nonzero scalar. -/
def IsMask (h : Mat F n) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ i j, h i j ≠ 0 ↔ j = σ i

/-- `h` is a mask that takes the code `x` to the code `x'`. -/
def Unmasks (x x' h : Mat F n) : Prop := IsMask h ∧ LinearCode.ofGenerator (x * h) = LinearCode.ofGenerator x'

/-- The randomized map `f` unmasks each masked copy of `x`, whatever rows span it, with probability at least 2/3. -/
def Solves (x : Mat F n) (f : Mat F n → Law (Mat F n)) : Prop :=
  ∀ x', (∃ h, Unmasks x x' h) → 2 / 3 ≤ (f x').pr (Unmasks x x')

/-- **Definition 1.1.** No randomized circuit of size `T` solves `x`, even one that depends on `x`. -/
def Hard [Bits F] (x : Mat F n) (T : ℝ) : Prop := ∀ f S, HasRandomCirc f S → Solves x f → T < S

/-- A copy of `x` under a uniformly random mask, with its rows mixed by a uniformly random invertible matrix. -/
def randomCopy [Fintype F] (x : Mat F n) : Law (Mat F n) := do
  let b ← (unif (Mat F n)).cond IsUnit
  let h ← (unif (Mat F n)).cond IsMask
  return b * x * h

end

/-- A length `n ≥ 2` together with a prime `p > n`. -/
abbrev Shape : Type := {np : ℕ × ℕ // 2 ≤ np.1 ∧ np.1 < np.2 ∧ np.2.Prime}

/-- The length. -/
def Shape.n (s : Shape) : ℕ := s.1.1
/-- The prime. -/
def Shape.p (s : Shape) : ℕ := s.1.2

instance (s : Shape) : Fact s.p.Prime := ⟨s.2.2.2⟩
instance (s : Shape) : NeZero s.p := ⟨s.2.2.2.ne_zero⟩

/-- The codes of length `n` over the field with `p` elements. -/
abbrev Shape.Code (s : Shape) : Type := Mat (ZMod s.p) s.n

/-- Circuits of size `T`, one for each prime, fail with probability at least `δ` to unmask a random copy of a code that
is drawn from `D` and given to them as an input. -/
def WeaklyHard (D : Law (Σ s : Shape, s.Code)) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ f : ∀ s : Shape, s.Code × s.Code → Law s.Code, (∀ s, HasRandomCirc (f s) T) →
    δ ≤ D.ex fun ⟨s, x⟩ => (randomCopy x).ex fun x' => (f s (x, x')).pr fun h => ¬Unmasks x x' h

/-! ## Bit agreement -/

/-- Bit strings. -/
abbrev Word : Type := List Bool

/-- A protocol in which the private coins and the messages are bit strings, and each party outputs one bit. -/
abbrev BitAgreement : Type := Protocol Word Word Word F2

/-- Every transcript takes at most `bits` bits to write down. -/
def SendsAtMost (P : BitAgreement) (bits : ℝ) : Prop :=
  ∀ a ∈ P.secretA.support, ∀ b ∈ P.secretB.support, codeLength (P.transcript a b) ≤ bits

/-- The parties are two machines without advice. Their total work is polynomial in the length of the common input. -/
structure IsUniform {I : Type} [Coded I] (P : I → BitAgreement) : Prop where
  secretA : Samplable fun x => (P x).secretA
  secretB : Samplable fun x => (P x).secretB
  messages : PolyTime fun x => (P x).messages
  sayA : Efficient fun x => Function.uncurry (P x).sayA
  sayB : Efficient fun x => Function.uncurry (P x).sayB
  keyA : Efficient fun x => Function.uncurry (P x).keyA
  keyB : Efficient fun x => Function.uncurry (P x).keyB
  short : ∃ c : ℕ, ∀ x, SendsAtMost (P x) ((codeLength x + 1) ^ c)

/-- An eavesdropper is any randomized map from the list of messages to a bit, such as a classical or a quantum circuit.
She is always chosen after the common input, so she knows it. -/
abbrev Eve : Type := List Word → Law F2

/-- The probability that `E` outputs Bob's bit, minus 1/2. -/
def Eve.advantage (E : Eve) (P : BitAgreement) : ℝ :=
  (P.secretA.ex fun a => P.secretB.ex fun b => (E (P.transcript a b)).pr (· = P.keyB b (P.transcript a b))) - 1 / 2

/-- The first `m` bits of a string, with zeros after its end. -/
def firstBits (m : ℕ) (w : Word) : Str m := fun i => if w.getD i false then 1 else 0

/-- `E` is a randomized circuit of size `S`, with as many input wires as it likes. These carry the transcript as it would
stand on a machine's tape, where a bit takes two or four places. Parsing that costs polynomially many gates. -/
def Eve.HasSize (E : Eve) (S : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Str m → Law F2), HasRandomCirc C S ∧ ∀ t, E t = C (firstBits m (encode t))

/-- Some eavesdropper of size `S ≥ 1` has advantage at least `η > 0` on `P`. -/
def Broken (P : BitAgreement) (S : ℕ) (η : ℝ) : Prop := 1 ≤ S ∧ 0 < η ∧ ∃ E : Eve, E.HasSize S ∧ η ≤ E.advantage P

/-! ## Graph isomorphism -/

/-- A graph on `v` vertices, each of which has a color. -/
structure ColoredGraph (v : ℕ) : Type where
  graph : SimpleGraph (Fin v)
  color : Fin v → Fin v

open Classical in
/-- Machines and circuits read a colored graph as its adjacency matrix and its table of colors. -/
def ColoredGraph.tables {v : ℕ} (G : ColoredGraph v) : Mat F2 v × (Fin v → Fin v) := (G.graph.adjMatrix F2, G.color)

instance {v : ℕ} : Coded (ColoredGraph v) := .comap ColoredGraph.tables <| by
  rintro ⟨G, c⟩ ⟨H, d⟩ same
  obtain ⟨edges, rfl⟩ := Prod.mk.inj same
  congr with i j
  simpa using congr($edges i j = 1)

instance {v : ℕ} : Bits (ColoredGraph v) := .comap ColoredGraph.tables

/-- `π` is an isomorphism from `G` to `H`. -/
def ColoredGraph.IsIso {v : ℕ} (G H : ColoredGraph v) (π : Equiv.Perm (Fin v)) : Prop :=
  H.graph.comap π = G.graph ∧ H.color ∘ π = G.color

/-- A procedure that returns an isomorphism whenever it is given two isomorphic graphs. -/
structure IsoFinder : Type where
  find : ∀ {v}, ColoredGraph v → ColoredGraph v → Equiv.Perm (Fin v)
  correct : ∀ {v} (G H : ColoredGraph v), (∃ π, G.IsIso H π) → G.IsIso H (find G H)

/-- Some circuit with `size` gates does this for graphs on `v` vertices. -/
def IsoCircuit (v size : ℕ) : Prop :=
  ∃ iso : IsoFinder, HasCirc (fun G : ColoredGraph v × ColoredGraph v => fun i => iso.find G.1 G.2 i) size

/-- **Babai's theorem** (2016), for circuits: isomorphisms of graphs can be found in quasi-polynomial size. We assume it
only where it is named. -/
def Babai : Prop := ∃ c : ℕ, ∀ v, IsoCircuit v (2 ^ (Nat.log 2 v + 2) ^ c)

/-! ## Solvers with black-box access to an eavesdropper -/

/-- A solver calls the eavesdropper a number of times, and then asks one question about graphs. -/
structure Solver (Output : Type) : Type where
  /-- From its memory, the solver draws a new memory and a transcript to show to the eavesdropper. -/
  step : Word → Law (Word × List Word)
  vertices : ℕ
  /-- The two graphs, computed from the last memory. -/
  graphs : Word → ColoredGraph vertices × ColoredGraph vertices
  /-- The output, computed from the last memory and an isomorphism. -/
  finish : Word → Equiv.Perm (Fin vertices) → Output

/-- The memory after `N` steps. Each answer of the eavesdropper is put at its front. -/
def Solver.memory {O : Type} (M : Solver O) (E : Eve) : ℕ → Law Word
  | 0 => pure []
  | N + 1 => do
    let (memory, transcript) ← M.step (← M.memory E N)
    return decide ((← E transcript) = 1) :: memory

/-- The output after `N` calls to `E` and one call to `iso`. -/
def Solver.run {O : Type} (M : Solver O) (E : Eve) (iso : IsoFinder) (N : ℕ) : Law O :=
  (M.memory E N).map fun w => M.finish w (iso.find (M.graphs w).1 (M.graphs w).2)

/-- The solver is one machine. Each of its steps takes time polynomial in the length of its input. -/
structure Solver.IsUniform {I : Type} [Coded I] {O : I → Type} [∀ i, Coded (O i)] (M : ∀ i, Solver (O i)) : Prop where
  step : PPT fun i => (M i).step
  graphs : Efficient fun i => (M i).graphs
  finish : Efficient fun i => Function.uncurry (M i).finish
  short : ∃ c : ℕ, ∀ i w, ∀ r ∈ ((M i).step w).support, codeLength r ≤ (codeLength i + 1) ^ c

end AnyHardCode
