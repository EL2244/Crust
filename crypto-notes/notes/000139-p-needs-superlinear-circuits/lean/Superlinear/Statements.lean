import Superlinear.Definitions
import Superlinear.Definitions.Channels

/-! # What is proved

Throughout, `k` is the number of qubits on which a quantum gate may act. The exponents do not depend on it.

The first two statements use the library's circuits for languages, `InSize .binary`, and the others its circuits for
functions, `HasCirc`. Both allow any function of two bits as a gate, and they count alike (`hasCirc_iff_inSize`). -/

noncomputable section
namespace Superlinear
open Complexity Filter Matrix

/-- **The theorem of the front page.** For some `c > 0`, a language in P needs more than n (log n)ᶜ gates at all large
lengths. -/
def SuperlinearBound : Prop :=
  ∃ L ∈ P, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → n * Real.logb 2 n ^ c < s

/-- **The title.** Kolmogorov's conjecture is false: some language in P has no circuits of linear size. -/
def NoLinearCircuits : Prop := ∃ L ∈ P, ∀ C : ℕ, L ∉ SIZE fun n => C * n

/-- **Theorem 1.1**, with its language. The bound also holds for quantum circuits. -/
def LookupParityIsHard : Prop :=
  lookupParity ∈ P ∧ ∃ c > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in atTop,
    NeedsMoreThan k (fun x answer => answer = atLength lookupParity n x) (n * Real.logb 2 n ^ c)

/-- **Theorem 1.2.** For infinitely many `w`, sorting `2 ^ w` words of `w` bits by distinct keys needs more than wᶜ
gates for each bit of the words. -/
def SortingIsHard : Prop :=
  ∃ c > (0 : ℝ), ∀ k, ∃ᶠ w : ℕ in atTop, NeedsMoreThan k (Sorts w) ((w : ℝ) ^ (1 + c) * 2 ^ w)

/-- **Theorem 1.3.** For some explicit sparse matrices, one coordinate of the solution needs more than n (log n)ᶜ
gates. -/
def SolvingIsHard : Prop :=
  ∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) F2, PolyTime A ∧ (∀ n, Sparse (A n)) ∧
    ∃ c > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in atTop, NeedsMoreThan k (FirstCoordinate (A n)) (n * Real.logb 2 n ^ c)

/-- A proposed solution of such a system can be checked with a linear number of gates. -/
def CheckingIsEasy : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F2), Sparse A →
    HasCirc (fun ((u, v, x) : Word n × Word n × Word n) => decide ((A + diagonal u) *ᵥ x = v)) (C * n)

/-- No Boolean or quantum circuit with `κ` gates for each bit of `Y` guesses the parity of `t` permuted lists with a
mean correlation of `ε` or more, whichever fixed labels are permuted to show it `π`. -/
structure NoPredictor (k t w κ : ℕ) (ε : ℝ) : Prop where
  boolean : ∀ (labels : Lists t w (2 * w)) (guess : _ → F2), HasCirc guess (κ * (t * w * 2 ^ w)) →
    meanCorrelation labels (fun x => bitSign (guess x)) < ε
  quantum : ∀ (labels : Lists t w (2 * w)) (guess : _ → Law F2), HasQuantumCirc k guess (κ * (t * w * 2 ^ w)) →
    meanCorrelation labels (fun x => (guess x).ex bitSign) < ε

/-- **Theorem 7.4: even guessing is hard.** Below every large `p` there is a word length `w` at which `d ^ K` gates for
each bit are not enough even for a correlation that halves with every `d` words. Here `d` is at least a fixed power of
`p`. The paper has `K = 3`. -/
def GuessingIsHard : Prop :=
  ∀ K : ℕ, ∃ δ > (0 : ℝ), ∀ k, ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ,
    d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧
    ∀ t : ℕ, t.isPowerOfTwo → NoPredictor k t w (d ^ K) (2 ^ (-(t * 2 ^ w / d) : ℝ))

/-- **Theorem 7.8: signed sums cannot move data cheaply.** If the address length is a large multiple of 129, look-ups or
translations have an overhead of more than a fixed power of it. -/
def NoCheapDataMovement : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, 129 ∣ p →
    ∀ κ : ℕ, LookupsHaveOverhead p κ → TranslationsHaveOverhead p κ → (p : ℝ) ^ δ < κ

/-- A circuit of channels with mixed advice is a circuit of equally many unitaries with pure advice, each on three times
as many qubits. The bounds above hold for every `k`, so they hold for circuits of channels too. -/
def ChannelsAddNothing : Prop :=
  ∀ (α β : Type) [Bits α] [Bits β] (k s : ℕ) (f : α → Law β), HasChannelCirc k f s → HasQuantumCirc (3 * k) f s

end Superlinear
