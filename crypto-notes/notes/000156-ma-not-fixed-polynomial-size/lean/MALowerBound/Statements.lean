import MALowerBound.Definitions.Classes
import MALowerBound.Definitions.QMA
import MALowerBound.Definitions.Oracles

/-!
# MA has no circuits of fixed polynomial size: the statements

A language is in `SIZE (power k)` if it has circuits of at most `n ^ k` gates at every large length `n`. So a language
outside that class needs more gates at infinitely many lengths. The numbers are those of the paper.
-/

namespace MALowerBound

open Complexity Filter

/-- **Theorem 1.1.** For every `k`, some language in MA has no circuits of size `n ^ k`. -/
def LowerBoundForMA : Prop := ∀ k : ℝ, ¬MA ⊆ SIZE (power k)

/-- The values on the wires of a straight-line program: the two constants, the input, and one more value for each gate.
A gate is a function of two bits and the numbers of the two wires that it reads. -/
def wires (x : List Bool) (gates : List ((Bool → Bool → Bool) × ℕ × ℕ)) : List Bool :=
  gates.foldl (fun v g => v ++ [g.1 (v.getD g.2.1 false) (v.getD g.2.2 false)]) (false :: true :: x)

/-- **Theorem 1.1, written out.** The verifier `V` runs in polynomial time on Mathlib's stack machines, its accepting
coins are counted, and at infinitely many lengths no wire of a program of `n ^ k` gates decides `L`. -/
def LowerBoundWrittenOut : Prop := ∀ k : ℕ,
  ∃ (L : Set (List Bool)) (V : List Bool × List Bool × List Bool → Bool) (c : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encode encode V) ∧
    (∀ x, let l := x.length ^ c + c
      let accepted (w : List Bool) := (Finset.univ.filter fun r : Fin l → Bool => V (x, w, .ofFn r)).card
      (x ∈ L → ∃ w, w.length ≤ l ∧ 2 * 2 ^ l ≤ 3 * accepted w) ∧ (x ∉ L → ∀ w, 3 * accepted w ≤ 2 ^ l)) ∧
    ∃ᶠ n in atTop, ∀ gates out, gates.length ≤ n ^ k →
      ∃ x, x.length = n ∧ ¬((wires x gates).getD out false = true ↔ x ∈ L)

/-- **Theorem 1.2.** If all of NP has circuits of size `n ^ k`, then PSPACE has circuits of polynomial size. More
precisely, linear space has circuits of size `n ^ (2 k + ε)`. -/
def CircuitsForPSPACE : Prop := ∀ k : ℝ, 1 ≤ k → NP ⊆ SIZE (power k) →
  PSPACE ⊆ PPoly ∧ ∀ ε : ℝ, 0 < ε → DSPACE (fun n => n) ⊆ SIZE (power (2 * k + ε))

/-- **The collapse** stated after Theorem 1.2. A single exponent for all of NP puts PSPACE into MA. -/
def CollapseToMA : Prop := ∀ k : ℝ, NP ⊆ SIZE (power k) → PSPACE = MA

/-- **Corollary 10.1.** For a given language `H` in linear space, the hypothesis is needed only for one language `L` of
nondeterministic time `n ^ O(k)`. It is needed length by length, as in the proof: a circuit for `L` at the one length
`n = m ^ (2 + η)` gives a circuit for `H` at the length `m`. So `L` is hard wherever `H` is. -/
def OneLanguageSuffices : Prop := ∀ H ∈ DSPACE fun n => n, ∃ c : ℕ, ∀ k : ℝ, 1 ≤ k →
  ∃ L ∈ NTIME fun n => n ^ (c * ⌈k⌉₊), ∀ ε : ℝ, 0 < ε →
    (L ∈ SIZE (power k) → H ∈ SIZE (power (2 * k + ε))) ∧
    ∀ η : ℝ, 0 < η → η * k < ε → ∀ᶠ m in atTop, let n := power (2 + η) m
      InSize .binary (atLength L n) (power k n) → InSize .binary (atLength H m) (power (2 * k + ε) m)

/-- **Proposition 10.2.** The verifier of the hard language can be made to run in time `n ^ O(k)`. -/
def LowerBoundForMATIME : Prop := ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k → ¬MATIME (fun n => n ^ (c * k)) ⊆ SIZE fun n => n ^ k

/-- **Corollary 10.3.** The lower bound holds for AM, for QMA, and for ZPP with nonadaptive queries to NP. -/
def LowerBoundForLargerClasses : Prop := ∀ k : ℝ,
  ¬AM ⊆ SIZE (power k) ∧ ¬QMA ⊆ SIZE (power k) ∧ ¬ZPPParallelNP ⊆ SIZE (power k)

/-- **Proposition 11.1.** Theorem 1.1, the first conclusion of Theorem 1.2 and the collapse algebrize: they hold when
the circuits have any oracle `A` and the verifiers have any low-degree extension of it. Our verifiers may ask only about
fields of characteristic two, which makes the claim stronger. -/
def Algebrization : Prop := ∀ (k : ℝ) (𝔽 : BinaryFields) (A : Lang) (Ã : LowDegreeExtension 𝔽 A),
  (NPWith Ã.oracle ⊆ SIZEWith A (power k) → PSPACEWith A ⊆ PPolyWith A ∧ PSPACEWith A ⊆ MAWith Ã.oracle) ∧
  ¬MAWith Ã.oracle ⊆ SIZEWith A (power k)

end MALowerBound
