import WorstCaseLpn.Votes.Circuit
import Shared.Complexity.Circuit.Majority

/-! # Oblivious branching programs (Section 6)

A step of a program may read the output of another program in place of an input bit. Evaluating the calls depth first would give
one program whose length and width are the products of theirs, as in Lemma 8.2(b). We keep the calls, and multiply the sizes. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

/-- `f` has a branching program of size `n`. The size is the length `Λ` times the width `Ω` times the size of what the steps
read. -/
inductive HasProgram {X : Type} [Bits X] : (X → F2) → ℕ → Prop
  | bit (i : Idx X) : HasProgram (bit i) 1
  | run {Λ Ω n size : ℕ} (start : Fin Ω) (step : Fin Λ → Fin Ω → F2 → Fin Ω) (accept : Fin Ω → F2) {read : Fin Λ → X → F2} :
      (∀ j, HasProgram (read j) n) → Λ * Ω * n ≤ size →
      HasProgram (fun x => accept (Fin.foldl Λ (fun state j => step j state (read j x)) start)) size

/-- The conclusion of Lemma 6.2. A seed of `n` bits is encoded on the input wires `I`. Any programs `Z s` that read a public
string `χ` and the seed become a circuit of `cost` votes for each unit of their total size. Its wiring is read off `χ`, it is
`r`-unanimous on every seed, and the product of any input wire with any output of a program is a sum of its wires. -/
def Compiles (I K : Type) [Fintype I] [Fintype K] (r n cost : ℕ) : Prop :=
  ∃ encode : Str n → I → F2, (∀ w, ∃ o, encode w o = 1) ∧
    ∀ (X : Type) [Bits X] (m size B : ℕ) (Z : Fin m → X × Str n → F2), (∀ s, HasProgram (Z s) size) → m * size * cost ≤ B →
      ∃ (C : X → VoteCircuit I K B) (out : I → Fin m → Wire I B → F2), IsProj C ∧ ∀ χ, Acyclic (C χ) ∧
        ∀ w, ∃ gates, Unanimous r (C χ) (Sum.elim (encode w) gates) ∧
          ∀ o s, out o s ⬝ᵥ Sum.elim (encode w) gates = encode w o * Z s (χ, w)

end WorstCaseLpn
