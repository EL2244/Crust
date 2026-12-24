import Foundations.Bits.Strings
import Foundations.Notions.Kdm
import Foundations.Prob.Hiding
import Foundations.Extra

/-! # Obfuscators and generators

Definitions 12.49 and 12.26 of the paper. An obfuscator (`Obf`) for circuit descriptions of a fixed size consists of a
randomized map and an evaluator. `Errs` bounds its error, `Hides` is its security and `Sized` bounds its circuits.
`Step` describes a pseudorandom generator that stretches by one bit. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- An obfuscator for descriptions of circuits with `l` inputs, `s` gates and `s` outputs. It uses `r` coins and outputs
`b` bits. A description has 4 (l + 2s)² bits. -/
structure Obf (l s r b : ℕ) : Type where
  obf : V (4 * (l + s + s) ^ 2) × V r → V b
  eval : V b × V l → V s

namespace Obf
variable {l s r b : ℕ} (O : Obf l s r b)

/-- For every input and every output bit, the probability of error is at most `ν`. -/
def Errs (ν : ℝ) : Prop := ∀ c x j,
  ((unif (V r)).pr fun ρ => O.eval (O.obf (c, ρ), x) j ≠ Notions.Description.run (n := l) (s := s) (m := s) c x j) ≤ ν

variable {O} in
/-- An obfuscator with error 0 is correct for all coins. -/
theorem Errs.eq (h : O.Errs 0) (c ρ x j) :
    O.eval (O.obf (c, ρ), x) j = Notions.Description.run (n := l) (s := s) (m := s) c x j := by
  by_contra ne
  have := (Law.pr_mono (E := (· = ρ)) _ fun _ eq => eq ▸ ne).trans (h c x j)
  rw [pr_unif_eq] at this
  exact this.not_gt (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos))

/-- The obfuscator is (S, ε)-secure: two descriptions with the same truth table have indistinguishable obfuscations. -/
def Hides (S : ℕ) (ε : ℝ) : Prop := ∀ c c', Notions.Description.run (n := l) (s := s) (m := s) c =
  Notions.Description.run (n := l) (s := s) (m := s) c' →
    (law fun ρ => O.obf (c, ρ)) ≈[S, ε] law fun ρ => O.obf (c', ρ)

/-- The obfuscator has sizes (M, R): its circuit has at most `M` inputs, gates and outputs in total, and the evaluator
has size `R`. It is compressing if `M` is well below 2^l. -/
def Sized (M R : ℕ) : Prop := (∃ g, HasCirc O.obf g ∧ 4 * (l + s + s) ^ 2 + r + g + b ≤ M) ∧ HasCirc O.eval R

end Obf

/-- Definition 12.26, a (c, S, ε)-generator: a pseudorandom map of size `c` that stretches `n` bits by one. -/
structure Step (n c S : ℕ) (ε : ℝ) (G : V n → V n × F2) : Prop where
  circ : HasCirc G c
  secure : Pseudorandom S ε G

end Pke.Keys
