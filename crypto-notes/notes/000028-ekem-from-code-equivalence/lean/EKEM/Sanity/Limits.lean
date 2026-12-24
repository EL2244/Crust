import EKEM.Hashing.Expand
import EKEM.Hashing.Oracle
import EKEM.Hashing.Headers
import EKEM.Security.Prices

/-! # The two limits in the definitions

`probFrom` follows a program for a given number of instructions. The programs in the statements halt within their bound
on steps, so from that number on it is `probIn`. `expand` reads a given number of samples, as Section 7.4 prescribes. It
aborts exactly if fewer than `l` are accepted, which is very rare. -/

noncomputable section
namespace EKEM
open Shared.Quantum

/-! ## Instructions -/

/-- Every instruction costs an attacker or a solver at least one step. -/
theorem one_le_steps (o : Operation) : 1 ≤ attackerSteps o ∧ 1 ≤ solverSteps o := by
  cases o <;> simp [attackerSteps, solverSteps]

namespace Program
variable {Query State : Type} {A : Program Query} {price : Operation → ℕ} {T : ℕ}

theorem HaltsWithin.probFrom_eq (pos : ∀ o, 1 ≤ price o) {H : Hash} {game : Game Query State} {input E l M}
    (h : A.HaltsWithin price input l M T) {t u : ℕ} (ht : T ≤ t) (hu : T ≤ u) (s ψ) :
    A.probFrom H game input E t l M s ψ = A.probFrom H game input E u l M s ψ := by
  induction h generalizing t u s ψ with
  | halt => rw [probFrom_none, probFrom_none]
  | @step l M T _ ih =>
    have := pos (A.instr l).operation
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have same (y s ψ) := ih y (t := t) (u := u) (by omega) (by omega) s ψ
    simp only [probFrom, same]

/-- A program of `T` steps halts after at most `T` instructions, whatever their outcomes, and following it for longer
changes nothing. -/
theorem CostsAtMost.probFrom_eq_probIn (h : A.CostsAtMost price T) (pos : ∀ o, 1 ≤ price o) (H : Hash)
    (game : Game Query State) (s : State) (input : List Bool) (E : (ℕ → Bool) → Prop) :
    A.HaltsWithin (fun _ => 1) (padded input) A.start (fun _ => false) T ∧ ∀ t ≥ T,
      A.probFrom H game (padded input) E t A.start (fun _ => false) s zeros = A.probIn H game s input E := by
  obtain ⟨u, le, halts⟩ := h.scale (price' := fun _ => 1) 1 one_pos fun _ => pos _
  have halts := (halts (padded input)).mono (show u ≤ T by omega)
  exact ⟨halts, fun t ht => (A.probIn_eq fun u hu => halts.probFrom_eq (fun _ => le_rfl) hu ht ..).symm⟩

end Program

/-! ## Samples -/

/-- `Expand` needs `l` triples, reads ⌈1.3 l⌉ + 4096 integers, and aborts if fewer than `l` are below 37³. -/
theorem expand_eq_none (H : Hash) (seed : List Bool) :
    let l := ((R + 1).choose 2 - w.choose 2) ⌈/⌉ 3
    samples = (13 * l) ⌈/⌉ 10 + 4096 ∧
      (expand H seed = none ↔ (readSymbols (H (header 9 seed))).length < 3 * l) := by
  intro l
  have value : l = 14661219 := by
    simp only [l, R, Nat.choose_two_right, Nat.ceilDiv_eq_add_pred_div, half_def, w_def]
  rw [value, expand, Option.map_eq_none_iff, readMatrix_eq_none, length_freeEntries, readSymbols_eq,
    length_symbolsUpTo, Nat.ceilDiv_eq_add_pred_div]
  exact ⟨by rw [samples_def], by omega⟩

/-- The samples run out with probability at most 2⁻⁵⁰⁰, for every seed. -/
theorem pr_expand_aborts (seed : List Bool) : (randomOracle maxQuery).pr (expand · seed = none) ≤ 1 / 2 ^ 500 := by
  refine le_of_eq_of_le ?_ pr_readMatrix_aborts
  rw [Law.pr, ex_update (x := header 9 seed) (by rw [length_header, maxQuery_def]; omega)]
  simp only [expand, Option.map_eq_none_iff, Function.update_self, Law.ex_const, randomValue, Law.pr, Law.ex_map]
  congr!

end EKEM
