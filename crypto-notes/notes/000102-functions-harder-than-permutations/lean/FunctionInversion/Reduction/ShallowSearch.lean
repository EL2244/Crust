import FunctionInversion.Parameters
import FunctionInversion.Background.Probability
import Shared.Cryptography.Ideal.Basic

/-!
# Shallow searches

This is what is left of an inverter after Step 1 of Lemma 5.3, when the advice and most of the function have been fixed.
-/

noncomputable section
namespace FunctionInversion
open Finset Cryptography

/-- If a quantity has at most `#s` possible values, then fixing it costs a factor of at most `#s` in probability. -/
theorem exists_likely_value {α β : Type} (μ : Law α) {E : α → Prop} (X : α → β) {s : Finset β} (nonempty : s.Nonempty)
    (h : ∀ a, E a → X a ∈ s) : ∃ b, μ.pr E ≤ #s * Pr[a ∼ μ | X a = b ∧ E a] := by
  obtain ⟨b, -, best⟩ := s.exists_max_image (fun b => Pr[a ∼ μ | X a = b ∧ E a]) nonempty
  exact ⟨b, (μ.pr_mono fun a ha => ⟨X a, h a ha, rfl, ha⟩).trans (μ.pr_exists_mem_le_card_mul s best)⟩

variable [Parameters]

theorem hundred_le_L : 100 ≤ L := by exact_mod_cast (by linarith only [million_le_P, P_le_L] : (100 : ℝ) ≤ L)

/-- A search for preimages that has no advice and makes at most `⌈L / 2⌉` queries, on functions with at most twice as
many points as values. -/
structure ShallowSearch where
  /-- The points. -/
  U : Type
  /-- The values. -/
  Y : Type
  [fintypeU : Fintype U] [decEqU : DecidableEq U] [fintypeY : Fintype Y] [decEqY : DecidableEq Y]
  /-- The search for each challenge. It may give up. -/
  search : Y → QueryAlg U Y (Option U)
  depth : ∀ y, (search y).AtMost ((L + 1) / 2)
  many_values : L ^ 20 ≤ Fintype.card Y
  few_points : Fintype.card U ≤ 2 * Fintype.card Y

namespace ShallowSearch
variable (A : ShallowSearch)

instance : Fintype A.U := A.fintypeU
instance : DecidableEq A.U := A.decEqU
instance : Fintype A.Y := A.fintypeY
instance : DecidableEq A.Y := A.decEqY
instance : Nonempty A.Y := Fintype.card_pos_iff.1 ((pow_pos (NeZero.pos L) _).trans_le A.many_values)

/-- The number of values. -/
def n : ℕ := Fintype.card A.Y

theorem card_U_le : (Fintype.card A.U : ℝ) ≤ 2 * A.n := by exact_mod_cast A.few_points

/-- A point is *found* if it is the output on its own value. -/
def found (f : A.U → A.Y) : Finset A.U := {x | (A.search (f x)).run f = some x}

theorem mem_found {f : A.U → A.Y} {x : A.U} : x ∈ A.found f ↔ (A.search (f x)).run f = some x := by simp [found]

/-- Found points have distinct values. -/
theorem injOn_found (f : A.U → A.Y) : Set.InjOn f (A.found f) := fun x hx z hz same =>
  Option.some.inj <| (A.mem_found.1 hx).symm.trans (same ▸ A.mem_found.1 hz)

/-- The search finds at least `2 η n` points of `f`. -/
def FindsMany (f : A.U → A.Y) : Prop := 2 * η * A.n ≤ #(A.found f)

end ShallowSearch
end FunctionInversion
