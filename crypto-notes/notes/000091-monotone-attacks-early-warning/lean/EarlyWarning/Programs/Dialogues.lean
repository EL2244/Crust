import Shared.Probability.Basic

/-!
# A random oracle can be simulated with a table

What an oracle program does, seen from outside, is a *dialogue*: it samples, asks queries and returns a result. Its result and its
queries have the same distribution whether the oracle is drawn in advance, or each answer is drawn when it is first asked for.
-/

noncomputable section
namespace EarlyWarning
open scoped Classical

/-- A randomized algorithm with an oracle, whose answer to the query `p` lies in `R p`. -/
inductive Dialogue {Q : Type} (R : Q → Type) (α : Type) : Type 1
  | ret (a : α)
  | sample {β : Type} (μ : Law β) (next : β → Dialogue R α)
  | ask (p : Q) (next : R p → Dialogue R α)

variable {Q α : Type} {R : Q → Type}

/-- The answers that are known so far. -/
abbrev Table (R : Q → Type) := ∀ p, Option (R p)

/-- The oracle that answers from the table where it can, and from `O` elsewhere. -/
def Table.fill (τ : Table R) (O : ∀ p, R p) (p : Q) : R p := (τ p).getD (O p)

/-- The table with the answer `r` at `p`. -/
def Table.insert (τ : Table R) (p : Q) (r : R p) : Table R := Function.update τ p (some r)

/-- The table of the oracle `O₀` on the set `S`. -/
def Table.ofOracle (S : Set Q) (O₀ : ∀ p, R p) : Table R := fun p => if p ∈ S then some (O₀ p) else none

theorem Table.isSome_ofOracle {S : Set Q} {O₀ : ∀ p, R p} {p : Q} : (ofOracle S O₀ p).isSome ↔ p ∈ S := by simp [ofOracle]

theorem Table.fill_ofOracle {S : Set Q} {O₀ O : ∀ p, R p} {p : Q} {c : Prop} {_ : Decidable c} (h : p ∈ S ↔ c) :
    (ofOracle S O₀).fill O p = if c then O₀ p else O p := by
  by_cases hc : c <;> simp [fill, ofOracle, h, hc]

theorem Table.insert_eq_self {τ : Table R} {p : Q} {r : R p} (known : τ p = some r) : τ.insert p r = τ := by
  rw [insert, ← known, Function.update_eq_self]

@[simp] theorem Table.fill_insert_self (τ : Table R) (p : Q) (r : R p) (O : ∀ p, R p) : (τ.insert p r).fill O p = r := by
  simp [fill, insert]

namespace Dialogue

/-- The result and the set of queries, when the oracle is `O`. -/
def logged (O : ∀ p, R p) : Dialogue R α → Law (α × Finset Q)
  | ret a => .pure (a, ∅)
  | sample μ next => μ.bind fun b => (next b).logged O
  | ask p next => ((next (O p)).logged O).map fun r => (r.1, insert p r.2)

/-- The answer at `p` makes no difference until `p` is asked. -/
theorem until_asked (D : Dialogue R α) {O O' : ∀ p, R p} {p : Q} (agree : ∀ p' ≠ p, O p' = O' p') (E : α → Prop) :
    ((D.logged O).pr fun r => E r.1 ∧ p ∉ r.2) = (D.logged O').pr fun r => E r.1 ∧ p ∉ r.2 := by
  induction D with
  | ret a => rfl
  | sample μ next ih => exact μ.ex_congr ih
  | ask p' next ih =>
    by_cases h : p' = p
    · simp [logged, h]
    · simpa [logged, Ne.symm h, agree p' h] using ih (O' p')

end Dialogue

variable [∀ p, Finite (R p)] [∀ p, Nonempty (R p)]

/-- The answer at `p`: the known one, or else a fresh one. -/
def Table.answer (τ : Table R) (p : Q) : Law (R p) := (τ p).elim (unif (R p)) .pure

/-- Every oracle that extends the table with a possible answer also extends the table. -/
theorem Table.fill_insert {τ : Table R} {p : Q} {r : R p} (hr : r ∈ (τ.answer p).support) (O : ∀ p, R p) :
    (τ.insert p r).fill O = τ.fill (Function.update O p r) := funext fun p' => by
  by_cases h : p' = p
  · subst h
    cases known : τ p' <;> simp_all [fill, insert, answer]
  · simp [fill, insert, Function.update_of_ne h]

/-- Drawing the answer at `p` first does not change the distribution of the oracle. -/
theorem Table.answer_bind_fill [Finite Q] (τ : Table R) (p : Q) :
    ((τ.answer p).bind fun r => law (τ.insert p r).fill) = law τ.fill := by
  cases known : τ p with
  | some r => rw [answer, known, Option.elim_some, Law.pure_bind, insert_eq_self known]
  | none =>
    have fresh : τ.answer p = unif (R p) := by rw [answer, known]; rfl
    have (r : R p) := funext (fill_insert (τ := τ) (r := r) (fresh ▸ mem_support_unif r))
    simp only [fresh, this, law, unif_pi]
    conv_rhs => rw [← Law.pi_resample_one (fun p => unif (R p)) p]
    exact Law.bind_comm _ _ _

namespace Dialogue

/-- The result and the final table, when the oracle is simulated with a table. -/
def lazy : Dialogue R α → Table R → Law (α × Table R)
  | ret a, τ => .pure (a, τ)
  | sample μ next, τ => μ.bind fun b => (next b).lazy τ
  | ask p next, τ => (τ.answer p).bind fun r => (next r).lazy (τ.insert p r)

/-- The simulation is exact, and at the end the table shows whether the point `w` has been asked. -/
theorem lazy_eq [Finite Q] (D : Dialogue R α) (τ : Table R) (w : Q) :
    ((D.lazy τ).map fun r => (r.1, (r.2 w).isSome)) =
      (law τ.fill).bind fun O => (D.logged O).map fun r => (r.1, (τ w).isSome || w ∈ r.2) := by
  induction D generalizing τ with
  | ret a => simp [lazy, logged]
  | sample μ next ih =>
    simp only [lazy, logged, Law.bind_map, ih]
    exact Law.bind_comm _ _ _
  | ask p next ih =>
    rw [← τ.answer_bind_fill p]
    simp only [lazy, logged, Law.bind_map, ih, Law.bind_bind, law_bind, Table.fill_insert_self, Law.map_map]
    refine Law.bind_congr _ fun r => Law.bind_congr _ fun O => Law.map_congr _ fun result => ?_
    by_cases h : w = p
    · subst h; simp [Table.insert]
    · simp [Table.insert, h]

end Dialogue
end EarlyWarning
