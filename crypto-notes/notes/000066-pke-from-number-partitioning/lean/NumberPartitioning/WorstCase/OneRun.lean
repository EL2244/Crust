import NumberPartitioning.WorstCase.Hashing
import NumberPartitioning.WorstCase.ValidCoefficients
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# One run

A run draws `ρ`, makes `r + n` combined elements, turns them into signs for the last `n`, and writes these out on the list.
Here the way from elements to signs is any function; it will be Steps 4 and 5. Given `ρ`, the combined elements are
independent and identically distributed, and it is unlikely that an index is drawn twice.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset Function Complexity Cryptography

variable {ι κ : Type} {q m r n u ω : ℕ}

/-- The coins of a run are the `m` bits of `ρ` and, for each sum in each combined element, its `2 u` indices and its
offset. -/
abbrev Coins (ι κ : Type) (m r n u ω : ℕ) : Type := Str m × (Fin r ⊕ Fin n → κ → (Fin u ⊕ Fin u → ι) × Str ω)

/-- A residue made from `m` fair coins takes each value at least half as often as a uniform one. -/
theorem pr_unif_le_two_mul_pr_coins [NeZero q] (upper : q ≤ 2 ^ m) (lower : 2 ^ m ≤ 2 * q) (E : ZMod q → Prop) :
    (unif (ZMod q)).pr E ≤ 2 * (unif (Str m)).pr fun ρ => E (num ρ) := by
  classical
  have read (y : ZMod q) : (num (bin m y.val) : ZMod q) = y := by simp [num_bin (y.val_lt.trans_le upper)]
  have count : #{y | E y} ≤ #{ρ : Str m | E (num ρ)} :=
    card_le_card_of_injOn (fun y => bin m y.val) (fun y hy => by simpa [read] using hy)
      (LeftInverse.injective (g := fun ρ : Str m => (num ρ : ZMod q)) read).injOn
  have strings : Fintype.card (Str m) = 2 ^ m := by simp
  rw [pr_unif, pr_unif, ZMod.card, strings, ← mul_div_assoc,
    div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos q)) (Nat.cast_pos.2 (Nat.two_pow_pos m)), mul_comm 2, mul_assoc]
  exact_mod_cast Nat.mul_le_mul count lower

/-- The list on which the solver is called for the combined element `o`. -/
def questions (A : ι → ZMod q) (c : Coins ι κ m r n u ω) (o : Fin r ⊕ Fin n) (i : κ) : ZMod q :=
  hashed (num c.1) (signedSum A (c.2 o i).1) (c.2 o i).2

variable [Fintype κ]

/-- The combined elements, if the solver answers `x`. -/
def elements (A : ι → ZMod q) (c : Coins ι κ m r n u ω) (x : Fin r ⊕ Fin n → κ → Coeff 1) (o : Fin r ⊕ Fin n) : ZMod q :=
  combination (x o) fun i => signedSum A (c.2 o i).1

/-- The result of a run. -/
def result [DecidableEq ι] (A : ι → ZMod q) (signs : (Fin r ⊕ Fin n → ZMod q) → Fin n → Coeff 1) (c : Coins ι κ m r n u ω)
    (x : Fin r ⊕ Fin n → κ → Coeff 1) : ι → Coeff 1 :=
  writeOut (fun o i => (c.2 (.inr o) i).1) (fun o => x (.inr o)) (signs (elements A c x))

variable [Fintype ι] [Nonempty ι]

/-- **One run** on the list `A`, at the scale `u` and with offsets of `ω` bits. -/
def oneRun [DecidableEq ι] (S : Solver q κ 1) (A : ι → ZMod q) (m u ω : ℕ)
    (signs : (Fin r ⊕ Fin n → ZMod q) → Fin n → Coeff 1) :
    Law (ι → Coeff 1) := (unif (Coins ι κ m r n u ω)).bind (withCalls S (questions A) (result A signs))

/-- The combined elements of a run have the distribution that Step 2 describes. -/
theorem law_elements (S : Solver q κ 1) (A : ι → ZMod q) :
    (unif (Coins ι κ m r n u ω)).bind (withCalls S (questions A) (elements A)) =
      (unif (Str m)).bind fun ρ => (combined S (signedSums A u) ω (num ρ)).iid (Fin r ⊕ Fin n) := by
  have draws : ((signedSums A u).prod (unif (Str ω))).iid κ =
      law fun (d : κ → (Fin u ⊕ Fin u → ι) × Str ω) i => (signedSum A (d i).1, (d i).2) :=
    ((law_pi_eq_pi fun (_ : κ) (d : (Fin u ⊕ Fin u → ι) × Str ω) => (signedSum A d.1, d.2)).trans
      (congrArg (Law.iid · κ) (law_pair (signedSum A) fun ξ : Str ω => ξ))).symm
  simp only [combined, draws, law_bind]
  simp only [Law.iid, Law.pi_bind, Law.pi_map]
  rw [unif_prod, unif_fun (Fin r ⊕ Fin n)]
  rfl

/-- The birthday bound. -/
theorem pr_drawn_twice_le : ((unif (Coins ι κ m r n u ω)).pr fun c => ¬Injective (drawn fun o i => (c.2 (.inr o) i).1)) ≤
    (n * Fintype.card κ * (u + u) : ℕ) ^ 2 / Fintype.card ι := by
  have part : IsPart (fun c : Coins ι κ m r n u ω => drawn fun o i => (c.2 (.inr o) i).1)
      fun c I => (c.1, Sum.elim (fun o => c.2 (.inl o)) fun o i => (fun p => I ((o, i), p), (c.2 (.inr o) i).2)) :=
    { set_get := fun c => Prod.ext rfl (funext fun o => by cases o <;> rfl) }
  exact (pr_unif_comp part.law_get fun I => ¬Injective I).trans_le (pr_not_injective.trans (by simp))

/-- Suppose that `signs` finds a relation whenever the combined elements are `Good`. Then a run succeeds almost as often as
they are. -/
theorem le_pr_oneRun [DecidableEq ι] {S : Solver q κ 1} (A : ι → ZMod q) {signs : (Fin r ⊕ Fin n → ZMod q) → Fin n → Coeff 1}
    {Good : (Fin r ⊕ Fin n → ZMod q) → Prop} (hu : 0 < u) (nonzero : ∀ a, ∀ x ∈ (S a).support, ∃ i, (x i).val ≠ 0)
    (works : ∀ y, Good y → IsRelation (fun o => y (.inr o)) (signs y)) :
    ((unif (Str m)).ex fun ρ => ((combined S (signedSums A u) ω (num ρ)).iid (Fin r ⊕ Fin n)).pr Good) -
      (n * Fintype.card κ * (u + u) : ℕ) ^ 2 / Fintype.card ι ≤ (oneRun S A m u ω signs).pr (IsRelation A) := by
  classical
  refine (sub_le_sub_left (pr_drawn_twice_le (m := m) (r := r) (ω := ω)) _).trans ?_
  rw [← Law.pr_bind, ← law_elements, oneRun, Law.pr_bind, Law.pr_bind, Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_mono _ fun c => ?_
  by_cases distinct : Injective (drawn fun o i => (c.2 (.inr o) i).1)
  · rw [ite_eq_right (not_not.2 distinct), sub_zero, withCalls, withCalls, Law.pr_map, Law.pr_map]
    exact Law.pr_mono_support _ fun x hx good =>
      coefficients_are_valid hu distinct (fun o => nonzero _ _ (Law.mem_support_pi.1 hx (.inr o))) (works _ good)
  · rw [ite_eq_left distinct]
    exact (sub_nonpos.2 (Law.pr_le_one _ _)).trans (Law.pr_nonneg _ _)

end NumberPartitioning.WorstCase
