import MerklePuzzles.Merkle.Family

/-!
# Any preimage is as good as the original point

Suppose that a value has `k` preimages, and that the inverter finds one of them with probability `p`. Then it finds the
one that was drawn with probability `p / k`. For a nearly injective function the mean of `k` is at most `1 + β`, and
the inequality of Cauchy and Schwarz gives

    (E p)² ≤ E (p / k) · E (p k) ≤ E (p / k) · (1 + β).

The paper's inverter has a constant probability of success, so there it is enough to subtract `β`.
-/

noncomputable section
namespace MerklePuzzles.Merkle
open Finset

/-- The inequality of Cauchy and Schwarz, in a form without square roots. -/
theorem sq_ex_le {α : Type} (μ : Law α) {p f g : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (le : ∀ a, p a ^ 2 ≤ f a * g a) : μ.ex p ^ 2 ≤ μ.ex f * μ.ex g := by
  simp only [μ.ex_eq_sum_support]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => mul_nonneg (μ.mass_nonneg a) (hf a))
    (fun a _ => mul_nonneg (μ.mass_nonneg a) (hg a)) fun a _ => by linear_combination μ.mass a ^ 2 * le a

variable {S J V : Type}

/-! ## One function -/

section
variable (f : J → Option V) (inverter : V → Law J)

/-- The probability that `f x` is defined and that the inverter finds a preimage of it. -/
def invertsAt (x : J) : ℝ := (f x).elim 0 fun y => (inverter y).pr (f · = some y)

theorem invertsAt_nonneg (x : J) : 0 ≤ invertsAt f inverter x := by
  rw [invertsAt]
  cases f x
  exacts [le_rfl, Law.pr_nonneg ..]

theorem invertsAt_le_one (x : J) : invertsAt f inverter x ≤ 1 := by
  rw [invertsAt]
  cases f x
  exacts [zero_le_one, Law.pr_le_one ..]

variable [Fintype J]

open Classical in
/-- The points that have the same value as `x`. There are none if this value is undefined. -/
def fibre (x : J) : Finset J := {w | f x ≠ none ∧ f x = f w}

theorem mem_fibre {x w : J} : w ∈ fibre f x ↔ f x ≠ none ∧ f x = f w := by simp [fibre]

/-- The point that was drawn is equally likely to be any point of its fibre. -/
theorem sum_invertsAt_div :
    ∑ x, invertsAt f inverter x / #(fibre f x) = ∑ x, (f x).elim 0 fun y => (inverter y).pr (· = x) := by
  classical
  -- Share the probability of the answer `w` equally among the points of its fibre.
  let share (w : J) : ℝ := ((f w).elim 0 fun y => (inverter y).pr (· = w)) / #(fibre f w)
  calc _ = ∑ x, ∑ w ∈ fibre f x, share w := by
        refine sum_congr rfl fun x _ => ?_
        rcases value : f x with _ | y
        · simp [fibre, value]
        have same : fibre f x = univ.filter (f · = some y) := by ext w; simp [mem_fibre, value, eq_comm]
        rw [invertsAt, value, Option.elim_some, Law.pr_eq_sum, sum_div, ← same]
        refine sum_congr rfl fun w mem => ?_
        simp only [share, fibre, ← ((mem_fibre f).1 mem).2, value, Option.elim_some, Law.mass_def]
    _ = ∑ w, ∑ _x ∈ fibre f w, share w := sum_comm' fun x w => by simp only [mem_fibre, mem_univ]; grind
    _ = _ := by
        refine sum_congr rfl fun w _ => ?_
        by_cases value : f w = none
        · simp [share, value]
        have nonempty : 0 < #(fibre f w) := card_pos.2 ⟨w, (mem_fibre f).2 ⟨value, rfl⟩⟩
        rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 nonempty.ne')]

/-- The fibre is empty only where the inverter has no success. -/
theorem invertsAt_div_mul (x : J) : invertsAt f inverter x / #(fibre f x) * #(fibre f x) = invertsAt f inverter x := by
  by_cases value : f x = none
  · simp [invertsAt, value]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (card_pos.2 ⟨x, (mem_fibre f).2 ⟨value, rfl⟩⟩).ne')

end

/-! ## A nearly injective family -/

variable [Finite S] [Nonempty S] [Fintype J] [Nonempty J] {Φ : S → J → Option V} {β : ℝ}

variable (Φ) in
/-- The probability that the function is defined at a random point, and that the inverter finds some preimage of its
value. -/
def anyPreimage (inverter : S × V → Law J) : ℝ :=
  (unif S).ex fun s => (unif J).ex (invertsAt (Φ s) fun y => inverter (s, y))

theorem anyPreimage_nonneg (inverter : S × V → Law J) : 0 ≤ anyPreimage Φ inverter :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ (invertsAt_nonneg _ _)

/-- In expectation, a point shares its value with at most `1 + β` points, itself included. -/
theorem ex_card_fibre_le (h : AlmostInjective Φ β) (hβ : 0 ≤ β) (x : J) :
    ((unif S).ex fun s => (#(fibre (Φ s) x) : ℝ)) ≤ 1 + β := by
  classical
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  simp only [fibre]
  rw [Law.ex_card_filter _ _ fun w s => Φ s x ≠ none ∧ Φ s x = Φ s w]
  calc _ ≤ ∑ w, ((if x = w then 1 else 0) + β / Fintype.card J) := by
        refine sum_le_sum fun w _ => ?_
        split_ifs with same
        · exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (by positivity)
        · simpa only [zero_add, Nat.card_eq_fintype_card] using h.collisions x w same
    _ = _ := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ x), sum_const, card_univ, nsmul_eq_mul]
        field_simp

/-- An inverter that finds some preimage with probability `p` finds the original point with probability about `p²`. -/
theorem anyPreimage_sq_le (h : AlmostInjective Φ β) (hβ : 0 ≤ β) (inverter : S × V → Law J) :
    anyPreimage Φ inverter ^ 2 ≤ recovery Φ inverter * (1 + β) := by
  let p (d : S × J) : ℝ := invertsAt (Φ d.1) (fun y => inverter (d.1, y)) d.2
  let k (d : S × J) : ℝ := #(fibre (Φ d.1) d.2)
  have hp (d : S × J) : 0 ≤ p d := invertsAt_nonneg ..
  have hk (d : S × J) : 0 ≤ k d := Nat.cast_nonneg _
  have some_preimage : anyPreimage Φ inverter = (unif (S × J)).ex p := (ex_unif_pair p).symm
  have original : recovery Φ inverter = (unif (S × J)).ex fun d => p d / k d := by
    rw [ex_unif_pair]
    exact Law.ex_congr _ fun s => by simp only [ex_unif, p, k, sum_invertsAt_div]
  have few : (unif (S × J)).ex k ≤ 1 + β := by
    rw [ex_unif_pair, Law.ex_comm]
    exact Law.ex_le_const _ (ex_card_fibre_le h hβ)
  rw [some_preimage, original]
  refine (sq_ex_le _ (fun d => div_nonneg (hp d) (hk d)) hk fun d => ?_).trans
    (mul_le_mul_of_nonneg_left few (Law.ex_nonneg _ _ fun d => div_nonneg (hp d) (hk d)))
  rw [invertsAt_div_mul, pow_two]
  exact mul_le_of_le_one_left (hp d) (invertsAt_le_one ..)

end MerklePuzzles.Merkle
