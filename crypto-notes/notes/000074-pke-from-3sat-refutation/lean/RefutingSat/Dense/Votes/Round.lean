import RefutingSat.Dense.Votes.Ballots
import RefutingSat.Dense.System

/-!
# One round of voting

Each variable draws three of its equations and takes the majority of their votes. The share of wrong ballots grows by a
constant factor. But the undecided ones are spread evenly by the expander, and only those that meet a wrong vote survive.
So their mean square shrinks by a factor of the order of the share of wrong votes.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Ballot

variable {V I L : Type} (H : System V I) (μ : V → Law (Ballot V L))

/-- The vote of a random equation of `a`. -/
def System.vote (a : V) : Law (Ballot V (L ⊕ L)) :=
  (H.equation a).bind fun e => ((μ e.1).prod (μ e.2.1)).map (Ballot.vote e.2.2)

/-- The majority of three independent votes. -/
def System.round (a : V) : Law (Ballot V ((L ⊕ L) ⊕ (L ⊕ L) ⊕ (L ⊕ L))) :=
  ((H.vote μ a).prod ((H.vote μ a).prod (H.vote μ a))).map majority

/-- The mean, over the equations of `a`, of the sum of `f` at the other two variables. -/
def System.around (f : V → ℝ) (a : V) : ℝ := (H.equation a).ex fun e => f e.1 + f e.2.1

variable [Fintype V] [Nonempty V] [Fintype I] {H} {Λ : ℕ} (tests : H.Quasirandom Λ)
include tests

theorem System.Quasirandom.around_sq (f : V → ℝ) :
    ((unif V).ex fun a => (H.around f a - 2 * (unif V).ex f) ^ 2) ≤
      4 * (tolerance Λ ^ 2 * (unif V).ex fun a => f a ^ 2) := by
  refine ((unif V).ex_mono (ψ := fun a => 2 * (((H.equation a).ex fun e => f e.1) - (unif V).ex f) ^ 2 +
    2 * (((H.equation a).ex fun e => f e.2.1) - (unif V).ex f) ^ 2) fun a => ?_).trans ?_
  · rw [System.around, Law.ex_add]
    nlinarith [sq_nonneg (((H.equation a).ex fun e => f e.1) - (H.equation a).ex fun e => f e.2.1)]
  · rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
    linarith [tests.mixes_second f, tests.mixes_third f]

theorem System.Quasirandom.ex_around {f : V → ℝ} (nonneg : ∀ a, 0 ≤ f a) (le_one : ∀ a, f a ≤ 1) :
    (unif V).ex (H.around f) ≤ 2 * (unif V).ex f + 2 * tolerance Λ := by
  have bounded : ((unif V).ex fun a => f a ^ 2) ≤ 1 := Law.ex_le_const _ fun a => by nlinarith [nonneg a, le_one a]
  have mean := ((unif V).ex_sq_le _).trans (tests.around_sq f)
  have : 0 ≤ tolerance Λ := by unfold tolerance; positivity
  rw [Law.ex_sub, Law.ex_const] at mean
  by_contra more
  nlinarith [mul_le_mul_of_nonneg_left bounded (sq_nonneg (tolerance Λ))]

/-- Changing few variables changes few equations. -/
theorem System.Quasirandom.error_le_of_near (x z : V → F2) :
    H.error z ≤ H.error x + 3 * ((unif V).pr fun a => z a ≠ x a) + 2 * tolerance Λ := by
  let f (a : V) : ℝ := if z a ≠ x a then 1 else 0
  have around := tests.ex_around (f := f) (fun _ => ite_nonneg zero_le_one le_rfl) fun a => by
    simp only [f]; split_ifs <;> norm_num
  have each (a) : ((H.equation a).pr fun e => z a + z e.1 + z e.2.1 ≠ e.2.2) ≤
      ((H.equation a).pr fun e => x a + x e.1 + x e.2.1 ≠ e.2.2) + (f a + H.around f a) := by
    rw [Law.pr_eq, Law.pr_eq, System.around, ← (H.equation a).ex_const (f a), ← Law.ex_add, ← Law.ex_add]
    refine Law.ex_mono _ fun e => ?_
    by_cases h₁ : z a = x a <;> by_cases h₂ : z e.1 = x e.1 <;> by_cases h₃ : z e.2.1 = x e.2.1 <;>
      simp only [f, h₁, h₂, h₃, ne_eq, not_true, not_false_iff, ite_true, ite_false] <;> split_ifs <;> norm_num
  have total := (unif V).ex_mono each
  rw [Law.ex_add, Law.ex_add] at total
  rw [Law.pr_eq]
  unfold System.error
  linarith

variable (reliable : V → Prop) (x : V → F2) {θ : ℝ}

/-- If a share `θ` of the equations and of the ballots is wrong, then so is a share `5 θ` of the votes. -/
theorem System.Quasirandom.wrong_votes (tolerant : tolerance Λ ≤ θ) (solves : H.error x ≤ θ)
    (right : ((unif V).ex fun a => wrong reliable x (μ a) (x a)) ≤ θ) :
    ((unif V).ex fun a => wrong reliable x (H.vote μ a) (x a)) ≤ 5 * θ := by
  have each (a) : wrong reliable x (H.vote μ a) (x a) ≤ ((H.equation a).pr fun e => x a + x e.1 + x e.2.1 ≠ e.2.2) +
      H.around (fun b => wrong reliable x (μ b) (x b)) a := by
    rw [Law.pr_eq, System.around, ← Law.ex_add]
    refine (H.equation a).ex_mono fun e => ?_
    split_ifs with h
    · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_right (add_nonneg (Law.pr_nonneg ..) (Law.pr_nonneg ..)))
    · have solve : ∀ a b c y : F2, ¬a + b + c ≠ y → y + b + c = a := by decide
      have := wrong_vote reliable x (μ e.1) (μ e.2.1) e.2.2 (x e.1) (x e.2.1)
      rw [solve _ _ _ _ h] at this
      exact this.trans (zero_add _).ge
  have total := (unif V).ex_mono each
  have around := tests.ex_around (f := fun b => wrong reliable x (μ b) (x b)) (fun _ => Law.pr_nonneg ..)
    fun _ => Law.pr_le_one ..
  rw [Law.ex_add] at total
  unfold System.error at solves
  linarith

/-- **A round of voting.** -/
theorem System.Quasirandom.round (tolerant : tolerance Λ ≤ θ) (below_one : tolerance Λ ≤ 1) (solves : H.error x ≤ θ)
    (right : ((unif V).ex fun a => wrong reliable x (μ a) (x a)) ≤ θ) :
    ((unif V).ex fun a => wrong reliable x (H.round μ a) (x a)) ≤ 10 * θ ∧
      ((unif V).ex fun a => undecided reliable x (H.round μ a) ^ 2) ≤
        1728 * θ * (unif V).ex fun a => undecided reliable x (μ a) ^ 2 := by
  have votes := tests.wrong_votes μ reliable x tolerant solves right
  constructor
  · refine ((unif V).ex_mono fun a => wrong_majority reliable x (H.vote μ a) (x a)).trans ?_
    rw [Law.ex_const_mul]
    linarith
  let u (a : V) := undecided reliable x (μ a)
  have each (a) : undecided reliable x (H.round μ a) ^ 2 ≤
      288 * (unif V).ex u ^ 2 * wrong reliable x (H.vote μ a) (x a) + 72 * (H.around u a - 2 * (unif V).ex u) ^ 2 := by
    have spread : undecided reliable x (H.vote μ a) ≤ H.around u a :=
      (H.equation a).ex_mono fun e => undecided_vote reliable x _ _ _
    have w₀ : 0 ≤ wrong reliable x (H.vote μ a) (x a) := Law.pr_nonneg ..
    have w₁ : wrong reliable x (H.vote μ a) (x a) ≤ 1 := Law.pr_le_one ..
    have meet : undecided reliable x (H.round μ a) ≤ 6 * (H.around u a * wrong reliable x (H.vote μ a) (x a)) :=
      (undecided_majority reliable x (H.vote μ a) (x a)).trans (by gcongr)
    refine (pow_le_pow_left₀ (Law.pr_nonneg ..) meet 2).trans ?_
    generalize wrong reliable x (H.vote μ a) (x a) = w at w₀ w₁
    nlinarith [mul_nonneg (mul_nonneg w₀ (sub_nonneg.2 w₁)) (sq_nonneg (H.around u a)),
      mul_nonneg w₀ (sq_nonneg (H.around u a - 4 * (unif V).ex u)),
      mul_nonneg (sub_nonneg.2 w₁) (sq_nonneg (H.around u a - 2 * (unif V).ex u))]
  refine ((unif V).ex_mono each).trans ?_
  have pos : 0 ≤ tolerance Λ := by unfold tolerance; positivity
  have square : 0 ≤ (unif V).ex fun a => u a ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
  change _ ≤ _ * (unif V).ex fun a => u a ^ 2
  nlinarith [tests.around_sq u, mul_le_mul_of_nonneg_right (by nlinarith : tolerance Λ ^ 2 ≤ θ) square,
    mul_le_mul ((unif V).ex_sq_le u) votes (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..) square]

end RefutingSat.Dense
