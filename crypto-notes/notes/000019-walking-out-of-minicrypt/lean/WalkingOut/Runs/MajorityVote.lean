import WalkingOut.Definitions.Conversation
import WalkingOut.Runs.Implements
import Shared.Cryptography.ExtraGates.Indist
import Shared.Probability.Concentration.Hoeffding

/-!
# From one run to a key

Two facts about a single run are enough for key agreement. If Bob's guess is correlated with Alice's bit, the majority
vote is right (`majority_is_right`). If it is not correlated with anything that Eve can compute from the transcript, it
hides his key bit (`majority_is_secret`). Every walk ends with these two lemmas.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Finset
variable {V : Type} {run : Law (Outcome V)} {N : ℕ} {γ : ℝ}

/-- A bit `s` as the sign `2s - 1`. -/
def signOf (s : Bool) : ℝ := if s then 1 else -1
@[simp] theorem signOf_true : signOf true = 1 := rfl
@[simp] theorem signOf_false : signOf false = -1 := rfl

open scoped Classical in
/-- The indicator of an event. -/
def oneIf (p : Prop) : ℝ := if p then 1 else 0
theorem ex_oneIf (μ : Law V) (E : V → Prop) : (μ.ex fun x => oneIf (E x)) = μ.pr E := rfl
theorem abs_oneIf_sub_le (p q : Prop) : |oneIf p - oneIf q| ≤ 1 := by
  unfold oneIf
  split_ifs <;> norm_num

/-- If a run is a function `X` of uniform coins, a session is a function of a key bit and `N` sets of such coins. -/
theorem majorityVote_law {Ω : Type} [Finite Ω] [Nonempty Ω] (X : Ω → Outcome V) (N : ℕ) :
    majorityVote (law X) N = (unif Bool).bind fun κ => law fun ω : Fin N → Ω => tally κ fun i => X (ω i) := by
  rw [majorityVote, Law.iid, ← law_pi_eq_pi]
  rfl

/-! ## The parties agree -/

/-- The mean of `σ (2a - 1)`: how much more often Bob's guess is right than wrong. -/
def lead (run : Law (Outcome V)) : ℝ := run.ex fun o => signOf o.bob * signOf o.alice

theorem pr_right (run : Law (Outcome V)) : (run.pr fun o => o.bob = o.alice) = 1 / 2 + lead run / 2 := by
  rw [lead, ← Law.ex_div_const, ← run.ex_const (1 / 2), ← Law.ex_add, Law.pr_eq]
  exact run.ex_congr fun ⟨_, a, s⟩ => by cases a <;> cases s <;> norm_num

/-- The keys differ only if Bob is right in at most half of the runs. -/
theorem seldom_right_of_keys_differ {κ : Bool} {runs : Fin N → Outcome V} (differ : (tally κ runs).alice ≠ κ) :
    2 * #{i | (runs i).bob = (runs i).alice} ≤ N := by
  have total := card_filter_add_card_filter_not (s := univ) fun i => (runs i).bob = (runs i).alice
  cases κ <;> simp [tally] at differ total <;> omega

/-- **The majority is right.** By Hoeffding's inequality, a lead of `γ` gives error at most `e^(-Nγ²/2)`. -/
theorem majority_is_right {lam : ℕ} (nonneg : 0 ≤ γ) (leads : γ ≤ lead run) (enough : 2 * lam ≤ N * γ ^ 2) :
    error (majorityVote run N) ≤ Real.exp (-lam) := by
  have hoeffding := Law.hoeffding_majority (ε := γ / 2) (fun _ : Fin N => run) (fun _ o => o.bob = o.alice)
    (fun _ => by linarith [pr_right run]) (by positivity)
  rw [Fintype.card_fin] at hoeffding
  refine (unif Bool).ex_le_const fun κ => ?_
  calc ((run.iid (Fin N)).pr fun runs => (tally κ runs).alice ≠ κ)
    _ ≤ Real.exp (-(2 * N * (γ / 2) ^ 2)) := (Law.pr_mono _ fun _ => seldom_right_of_keys_differ).trans hoeffding
    _ ≤ Real.exp (-lam) := Real.exp_le_exp.2 (by linarith)

/-! ## Eve does not -/

variable [Bits V] {O : GateSet} {S : ℕ} {ε : ℝ}

/-- A test may answer with a Boolean. -/
theorem _root_.Cryptography.IndistWith.bool {μ ν : Law V} (h : μ ≈[O; S, ε] ν) {E : V → Bool}
    (size : HasCircWith O E S) : |(μ.pr fun v => E v) - ν.pr fun v => E v| ≤ ε := by
  simpa using h (fun v => if E v then 1 else 0) size

/-- The sign `σ` of Bob's guess has correlation at most `γ` with every difference `f₀ - f₁` of two circuits of size
`S`. -/
def GuessIsHidden (O : GateSet) (run : Law (Outcome V)) (S : ℕ) (γ : ℝ) : Prop :=
  ∀ f₀ f₁ : V → F2, HasCircWith O f₀ S → HasCircWith O f₁ S →
    (run.ex fun o => signOf o.bob * (oneIf (f₀ o.view = 1) - oneIf (f₁ o.view = 1))) ≤ γ

/-- Flipping the key bit in one run changes Eve's answer by `σ (f₀ - f₁)`, where `f_b` is her answer when the last bit
is `b`. -/
theorem GuessIsHidden.flip (hidden : GuessIsHidden O run S γ) :
    (run.map fun o => (o.view, true ^^ o.bob)) ≈[O; S, γ] run.map fun o => (o.view, false ^^ o.bob) := by
  intro D size
  have one_way (κ : Bool) : (run.pr fun o => D (o.view, (!κ) ^^ o.bob) = 1) -
      (run.pr fun o => D (o.view, κ ^^ o.bob) = 1) ≤ γ := by
    rw [← ex_oneIf, ← ex_oneIf, ← Law.ex_sub]
    refine le_of_eq_of_le (run.ex_congr fun o => ?_) (hidden (fun v => D (v, κ)) (fun v => D (v, !κ))
      (size.comp_proj (by fun_prop)) (size.comp_proj (by fun_prop)))
    cases κ <;> cases o.bob <;> simp
  exact abs_sub_le_iff.2 ⟨one_way false, one_way true⟩

/-- **The key is secret.** Eve's views for the two keys differ by flipping the last bit of all `N` runs. Flip one at a
time. Her advantage is half of the total change. -/
theorem majority_is_secret (hidden : GuessIsHidden O run S γ) (total : N * γ ≤ 2 * ε) :
    SecureWith O (majorityVote run N) S ε := by
  intro E size
  let accepts (κ : Bool) : ℝ := (run.iid (Fin N)).pr fun runs => E (tally κ runs).view
  have all_runs : |accepts true - accepts false| ≤ N * γ := by
    have hybrid := (hidden.flip.iid (Fin N)).bool size
    rw [Law.iid, Law.iid, Law.pi_map, Law.pi_map, Fintype.card_fin] at hybrid
    exact hybrid
  have success : ((majorityVote run N).pr fun o => E o.view = o.bob) = ((1 - accepts false) + accepts true) / 2 := by
    rw [majorityVote, Law.pr_bind, ex_unif_bool, ← Law.pr_not]
    simp only [Bool.not_eq_true]
    rfl
  linarith [(abs_le.1 all_runs).2]

end WalkingOut
