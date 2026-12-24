import EKEX.DirectProduct.Experiments

/-! # Replacing the hidden runs one at a time

A test reads the messages of a batch and Bob's string. If the bits of j runs are independent of the messages, it accepts with
probability about 2⁻ʲ. We get there by making one real run after another ideal. What one replacement costs is governed by the
largest acceptance probability over all views of that run, and that is bounded by the same recursion with the view fixed. So the
cost shrinks together with the quantity that is being bounded. -/

noncomputable section
namespace EKEX.Pattern
open Finset Function
variable {P : Protocol} {R : RunModel P} (π : Pattern R) (p : P.Messages × P.String → ℝ)

/-- The mean of `p` if the coins in `U` are uniform, and the others are those of `a`. -/
def mean (ideal F U : Finset (Fin P.runs)) (views : Fin P.runs → R.View) (a : P.String) : ℝ :=
  (unif P.String).ex fun b => π.value ideal F views p fun i => if i ∈ U then b i else a i

/-- **Acceptance.** Making one run ideal lowers the mean of `p` by at most `cost ρ`, if the mean is at most `ρ` for every view and
bit of that run. -/
def Acceptance (cost : ℝ → ℝ) : Prop :=
  ∀ ideal F U views a o ρ,
    let given (z : R.View × Bool) := π.mean p ideal F U (update views o z.1) (update a o z.2)
    (∀ z, given z ≤ ρ) → R.realRun.ex given ≤ R.idealRun.ex given + cost ρ

variable {π p} {ideal F U : Finset (Fin P.runs)} {views : Fin P.runs → R.View} {a : P.String} {o : Fin P.runs}

/-- The bits of ideal runs have to be guessed. -/
theorem mean_le_of_ideal (nonneg : ∀ y, 0 ≤ p y) (uniform : ideal ⊆ U) (hidden : ideal ⊆ π.hidden) {γ : ℝ}
    (guess : ∀ m (x : P.String), ((unif P.String).ex fun b => p (m, fun i => if i ∈ ideal then b i else x i)) ≤ γ) :
    π.mean p ideal F U views a ≤ γ := by
  have resample := Law.pi_resample (fun _ : Fin P.runs => unif Bool) (· ∈ ideal)
  rw [← unif_pi] at resample
  rw [mean, ← resample]
  simp only [Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun b => ?_
  let coins : P.String := fun i => if i ∈ U then b i else a i
  refine le_trans ?_ ((π.messages ideal F views coins).ex_le_const fun m => guess m (π.key coins))
  rw [Law.ex_comm]
  refine Law.ex_mono _ fun c => ?_
  unfold value
  split_ifs
  · rw [π.messages_congr (a' := coins) (fun _ _ => Iff.rfl) fun i _ h => by simp [coins, h]]
    refine (Law.ex_congr _ fun m => congrArg (fun k => p (m, k)) (funext fun i => ?_)).le
    by_cases h : i ∈ ideal
    · simp [key, h, uniform h, hidden h]
    · simp [key, h, coins]
  · exact Law.ex_nonneg _ _ fun _ => nonneg _

/-- One run and its coin can be drawn first. -/
theorem mean_insert (free : o ∉ F) (new : o ∉ U) (first : #F < R.firstDegree) (later : R.most + #F < R.degree) :
    π.mean p ideal F (insert o U) views a = (unif Bool).ex fun x => ((π.draw ideal o x).bind R.alone).ex fun v =>
      π.mean p (ideal.erase o) (insert o F) U (update views o v) (update a o x) := by
  rw [mean, ex_unif_update o, Law.ex_comm]
  refine Law.ex_congr _ fun x => ?_
  unfold mean
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun b => ?_
  rw [show (fun i => if i ∈ insert o U then update b o x i else a i) = fun i => if i ∈ U then b i else update a o x i from
    funext fun i => by by_cases h : i = o <;> simp [h, new]]
  have coin : (fun i => if i ∈ U then b i else update a o x i) o = x := by simp [new]
  generalize (fun i => if i ∈ U then b i else update a o x i) = t at coin
  unfold value
  split_ifs with balanced
  swap
  · simp
  have room : R.Room F t o := ⟨first, fun y => by
    refine lt_of_le_of_lt ((card_le_card fun j => ?_).trans ((card_union_le _ F).trans
      (Nat.add_le_add_right (balanced (R.half o) y) _))) later
    simp only [mem_union, mem_filter]
    tauto⟩
  rw [π.messages_eq_bind free room, coin, Law.ex_bind]
  exact Law.ex_congr _ fun v => by
    rw [π.messages_congr (ideal' := ideal.erase o) (a' := t) (by simp +contextual) fun _ _ _ => rfl]

/-- **The recursion.** `G i j n` bounds the mean when `i` runs of `J` are still to be replaced, `j` are ideal, and the
polynomials have room for `n` more fixed views. -/
theorem mean_le {J : Finset (Fin P.runs)} (hidden : J ⊆ π.hidden) (nonneg : ∀ y, 0 ≤ p y) {cost : ℝ → ℝ} {γ : ℕ → ℝ}
    (replace : π.Acceptance p cost)
    (guess : ∀ I ⊆ J, ∀ m (x : P.String), ((unif P.String).ex fun b => p (m, fun i => if i ∈ I then b i else x i)) ≤ γ #I)
    {G : ℕ → ℕ → ℕ → ℝ} (done : ∀ j n, γ j ≤ G 0 j n) (full : ∀ i j, γ j ≤ G i j 0)
    (step : ∀ i j n, G i (j + 1) (n + 1) + cost (G i j n) ≤ G (i + 1) j (n + 1))
    (real : Finset (Fin P.runs)) (n : ℕ) (inside : real ∪ ideal ⊆ J) (apart : ∀ i ∈ real, i ∉ ideal ∧ i ∉ F)
    (first : #F + n ≤ R.firstDegree) (later : R.most + #F + n ≤ R.degree) :
    π.mean p ideal F (real ∪ ideal) views a ≤ G #real #ideal n := by
  have base {real ideal F views a} (inside : real ∪ ideal ⊆ J) : π.mean p ideal F (real ∪ ideal) views a ≤ γ #ideal :=
    mean_le_of_ideal nonneg subset_union_right (subset_union_right.trans (inside.trans hidden))
      (guess _ (subset_union_right.trans inside))
  induction real using Finset.induction_on generalizing ideal F views a n with
  | empty => exact (base inside).trans (done _ _)
  | insert o real new ih =>
    rcases n with _ | n
    · exact (base inside).trans (full _ _)
    obtain ⟨notIdeal, free⟩ := apart o (mem_insert_self ..)
    have fresh : o ∉ real ∪ ideal := by simp [new, notIdeal]
    rw [insert_union, insert_subset_iff] at inside
    have rest (i) (hi : i ∈ real) := And.intro (ne_of_mem_of_not_mem hi new) (apart i (mem_insert_of_mem hi))
    have replaced := replace ideal (insert o F) (real ∪ ideal) views a o (G #real #ideal n) fun z =>
      ih n inside.2 (fun i hi => by simp [rest i hi]) (by rw [card_insert_of_notMem free]; omega)
        (by rw [card_insert_of_notMem free]; omega)
    have ideal_le := ih (ideal := insert o ideal) (F := F) (views := views) (a := a) (n + 1)
      (by rwa [union_insert, insert_subset_iff]) (fun i hi => by simp [rest i hi]) first later
    rw [union_insert, mean_insert free fresh (by omega) (by omega), erase_insert notIdeal, card_insert_of_notMem notIdeal] at ideal_le
    rw [insert_union, mean_insert free fresh (by omega) (by omega), erase_eq_of_notMem notIdeal, card_insert_of_notMem new]
    simp only [draw, mem_insert_self, notIdeal, hidden inside.1, ite_true, ite_false] at ideal_le ⊢
    rw [RunModel.idealRun, Law.ex_prod'] at replaced
    exact le_trans replaced ((add_le_add ideal_le le_rfl).trans (step _ _ _))

/-- The recursion in closed form, for a cost `τ ρ + η`. The three terms are the chance of guessing the bits, the chance that so
many runs leak that the polynomials have no room left, and the sum of the constant costs. -/
def guessBound (K K' z τ η : ℝ) (n i : ℕ) : ℝ := K * (1 / 2 + τ) ^ i + K' * z ^ n + η * i * (1 + τ) ^ i

/-- Suppose that a replacement costs at most `τ ρ + η`, and that the test seldom accepts random bits. Then the recursion bounds its chance. -/
theorem mean_le_guessBound {J : Finset (Fin P.runs)} (hidden : J ⊆ π.hidden) (nonneg : ∀ y, 0 ≤ p y) {K K' θ z τ η : ℝ}
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hθ : 0 ≤ θ) (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (small : θ * z + τ ≤ z)
    (replace : π.Acceptance p fun ρ => τ * ρ + η)
    (guess : ∀ I ⊆ J, ∀ m (x : P.String),
      ((unif P.String).ex fun b => p (m, fun i => if i ∈ I then b i else x i)) ≤ min (K * (1 / 2) ^ #I) (K' * θ ^ #I))
    {n : ℕ} (first : n ≤ R.firstDegree) (later : R.most + n ≤ R.degree) :
    π.mean p ∅ ∅ J views a ≤ guessBound K K' z τ η n #J := by
  have := mean_le (ideal := ∅) (F := ∅) (views := views) (a := a) (γ := fun j => min (K * (1 / 2) ^ j) (K' * θ ^ j))
    (G := fun i j n => guessBound (K * (1 / 2) ^ j) (K' * θ ^ j) z τ η n i) hidden nonneg replace guess
    (fun j n => (min_le_left _ _).trans ?_) (fun i j => (min_le_right _ _).trans ?_) (fun i j n => ?_) J n (by simp) (by simp)
    (by simpa using first) (by simpa using later)
  · simpa using this
  all_goals unfold guessBound
  · have : 0 ≤ K' * θ ^ j * z ^ n := by positivity
    push_cast
    linarith
  · have : 0 ≤ K * (1 / 2) ^ j * (1 / 2 + τ) ^ i + η * i * (1 + τ) ^ i := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_left small (show 0 ≤ K' * θ ^ j * z ^ n by positivity)
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := i + 1) (le_add_of_nonneg_right hτ : 1 ≤ 1 + τ)) hη
    simp only [pow_succ] at this ⊢
    push_cast
    linarith

/-- A bound for all values of the coins outside `J` holds on every event for these coins. -/
theorem ex_value_le {J : Finset (Fin P.runs)} {G : ℝ} (le : ∀ a, π.mean p ∅ ∅ J views a ≤ G) (E : P.String → Prop)
    [DecidablePred E] (outside : ∀ a b : P.String, (E fun i => if i ∈ J then b i else a i) ↔ E a) :
    ((unif P.String).ex fun a => if E a then π.value ∅ ∅ views p a else 0) ≤ (unif P.String).pr E * G := by
  have resample := Law.pi_resample (fun _ : Fin P.runs => unif Bool) (· ∈ J)
  rw [← unif_pi] at resample
  conv_lhs => rw [← resample]
  simp only [Law.ex_bind, Law.ex_map, outside, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun a => ?_
  split_ifs
  · rw [one_mul]; exact le a
  · simp

end EKEX.Pattern
