import OneQuantumParty.Picture.Basic

/-!
# Eve's queries without decoys (Section 9, step 2)

While some point has weight above `p`, Eve queries it, records the answer and conditions Bob's view on it. Nothing here
involves Alice's state.
-/

noncomputable section
namespace OneQuantumParty.Surprises
open Finset Function Cryptography
variable {X Y B Q : Type} [Fintype Y] [Nonempty Y]

/-- Bob's view together with the answer at an unread point, which is his if he has queried it and uniform otherwise. -/
def withAnswer (ξ : Picture X Y B Q) (x : X) : Law (View X Y B × Y) :=
  ξ.views.bind fun v => (unif Y).map fun y => (v, (v.table x).getD y)

variable [DecidableEq X]

/-- The picture after Eve has read the value `y` at `x`. -/
def learn (ξ : Picture X Y B Q) (x : X) (y : Y) : Picture X Y B Q where
  record := update ξ.record x (some y)
  views := ((withAnswer ξ x).cond (·.2 = y)).map Prod.fst
  alice := ξ.alice

variable [Fintype X] {ξ : Picture X Y B Q} {x : X} {k T : ℕ} {p q : ℝ} {A : QueryAlg X Y (Picture X Y B Q)}

/-- The mean of a function of Bob's view and the oracle, when Alice's table is uniform. -/
def average (ξ : Picture X Y B Q) (φ : View X Y B → (X → Y) → ℝ) : ℝ :=
  ξ.views.ex fun v => (unif (X → Y)).ex fun G => φ v (ξ.oracle v G)

/-- `learn` is Bayes' rule. -/
theorem average_learn (unread : ξ.record x = none) (φ : Y → View X Y B → (X → Y) → ℝ) :
    (average ξ fun v H => φ (H x) v H) = ((withAnswer ξ x).map Prod.snd).ex fun y => average (learn ξ x y) (φ y) := by
  refine Eq.trans ?_ (Law.ex_ex_cond (withAnswer ξ x) Prod.snd fun y w =>
    (unif (X → Y)).ex fun G => φ y w.1 ((learn ξ x y).oracle w.1 G)).symm
  refine Law.ex_congr ξ.views fun v => ?_
  rw [← ex_resample x, Law.ex_comm]
  refine Law.ex_congr (unif Y) fun y => Law.ex_congr _ fun G => ?_
  have same : ξ.oracle v (update G x y) = (learn ξ x ((v.table x).getD y)).oracle v G := by
    funext z
    by_cases hz : z = x <;> simp [Picture.oracle, learn, overwrite, hz, unread]
  rw [same]
  exact congrArg (φ · v _) (overwrite_of_some (update_self ..) _)

theorem spent_learn (unread : ξ.record x = none) (y : Y) : (learn ξ x y).spent = ξ.spent + 1 := by
  simp [Picture.spent, learn, unread]

theorem valid_learn (valid : ξ.Valid k T) (room : ξ.spent < T) (unread : ξ.record x = none) (y : Y) :
    (learn ξ x y).Valid k T where
  degree := valid.degree.mono (by simp [learn]) le_rfl
  queried v hv := by
    obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 hv
    obtain ⟨v, possible, answer⟩ := Law.mem_support_bind.1 (Law.support_cond_subset _ _ hw)
    obtain ⟨_, _, rfl⟩ := Law.mem_support_map.1 answer
    exact valid.queried v possible
  spent := (spent_learn unread y).trans_le room

/-- The algorithm starts from the picture `ξ` and reads points of weight above `p`, until there are none or Eve has made
`T` queries. It outputs the final picture. -/
inductive IsReader (p : ℝ) (T : ℕ) : Picture X Y B Q → QueryAlg X Y (Picture X Y B Q) → Prop
  | stop {ξ : Picture X Y B Q} (light : ξ.spent < T → ξ.Light View.queried p) : IsReader p T ξ (.ret ξ)
  | ask {ξ : Picture X Y B Q} {x : X} {next : Y → QueryAlg X Y (Picture X Y B Q)} (room : ξ.spent < T)
      (unread : ξ.record x = none) (heavy : p < ξ.weight View.queried x)
      (rest : ∀ y, IsReader p T (learn ξ x y) (next y)) : IsReader p T ξ (.ask x next)

theorem exists_isReader (p : ℝ) (T : ℕ) (ξ : Picture X Y B Q) : ∃ A, IsReader p T ξ A := by
  by_cases light : ξ.spent < T → ξ.Light View.queried p
  · exact ⟨_, .stop light⟩
  obtain ⟨room, x, unread, heavy⟩ : ξ.spent < T ∧ ∃ x, ξ.record x = none ∧ p < ξ.weight View.queried x := by
    simpa [Picture.Light] using light
  choose next rest using fun y => have := spent_learn unread y; exists_isReader p T (learn ξ x y)
  exact ⟨_, .ask room unread heavy rest⟩
termination_by T - ξ.spent

namespace IsReader
variable (h : IsReader p T ξ A)
include h

/-! ## The final picture -/

theorem alice_run (H : X → Y) : (A.run H).alice = ξ.alice := by
  induction h with
  | stop => rfl
  | ask _ _ _ _ ih => exact ih _

theorem record_run (H : X → Y) (z : X) : (A.run H).record z = if z ∈ A.asked H then some (H z) else ξ.record z := by
  induction h with
  | stop => simp
  | @ask _ x _ _ _ _ _ ih => by_cases hz : z = x <;> simp_all [learn]

theorem unread_of_asked {H : X → Y} {z : X} (asked : z ∈ A.asked H) : ξ.record z = none := by
  induction h with
  | stop => simp at asked
  | @ask _ x _ _ unread _ _ ih =>
    by_cases hz : z = x
    · exact hz ▸ unread
    · simpa [learn, hz] using ih (H x) (by simpa [hz] using asked)

/-- Eve records only true values. -/
theorem overwrite_run (H : X → Y) : overwrite H (A.run H).record = overwrite H ξ.record := by
  funext z
  by_cases asked : z ∈ A.asked H
  · simp [overwrite, h.record_run, asked, h.unread_of_asked asked]
  · simp [overwrite, h.record_run, asked]

theorem spent_run (H : X → Y) : (A.run H).spent = ξ.spent + (A.asked H).length := by
  induction h with
  | stop => rfl
  | ask _ unread _ _ ih => simp only [QueryAlg.run_ask, ih, spent_learn unread, QueryAlg.asked_ask, List.length]; omega

theorem valid_run (valid : ξ.Valid k T) (H : X → Y) : (A.run H).Valid k T := by
  induction h with
  | stop => exact valid
  | ask room unread _ _ ih => exact ih _ (valid_learn valid room unread _)

theorem light_run (H : X → Y) : (A.run H).spent < T → (A.run H).Light View.queried p := by
  induction h with
  | stop light => exact light
  | ask _ _ _ _ ih => exact ih _

/-- The final picture holds the distribution of Bob's view, given all that Eve has read. -/
theorem posterior (φ : Picture X Y B Q → View X Y B → ℝ) :
    (average ξ fun _ H => (A.run H).views.ex (φ (A.run H))) = average ξ fun v H => φ (A.run H) v := by
  induction h with
  | stop => simp [average]
  | @ask _ _ next _ unread _ _ ih =>
    exact (average_learn unread fun y _ H => ((next y).run H).views.ex (φ ((next y).run H))).trans
      ((Law.ex_congr _ ih).trans (average_learn unread fun y v H => φ ((next y).run H) v).symm)

/-! ## Counting the queries -/

/-- Given that a point is queried, it is Bob's with probability at least `p`. -/
theorem finds_bob (hqp : q ≤ p) (z : X) :
    0 ≤ average ξ fun v H => if z ∈ A.asked H then (if z ∈ v.queried then 1 else 0) - q else 0 := by
  induction h with
  | stop => simp [average]
  | @ask ξ x next _ unread heavy _ ih =>
    by_cases hz : z = x
    · simp only [average, hz, QueryAlg.asked_ask, List.mem_cons, true_or, ite_true, Law.ex_const, Law.ex_sub,
        ← Law.pr_eq]
      exact sub_nonneg.2 (hqp.trans heavy.le)
    · simp only [QueryAlg.asked_ask, List.mem_cons, hz, false_or]
      exact (Law.ex_nonneg _ _ ih).trans_eq (average_learn unread _).symm

/-- So a point of small weight is unlikely to be queried. -/
theorem pr_asked_le (hp : 0 < p) (z : X) :
    (average ξ fun _ H => if z ∈ A.asked H then 1 else 0) ≤ ξ.weight View.queried z / p := by
  have bound : 0 ≤ average ξ fun v H => (if z ∈ v.queried then 1 else 0) - (if z ∈ A.asked H then 1 else 0) * p :=
    (h.finds_bob le_rfl z).trans (Law.ex_mono _ fun v => Law.ex_mono _ fun G => by
      dsimp only
      split_ifs <;> simp)
  simp only [average, Law.ex_sub, Law.ex_mul_const, Law.ex_const] at bound
  rwa [le_div_iff₀ hp, Picture.weight, Law.pr_eq, ← sub_nonneg]

/-- **Lemma 10.3, for this step.** On average the queries find enough of Bob's points that `cost` does not rise. -/
theorem cost_le [Fintype Q] (hq : 0 < q) (hqp : q ≤ p) :
    (average ξ fun _ H => (A.run H).cost q View.queried) ≤ ξ.cost q View.queried := by
  -- Each point contributes `q` if it has been read, and 1 if it is an unread point of Bob's.
  let share (z : X) (ξ : Picture X Y B Q) (v : View X Y B) : ℝ :=
    if ξ.record z = none then (if z ∈ v.queried then 1 else 0) else q
  have cost (ξ : Picture X Y B Q) : ξ.cost q View.queried = (∑ z, ξ.views.ex (share z ξ)) / q * mass ξ.alice := by
    have read (z) (hz : z ∈ domain ξ.record) : ξ.views.ex (share z ξ) = q := by simp [share, mem_domain.1 hz]
    have unread (z) (hz : z ∈ (domain ξ.record)ᶜ) : ξ.views.ex (share z ξ) = ξ.weight View.queried z := by
      simp only [share, ite_eq_left (ξ.mem_unread.1 hz), Picture.weight, Law.pr_eq]
    rw [← sum_add_sum_compl (domain ξ.record), sum_congr rfl read, sum_congr rfl unread, sum_const, nsmul_eq_mul,
      add_div, mul_div_cancel_right₀ _ hq.ne']
    rfl
  have each (z : X) : (average ξ fun _ H => (A.run H).views.ex (share z (A.run H))) ≤ ξ.views.ex (share z ξ) := by
    have saved (v H) : share z (A.run H) v =
        share z ξ v - if z ∈ A.asked H then (if z ∈ v.queried then 1 else 0) - q else 0 := by
      by_cases asked : z ∈ A.asked H
      · simp [share, h.record_run, asked, h.unread_of_asked asked]
      · simp [share, h.record_run, asked]
    rw [h.posterior]
    simp only [average, saved, Law.ex_sub, Law.ex_const]
    exact sub_le_self _ (h.finds_bob hqp z)
  simp only [average, cost, h.alice_run, Law.ex_mul_const, Law.ex_div_const, Law.ex_sum]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sum_le_sum fun z _ => each z) hq.le) (mass_nonneg _)

end IsReader
end OneQuantumParty.Surprises
