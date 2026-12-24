import ShortCollisions.Attack.NearlyUniform
import ShortCollisions.Runs.Strategy

/-!
# Chains in a random function meet

Take `k + w` chains of `b` points each. As long as it stays small, the probability that one of the last `w` chains meets one of the
first `k` is about `k b · w b / N`, as it would be for independent points. We walk the chains one after another, and sum over the
first pair of points that coincide.
-/

noncomputable section
namespace ShortCollisions.Attack
open Fintype

variable {X V α : Type}

/-- The answer at time `t`. -/
def point (A : Strategy X V α) (H : X → V) (t : ℕ) : V := H (A.query H t)

/-- The answer at time `t` differs from all earlier ones. -/
def Fresh (A : Strategy X V α) (H : X → V) (t : ℕ) : Prop := ∀ r < t, point A H r ≠ point A H t

theorem point_congr {A : Strategy X V α} {H H' : X → V} {r t : ℕ} (view : A.view H' t = A.view H t) (lt : r < t) :
    point A H' r = point A H r := Strategy.answer_eq view lt

theorem fresh_congr {A : Strategy X V α} {H H' : X → V} {s t : ℕ} (view : A.view H' t = A.view H t) (lt : s < t) :
    Fresh A H' s ↔ Fresh A H s :=
  forall₂_congr fun _ lt' => by rw [point_congr view lt, point_congr view (lt'.trans lt)]

section
variable [Nonempty V] (step : V → X) (seed : ℕ → X) (b : ℕ)

/-- Chain `j` starts with the query `seed j`, and then makes `b - 1` queries, each given by the last answer. -/
def chains : Strategy X V Unit :=
  ⟨fun l => if l.length % b = 0 then seed (l.length / b) else step (l.headD (Classical.arbitrary V)), fun _ => ()⟩

variable {step seed b} {H : X → V} {t : ℕ}

theorem query_chains : (chains step seed b).query H t =
    if t % b = 0 then seed (t / b) else step (point (chains step seed b) H (t - 1)) := by
  change (if ((chains step seed b).view H t).length % b = 0 then seed (((chains step seed b).view H t).length / b) else _) = _
  rw [Strategy.length_view]
  cases t with
  | zero => simp
  | succ t => rfl

theorem point_chains (j : ℕ) {i : ℕ} (lt : i < b) :
    point (chains step seed b) H (b * j + i) = (fun v => H (step v))^[i] (H (seed j)) := by
  induction i with
  | zero => rw [point, query_chains]; simp [Nat.mul_div_cancel_left j lt]
  | succ i ih =>
    rw [point, query_chains, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, ite_eq_right i.succ_ne_zero, Function.iterate_succ_apply',
      ← ih (by omega)]
    rfl

/-- The first `n` chains start with different queries, which no chain makes later. -/
structure Separate (step : V → X) (seed : ℕ → X) (n : ℕ) : Prop where
  steps : step.Injective
  seeds : Set.InjOn seed (Set.Iio n)
  apart : ∀ j < n, ∀ v, seed j ≠ step v

/-- A query is new if it starts a chain or follows a fresh answer. -/
theorem Separate.new {n : ℕ} (sep : Separate step seed n) (lt : t < b * n) (h : t % b ≠ 0 → Fresh (chains step seed b) H (t - 1)) :
    ¬(chains step seed b).Asks H t ((chains step seed b).query H t) := by
  rintro ⟨r, earlier, same⟩
  have ht := Nat.div_lt_of_lt_mul lt
  have hr := Nat.div_lt_of_lt_mul (earlier.trans lt)
  rw [query_chains, query_chains] at same
  split_ifs at same with r_start t_start t_start
  · have := Nat.div_add_mod r b
    rw [sep.seeds hr ht same] at this
    have := Nat.div_add_mod t b
    omega
  · exact sep.apart _ hr _ same
  · exact sep.apart _ ht _ same.symm
  · have : r ≠ 0 := fun zero => r_start (by simp [zero])
    exact h t_start (r - 1) (by omega) (sep.steps same)

theorem Separate.new_of_fresh {n j m : ℕ} (sep : Separate step seed n) (lt : b * j + m < b * n)
    (fresh : ∀ i < m, Fresh (chains step seed b) H (b * j + i)) :
    ¬(chains step seed b).Asks H (b * j + m) ((chains step seed b).query H (b * j + m)) :=
  sep.new lt fun inside => by
    obtain _ | m := m
    exacts [(inside (by simp)).elim, fresh m m.lt_succ_self]

end

/-! ## Repeated answers -/

/-- The query at time `t` is new, and yet its answer is that of the earlier time `s`. -/
def Repeats (A : Strategy X V α) (H : X → V) (s t : ℕ) : Prop := s < t ∧ ¬A.Asks H t (A.query H t) ∧ point A H t = point A H s

/-- Before time `t`, no other query has the same answer as the one at time `s`. -/
def Alone (A : Strategy X V α) (H : X → V) (s t : ℕ) : Prop := ∀ x, A.Asks H t x → H x = point A H s → x = A.query H s

theorem exists_asked (A : Strategy X V α) (H : X → V) (t : ℕ) : ∃ K : Finset X, K.card ≤ t ∧ ∀ x, x ∈ K ↔ A.Asks H t x := by
  classical
  exact ⟨(Finset.range t).image (A.query H), Finset.card_image_le.trans (by simp), by simp [Strategy.Asks]⟩

/-- The later chains first repeat a point at their `t`-th step, and it is the one that first occurred at time `s`. -/
def FirstMeeting [Nonempty V] (step : V → X) (seed : ℕ → X) (b k : ℕ) (H : X → V) (s t : ℕ) : Prop :=
  (Fresh (chains step seed b) H s ∧ ∀ i < t, Fresh (chains step seed b) H (b * k + i)) ∧
    point (chains step seed b) H (b * k + t) = point (chains step seed b) H s

namespace NearlyUniform
variable [Fintype V] {μ : Law (X → V)} (near : NearlyUniform μ)
include near

/-- A new query repeats a given earlier answer with probability at most `2 / N`. -/
theorem pr_repeats_le (A : Strategy X V α) (s : ℕ) {t : ℕ} (few : t ≤ card V) : μ.pr (Repeats A · s t) ≤ 2 / card V := by
  refine (pr_le_of_fibres (ν := μ) (G := fun _ => True) (fun H => (A.view H t, Repeats A H s t)) (fun H => (A.view H t, True))
    (div_nonneg zero_le_two (card V).cast_nonneg) fun H₀ _ repeats => ?_).trans (by simp)
  obtain ⟨K, size, mem⟩ := exists_asked A H₀ t
  have bound := near.upper H₀ (mt (mem _).1 repeats.2.1) (point A H₀ s) (size.trans few)
  simp only [mem, ← Strategy.view_eq_iff_asks] at bound
  simp only [Prod.mk.injEq, eq_true repeats, and_true, eq_iff_iff, iff_true]
  refine (Law.pr_mono _ fun H ⟨view, again⟩ => ⟨?_, view⟩).trans bound
  rw [← Strategy.query_eq view le_rfl, ← point_congr view again.1]
  exact again.2.2

/-- If that answer has occurred only once, the probability is at least `1 / (2 N)`, whatever the past. -/
theorem le_pr_repeats (A : Strategy X V α) {s t : ℕ} (lt : s < t) (past : (X → V) → Prop)
    (new : ∀ H, past H → ¬A.Asks H t (A.query H t)) (known : ∀ H H', A.view H' t = A.view H t → past H → past H') :
    (μ.pr fun H => past H ∧ Alone A H s t) ≤ 2 * card V * μ.pr fun H => past H ∧ point A H t = point A H s := by
  refine pr_le_of_fibres (A.view · t) (A.view · t) (mul_nonneg zero_le_two (card V).cast_nonneg) fun H₀ _ ⟨before, alone⟩ => ?_
  obtain ⟨K, -, mem⟩ := exists_asked A H₀ t
  have bound := near.lower H₀ (mt (mem _).1 (new H₀ before)) (A.query H₀ s) fun x hx => alone x ((mem x).1 hx)
  simp only [mem, ← Strategy.view_eq_iff_asks] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left (Law.pr_mono _ fun H ⟨again, view⟩ => ⟨view, known _ _ view before, ?_⟩)
    (mul_nonneg zero_le_two (card V).cast_nonneg))
  rw [point_congr view lt, point, Strategy.query_eq view le_rfl]
  exact again

/-- A fresh answer is unlikely to occur again soon. -/
theorem pr_not_alone_le (A : Strategy X V α) (s : ℕ) {t n : ℕ} (le : t ≤ n) (few : n ≤ card V) :
    (μ.pr fun H => Fresh A H s ∧ ¬Alone A H s t) ≤ n * (2 / card V) := by
  have union := μ.pr_exists_le_card_mul_const fun r : Fin n => near.pr_repeats_le A s (r.2.le.trans few)
  rw [card_fin] at union
  refine (Law.pr_mono _ fun H ⟨fresh, crowded⟩ => not_not.1 fun none => crowded fun x asked same => ?_).trans union
  obtain ⟨r, lt, rfl, new⟩ := asked.first
  exact congrArg _ (le_antisymm (not_lt.1 fun later => none ⟨⟨r, lt.trans_le le⟩, later, new, same⟩) (not_lt.1 (fresh r · same)))

/-! ## Meeting -/

variable [Nonempty V] {step : V → X} {seed : ℕ → X} {b n k w : ℕ}

/-- From the start of a chain, each further point is stale with probability at most `2 b n / N`. -/
theorem pr_stale_le (sep : Separate step seed n) (few : b * n ≤ card V) (j m : ℕ) (le : b * j + m ≤ b * n) :
    (μ.pr fun H => ¬∀ i < m, Fresh (chains step seed b) H (b * j + i)) ≤ m * ((b * n : ℕ) * (2 / card V)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have last := μ.pr_exists_le_card_mul_const fun r : Fin (b * n) =>
      near.pr_repeats_le (chains step seed b) r (t := b * j + m) (by omega)
    rw [card_fin] at last
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (Law.pr_le_add _ fun H stale => not_or_of_imp fun fresh => ?_).trans (add_le_add (ih (by omega)) last)
    refine not_not.1 fun none => stale (Nat.forall_lt_succ_right.2 ⟨fresh, fun r lt same => ?_⟩)
    exact none ⟨⟨r, by omega⟩, lt, sep.new_of_fresh le fresh, same.symm⟩

/-- While the chains are sparse, each pair of points is the first meeting with probability at least `1 / (4 N)`. -/
theorem le_pr_firstMeeting (sep : Separate step seed (k + w)) (sparse : 4 * ((b + b * w) * (b * (k + w))) ≤ card V) {s t : ℕ}
    (hs : s < b * k) (ht : t < b * w) : 1 / 4 / card V ≤ μ.pr (FirstMeeting step seed b k · s t) := by
  let A := chains step seed b
  let past (H : X → V) : Prop := Fresh A H s ∧ ∀ i < t, Fresh A H (b * k + i)
  have total := Nat.mul_add b k w
  have parts := Nat.div_add_mod s b
  have offset := Nat.mod_lt s (Nat.pos_of_ne_zero fun zero : b = 0 => by simp [zero] at hs)
  have few : b * (k + w) ≤ card V := by have := Nat.le_mul_of_pos_left (b * (k + w)) (show 0 < b + b * w by omega); omega
  -- With probability one half nothing has gone wrong before step `t`, and then that step has its fair chance.
  have chance : (μ.pr fun H => past H ∧ Alone A H s (b * k + t)) ≤ 2 * card V * μ.pr (FirstMeeting step seed b k · s t) :=
    near.le_pr_repeats A (by omega) past (fun H fresh => sep.new_of_fresh (by omega) fresh.2)
      fun H H' view fresh => ⟨(fresh_congr view (by omega)).2 fresh.1, fun i lt => (fresh_congr view (by omega)).2 (fresh.2 i lt)⟩
  have own := near.pr_stale_le sep few (s / b) (s % b + 1) (by omega)
  have later := near.pr_stale_le sep few k t (by omega)
  have crowded := near.pr_not_alone_le A s (t := b * k + t) (by omega) few
  have wrong : (μ.pr fun H => ¬(past H ∧ Alone A H s (b * k + t))) ≤ _ :=
    (Law.pr_le_add _ fun H wrong => not_or_of_imp fun own => not_or_of_imp fun later =>
      have fresh : Fresh A H s := parts ▸ own _ (Nat.lt_succ_self _)
      ⟨fresh, fun alone => wrong ⟨⟨fresh, later⟩, alone⟩⟩).trans
        (add_le_add own ((Law.pr_or_le _ _ _).trans (add_le_add later crowded)))
  have half : ((s % b + 1 : ℕ) + t + 1) * (b * (k + w) : ℕ) / (card V : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 card_pos) four_pos, one_mul, mul_comm]
    exact_mod_cast le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega : s % b + 1 + t + 1 ≤ b + b * w))) sparse
  rw [Law.pr_not] at wrong
  rw [div_le_iff₀ (Nat.cast_pos.2 card_pos)]
  linear_combination chance / 2 + wrong / 2 + half

/-- **Chains meet about as often as independent points would.** -/
theorem le_pr_meet (sep : Separate step seed (k + w)) (sparse : 4 * ((b + b * w) * (b * (k + w))) ≤ card V) :
    b * k * (b * w) / card V / 4 ≤ μ.pr fun H => ∃ j < k, ∃ i < b, ∃ j' < w, ∃ i' < b,
      (fun v => H (step v))^[i'] (H (seed (k + j'))) = (fun v => H (step v))^[i] (H (seed j)) :=
  calc (b * k * (b * w) / card V / 4 : ℝ) = ∑ _p : Fin (b * k) × Fin (b * w), 1 / 4 / (card V : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, card_prod, card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ μ.ex fun H => count fun p : Fin (b * k) × Fin (b * w) => FirstMeeting step seed b k H p.1 p.2 := by
        rw [ex_count]
        exact Finset.sum_le_sum fun p _ => near.le_pr_firstMeeting sep sparse p.1.2 p.2.2
    _ ≤ _ := Law.ex_mono _ fun H => by
        refine count_le_ind (fun p p' h h' => ?_) fun ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ h => ?_
        · have first {p p' : Fin (b * k) × Fin (b * w)} (h : FirstMeeting step seed b k H p.1 p.2)
              (h' : FirstMeeting step seed b k H p'.1 p'.2) : p.2 ≤ p'.2 :=
            not_lt.1 fun lt => h.1.2 _ lt p'.1 (Nat.lt_add_right _ p'.1.2) h'.2.symm
          have time := le_antisymm (first h h') (first h' h)
          have same := h.2.symm.trans (time ▸ h'.2)
          exact Prod.ext (le_antisymm (not_lt.1 fun lt => h.1.1 _ lt same.symm) (not_lt.1 fun lt => h'.1.1 _ lt same)) time
        · have pos : 0 < b := Nat.pos_of_ne_zero fun zero => by simp [zero] at hs
          refine ⟨s / b, Nat.div_lt_of_lt_mul hs, s % b, Nat.mod_lt s pos, t / b, Nat.div_lt_of_lt_mul ht, t % b, Nat.mod_lt t pos, ?_⟩
          rw [← point_chains _ (Nat.mod_lt t pos), ← point_chains _ (Nat.mod_lt s pos), Nat.mul_add, Nat.add_assoc, Nat.div_add_mod,
            Nat.div_add_mod]
          exact h.2

end NearlyUniform
end ShortCollisions.Attack
