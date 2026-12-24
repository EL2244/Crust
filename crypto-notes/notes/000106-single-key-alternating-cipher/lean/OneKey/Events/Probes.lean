import OneKey.Game.Martingale

/-!
# Few probes hit their targets

Each key looks up a few entries, and then hopes that one more, which is new, has a given output. Among many keys that
succeed we can pick `n` in turn, in many ways, so that each one's last entry is new even after all the lookups of those
before it. Each of these successes has probability about `1 / N`, given the earlier ones.
-/

namespace OneKey.Events
open Equiv Finset

variable {ι K X : Type} [DecidableEq ι] [DecidableEq X] [Fintype ι] [Fintype X]

/-- Suppose that at most `m` entries settle an event `B` and a query. If the answer to the query is new, it is nearly
uniform. -/
theorem pr_new_answer (σ : Letter ι) (v : X) {B : World ι X → Prop} {seen : World ι X → History ι X}
    {query : World ι X → X} {m : ℕ} (real : ∀ ω, B ω → Consistent ω (seen ω)) (short : ∀ ω, (seen ω).length ≤ m)
    (settles : ∀ ω ω', B ω → Consistent ω' (seen ω) → B ω' ∧ query ω' = query ω) :
    (Fintype.card X - m) * ((unif (World ι X)).pr fun ω => B ω ∧ v ∉ outputs (table (seen ω) σ) ∧ ω.perm σ (query ω) = v) ≤
      (unif (World ι X)).pr B := by
  classical
  calc _ ≤ ∑ y, (unif (World ι X)).pr fun ω =>
        (B ω ∧ v ∉ outputs (table (seen ω) σ) ∧ ω.perm σ (query ω) = v) ∧ y ∈ free (seen ω) σ := by
        rw [← Law.ex_card_filter, Law.pr_eq, ← Law.ex_const_mul]
        refine Law.ex_mono _ fun ω => ?_
        have known : #(outputs (table (seen ω) σ)) ≤ m :=
          card_image_le.trans ((card_table_le_used _ σ).trans (List.countP_le_length.trans (short ω)))
        split_ifs with hit
        · simp only [eq_true hit, true_and, filter_mem_eq_inter, univ_inter, free, card_compl, mul_one]
          rw [Nat.cast_sub (card_le_univ _)]
          exact sub_le_sub_left (Nat.cast_le.2 known) _
        · exact (mul_zero _).trans_le (Nat.cast_nonneg _)
    _ ≤ ∑ y, (unif (World ι X)).pr fun ω => ω.perm σ (query ω) = y ∧ B ω := sum_le_sum fun y _ => by
        refine le_trans (Law.pr_mono _ fun ω ⟨⟨hB, hv, hit⟩, hy⟩ => ?_)
          (pr_unif_comp (law_bijective (exchange_involutive σ v y).bijective) _).le
        obtain ⟨still, same⟩ := settles ω _ hB (consistent_exchange (real ω hB) hv (mem_compl.1 hy))
        exact ⟨by rw [same, perm_exchange, Perm.mul_apply, hit, swap_apply_left], still⟩
    _ = _ := (Law.pr_eq_sum_fiber _ B _).symm

/-- Each key sees fewer than `r` entries, which settle its query to `letter`, and hopes for its target as the answer. -/
structure Probes (ι K X : Type) (r : ℕ) where
  letter : Letter ι
  seen : K → World ι X → History ι X
  query : K → World ι X → X
  target : K → X
  real : ∀ k ω, Consistent ω (seen k ω)
  short : ∀ k ω, (seen k ω).length < r
  settles : ∀ k ω ω', Consistent ω' (seen k ω) → seen k ω' = seen k ω ∧ query k ω' = query k ω

namespace Probes

variable {r n : ℕ} (p : Probes ι K X r)

/-- The key hits its target with an entry that is new, even given the history `past`. -/
abbrev Hits (past : History ι X) (ω : World ι X) (k : K) : Prop :=
  p.target k ∉ outputs (table (p.seen k ω ++ past) p.letter) ∧ ω.perm p.letter (p.query k ω) = p.target k

/-- All that a list of successful keys have seen. -/
def record (ω : World ι X) : List K → History ι X
  | [] => []
  | k :: ks => ⟨p.letter, p.query k ω, p.target k⟩ :: (p.seen k ω ++ record ω ks)

/-- The keys, from the last to the first, hit their targets one after another with new entries. -/
def Streak (ω : World ι X) : List K → Prop
  | [] => True
  | k :: ks => Streak ω ks ∧ p.Hits (p.record ω ks) ω k

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] [Fintype X] in
theorem length_record (ω : World ι X) (ks : List K) : (p.record ω ks).length ≤ r * ks.length := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    have := p.short k ω
    simp only [record, List.length_cons, List.length_append, Nat.mul_succ]
    omega

omit [Fintype ι] [Fintype X] in
theorem record_settles {ω : World ι X} {ks : List K} (streak : p.Streak ω ks) : Consistent ω (p.record ω ks) ∧
    ∀ ω', Consistent ω' (p.record ω ks) → p.Streak ω' ks ∧ p.record ω' ks = p.record ω ks := by
  induction ks with
  | nil => simp [record, Streak, Consistent]
  | cons k ks ih =>
    obtain ⟨real, settles⟩ := ih streak.1
    refine ⟨List.forall_mem_cons.2 ⟨streak.2.2, List.forall_mem_append.2 ⟨p.real k ω, real⟩⟩, fun ω' c => ?_⟩
    obtain ⟨hit, c⟩ := List.forall_mem_cons.1 c
    obtain ⟨seen, query⟩ := p.settles k ω ω' (List.forall_mem_append.1 c).1
    obtain ⟨before, same⟩ := settles ω' (List.forall_mem_append.1 c).2
    rw [Streak, Hits, record, seen, query, same]
    exact ⟨⟨before, streak.2.1, hit⟩, rfl⟩

/-- A given key extends a streak with probability at most `2 / N`. -/
theorem pr_streak_cons (room : 2 * (r * n) ≤ Fintype.card X) (k : K) {ks : List K} (short : ks.length < n) :
    Fintype.card X * (unif (World ι X)).pr (p.Streak · (k :: ks)) ≤ 2 * (unif (World ι X)).pr (p.Streak · ks) := by
  have step : (Fintype.card X - (r * n : ℕ)) * (unif (World ι X)).pr (p.Streak · (k :: ks)) ≤ _ :=
    pr_new_answer p.letter (p.target k) (B := (p.Streak · ks)) (seen := fun ω => p.seen k ω ++ p.record ω ks)
      (query := p.query k) (fun ω streak => List.forall_mem_append.2 ⟨p.real k ω, (p.record_settles streak).1⟩)
      (fun ω => by rw [List.length_append]; nlinarith [p.short k ω, p.length_record ω ks])
      fun ω ω' streak c => ⟨((p.record_settles streak).2 ω' (List.forall_mem_append.1 c).2).1,
        (p.settles k ω ω' (List.forall_mem_append.1 c).1).2⟩
  have room : (2 : ℝ) * (r * n : ℕ) ≤ Fintype.card X := by exact_mod_cast room
  nlinarith [(unif (World ι X)).pr_nonneg (p.Streak · (k :: ks))]

variable [Fintype K]

omit [Fintype ι] [Fintype X] in
/-- Each earlier entry spoils the hits of at most `n` keys. -/
theorem card_hits_le (spread : ∀ v, #{k | p.target k = v} ≤ n) (past : History ι X) (ω : World ι X) :
    #{k | p.Hits [] ω k} ≤ #{k | p.Hits past ω k} + past.length * n := by
  classical
  have known : #(outputs (table past p.letter)) ≤ past.length :=
    card_image_le.trans ((card_table_le_used _ _).trans List.countP_le_length)
  have spoilt := (card_biUnion_le_card_mul (outputs (table past p.letter)) _ n fun v _ => spread v).trans
    (Nat.mul_le_mul_right n known)
  refine le_trans (card_le_card fun k hk => ?_) ((card_union_le _ _).trans (Nat.add_le_add_left spoilt _))
  simp only [Hits, mem_union, mem_filter, mem_univ, true_and, mem_biUnion, mem_outputs, mem_table, List.mem_append,
    List.append_nil] at hk ⊢
  grind

/-- If at most `n` keys share a target, it is very unlikely that `r n²` of them hit it. -/
theorem pr_many_hits (hr : 1 ≤ r) (hn : 1 ≤ n) (hK : Fintype.card K ≤ Fintype.card X) (room : 2 * (r * n) ≤ Fintype.card X)
    (spread : ∀ v, #{k | p.target k = v} ≤ n) :
    ((unif (World ι X)).pr fun ω => r * n ^ 2 ≤ #{k | p.Hits [] ω k}) ≤ (2 / (r * n)) ^ n := by
  let μ := unif (World ι X)
  let Many (ω : World ι X) := r * n ^ 2 ≤ #{k | p.Hits [] ω k}
  have pos : (0 : ℝ) < r * n := by exact_mod_cast Nat.mul_pos hr hn
  have size : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (by nlinarith)
  suffices ∀ j (ks : List K), ks.length + j = n →
      (μ.pr fun ω => Many ω ∧ p.Streak ω ks) ≤ (2 / (r * n)) ^ j * μ.pr (p.Streak · ks) by
    simpa only [Streak, and_true, Law.pr_true, mul_one] using this n [] (Nat.zero_add n)
  intro j
  induction j with
  | zero => exact fun ks _ => (μ.pr_mono fun _ => And.right).trans_eq (by rw [pow_zero, one_mul])
  | succ j ih =>
    intro ks length
    have choices : r * n * (μ.pr fun ω => Many ω ∧ p.Streak ω ks) ≤ ∑ k, μ.pr fun ω => Many ω ∧ p.Streak ω (k :: ks) := by
      classical
      rw [← Law.ex_card_filter, Law.pr_eq, ← Law.ex_const_mul]
      refine μ.ex_mono fun ω => ?_
      split_ifs with h
      · simp only [Streak, h.1, h.2, true_and, mul_one, ← Nat.cast_mul, Nat.cast_le]
        have many := (show r * n ^ 2 ≤ _ from h.1).trans (p.card_hits_le spread (p.record ω ks) ω)
        have := Nat.mul_le_mul_right n (p.length_record ω ks)
        have := Nat.mul_le_mul_left (r * n) (show ks.length + 1 ≤ n by omega)
        linarith
      · exact (mul_zero _).trans_le (Nat.cast_nonneg _)
    have luck : ∑ k, μ.pr (p.Streak · (k :: ks)) ≤ 2 * μ.pr (p.Streak · ks) := by
      refine le_of_mul_le_mul_left ?_ size
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ _ fun k _ => p.pr_streak_cons room k (by omega)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hK) (mul_nonneg zero_le_two (μ.pr_nonneg _))
    refine le_of_mul_le_mul_left (choices.trans ?_) pos
    calc _ ≤ ∑ k, (2 / (r * n)) ^ j * μ.pr (p.Streak · (k :: ks)) :=
          sum_le_sum fun k _ => ih (k :: ks) (by rw [List.length_cons]; omega)
      _ ≤ (2 / (r * n)) ^ j * (2 * μ.pr (p.Streak · ks)) := by rw [← mul_sum]; gcongr
      _ = _ := by
          generalize (r * n : ℝ) = y at pos
          rw [pow_succ]
          field_simp

end Probes
end OneKey.Events
