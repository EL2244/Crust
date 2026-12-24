import OneWayActions.Eve.Rehearsing
import OneWayActions.Attack.HeavyQueries
import Shared.LinearAlgebra.Growth

/-!
# Every protocol is broken, except with exponentially small probability

In the quotient, the oracle is a table of random strings, so Lemma 5.4 supplies an attack. Eve runs it inside her votes
(`Programs`), which works in one trial (`OneTrial`), and after rehearsals for almost every oracle (`Rehearsing`). It remains
to choose her parameters, and to give her fair coins.

We go straight to the universal eavesdropper of Section 6.2. So the two cases of Section 5.6, where Eve is a circuit that
depends on the oracle, do not appear.
-/

noncomputable section
namespace OneWayActions.Hashing
open Cryptography Classical Filter

variable {H : Hashing} {C : Type} [Finite C] [Nonempty C] {P : QueryProtocol H.Query Answer C} {T : ℕ}

/-- To someone who can decode, a protocol in the quotient is a protocol with a table of random strings. So Lemma 5.4 breaks
it. We choose the attack so that it depends only on the law `μ` of the table, which Eve's program can work out. -/
theorem exists_attack_in_quotient (small : P.Within Query.size T) (h : H.History) (π : H.Position → H.Position)
    {rule : H.Rule} (few : ∀ w p τ, (rule w p τ).card ≤ 2 * w.precision) (μ : Law (Table H.Query)) :
    ∃ attack : List Bool → TableAlg H.Query Bool, (∀ t, (attack t).AtMost (attackCost (3 * T))) ∧
      ((∃ U G₀, μ = redraw U G₀ ∧ attackCost (3 * T) * density U ≤ 1) →
        (μ.ex fun G => (P.outcome (h.override (quotient π rule G))).pr fun o =>
          (attack o.transcript).run G.reply ≠ o.key bob) ≤
        (μ.ex fun G => P.error (h.override (quotient π rule G))) + 1 / 100) := by
  by_cases sparse : ∃ U G₀, μ = redraw U G₀ ∧ attackCost (3 * T) * density U ≤ 1
  swap
  · exact ⟨fun _ => .ret false, fun _ => QueryAlg.atMost_ret _, sparse.elim⟩
  obtain ⟨U, G₀, rfl, sparse⟩ := sparse
  choose emulate cheap right using exists_emulation π rule few h
  have lookups {M : H.Alg Bool} (cost : M.CostsAtMost Query.size T) : (M.subst emulate).CostsAtMost (fun _ => 1) (3 * T) :=
    (costsAtMost_weight cost).subst fun i => QueryAlg.atMost_iff_costsAtMost.1 (cheap i)
  obtain ⟨attack, atMost, wins⟩ := exists_attack U G₀ (P := P.subst emulate) (q := 3 * T)
    ⟨small.messages.trans (by omega), fun c t => lookups (small.say c t), fun p c t => lookups (small.key p c t)⟩ sparse
  exact ⟨attack, atMost, fun _ => by simpa only [QueryProtocol.error, QueryProtocol.outcome_subst, right] using wins⟩

omit [Nonempty C] in
/-- An arena for the parties that also lets Eve mention each of their strings. -/
theorem exists_arena_with_mentions {q : ℕ} (cost : ∀ c, (P.play c).CostsAtMost Query.size q) {q' : ℕ} (le : q + 2 ≤ q') :
    ∃ V, IsArena V q' ∧ (∀ c, StaysIn (P.play c) V) ∧
      ∀ c (F : Table H.Query), F.Valid → ∀ y ∈ History.strings ((P.play c).trace (oracle F)), mention y ∈ V := by
  obtain ⟨V, arena, inside⟩ := exists_arena P.play (q := q') fun c => (cost c).mono (by omega)
  let strings := (Finset.range (q + 1)).biUnion fun n => (randomString n).support
  have mem_strings {y : List Bool} : y ∈ strings ↔ y.length ≤ q := by simp [strings]
  refine ⟨V ∪ strings.image mention, ⟨fun i mem => ?_, fun z short => Finset.mem_union_left _ (arena.encode_mem z short)⟩,
    fun c F valid i mem => Finset.mem_union_left _ (inside c F valid i mem), fun c F valid y mem => ?_⟩
  · refine (Finset.mem_union.1 mem).elim (arena.size_le i) fun mem => ?_
    obtain ⟨y, short, rfl⟩ := Finset.mem_image.1 mem
    exact (size_mention y).trans_le ((Nat.add_le_add_right (mem_strings.1 short) 2).trans le)
  · obtain ⟨i, a, traced, occurs⟩ := History.mem_strings.1 mem
    obtain ⟨asked, rfl⟩ : i ∈ (P.play c).asked (oracle F) ∧ oracle F i = a := QueryAlg.mem_trace.1 traced
    have short : y.length ≤ q := (Query.length_le_size valid occurs).trans (cost_le_of_asked (cost c) asked)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_strings.2 short))

/-- Eve can prepare for any protocol, with parameters that are powers of any large enough `b`. -/
theorem exists_plan (small : P.Within Query.size T) {b : ℕ} (large : 10 ^ 4 ≤ b) (size : (T + 2) * T + 2 ≤ b)
    (lookups : attackCost (3 * T) ≤ b) {predict} (predicts : H.Predicts predict (b ^ 32) b (1 / (b ^ 2 : ℕ))) :
    ∃ plan : H.Plan C, plan.protocol = P ∧ plan.toParameters = .powers b := by
  obtain ⟨V, arena, inside, listed⟩ := exists_arena_with_mentions small.play size
  choose attack atMost wins using fun h π => exists_attack_in_quotient small h π (predicts.few π)
  have enough := Parameters.enough_powers large
  refine ⟨{ toParameters := .powers b, enough, arena := V, isArena := arena, attack, protocol := P, inside, listed, predict,
            predicts, atMost := fun h π μ t => (atMost h π μ t).mono lookups
            cost := fun c => (small.play c).mono ((Nat.le_add_right _ 2).trans size)
            breaks := fun h π U G₀ sparse => wins h π _ ⟨U, G₀, rfl, ?_⟩ }, rfl, rfl⟩
  exact (mul_le_mul (Nat.cast_le.2 lookups) sparse (density_nonneg U) b.cast_nonneg).trans (enough.luck.trans (by norm_num))

/-- Fair coins give a uniform member of any set whose size is a power of two. -/
theorem exists_law_eq_unif {X : Type} [Finite X] [Nonempty X] {r n : ℕ} (card : Nat.card X = 2 ^ r) (le : r ≤ n) :
    ∃ draw : Str n → X, law draw = unif X := by
  have := Fintype.ofFinite X
  have split : Str n ≃ X × Str (n - r) := Fintype.equivOfCardEq <| by
    rw [Nat.card_eq_fintype_card] at card
    simp [card, ← pow_add, Nat.add_sub_cancel' le]
  exact ⟨_, law_fst_of_bijective split.bijective⟩

/-- If `b` is a power of two, then `b ^ 45` fair coins are enough for Eve. -/
theorem Plan.exists_coins (plan : H.Plan (Str T)) {m n : ℕ} (numbers : plan.toParameters = .powers (2 ^ m))
    (large : T + 7 ≤ 2 ^ m) (le : (2 ^ m) ^ 45 ≤ n) : ∃ draw : Str n → plan.Coins, law draw = unif plan.Coins := by
  refine exists_law_eq_unif (r := m + ((T * 2 + m * 2) * 2 ^ m + m * 2)) ?_ (le_trans ?_ le)
  · have card : Nat.card plan.Coins = plan.k * (((2 ^ T) ^ 2 * plan.J) ^ plan.k * plan.J) := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      simp
    rw [card, numbers]
    simp only [Parameters.powers, pow_add, pow_mul]
  · have short : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    generalize 2 ^ m = b at short large
    calc m + ((T * 2 + m * 2) * b + m * 2) ≤ b * b + ((b * 2 + b * 2) * b + b * b * 2) := by
          have := Nat.le_mul_self b
          gcongr ?_ + ((?_ * 2 + ?_ * 2) * b + ?_ * 2) <;> omega
      _ = 7 * b ^ 2 := by ring
      _ ≤ b * b ^ 44 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ = b ^ 45 := by ring

/-- A plan gives an eavesdropper with `n` fair coins and queries of total size at most `n`. -/
theorem Plan.exists_eavesdropper (plan : H.Plan (Str T)) {m n : ℕ} (numbers : plan.toParameters = .powers (2 ^ m))
    (large : 10 ^ 4 + 40000 * T ≤ 2 ^ m) (budget : (2 ^ m) ^ 45 ≤ n) :
    ∃ eve : List Bool → Str n → H.Alg Bool, (∀ t r, (eve t r).CostsAtMost Query.size n) ∧
      Unlikely (fun F => plan.protocol.error (oracle F) ≤ 0.02 ∧ ((plan.protocol.outcome (oracle F)).ex fun o =>
        (unif (Str n)).pr fun r => (eve o.transcript r).run (oracle F) = o.key bob) ≤ 0.6) (1 / 2 ^ T) := by
  obtain ⟨draw, fair⟩ := plan.exists_coins numbers (by omega) budget
  have many : 40000 * T ≤ plan.k := by
    simp only [numbers, Parameters.powers]
    omega
  have affordable : plan.totalLength * plan.s ≤ n := by
    rw [numbers]
    exact (Nat.mul_le_mul_right _ (Parameters.totalLength_powers_le (by omega))).trans ((pow_add _ 13 32).ge.trans budget)
  -- Eve stops if she runs over her budget, which for a proper table she never does.
  refine ⟨fun t r => (plan.eavesdropper t (draw r)).cutOff Query.size false n,
    fun _ _ => QueryAlg.costsAtMost_cutOff _ _ _ _, (Plan.unlikely_failure many).mono (fun F proper bad => ?_) le_rfl⟩
  have same (t r) := (QueryAlg.cutOff_of_le false ((Plan.cost_eavesdropper (P := plan) proper t r).trans affordable)).1
  simpa only [Plan.success, ← fair, pr_law, same] using bad

/-- **Eve.** Every large protocol of size `T` has an eavesdropper of polynomial cost, who does not depend on the table.
Except for a fraction `2 ^ (-T)` of the tables, she guesses Bob's key with probability above 0.6 if the error is at most
0.02. -/
theorem exists_eavesdropper (predictable : H.Predictable) : ∃ c : ℕ, ∀ᶠ T : ℕ in atTop,
    ∀ P : QueryProtocol H.Query Answer (Str T), P.Within Query.size T →
      ∃ eve : List Bool → Str (T ^ c) → H.Alg Bool, (∀ t r, (eve t r).CostsAtMost Query.size (T ^ c)) ∧
        Unlikely (fun F => P.error (oracle F) ≤ 0.02 ∧ ((P.outcome (oracle F)).ex fun o =>
          (unif (Str (T ^ c))).pr fun r => (eve o.transcript r).run (oracle F) = o.key bob) ≤ 0.6) (1 / 2 ^ T) := by
  obtain ⟨q₀, predictable⟩ := eventually_atTop.1 predictable
  -- The base `b` is a power of two above all that it has to exceed.
  let need (T : ℕ) := q₀ + 10 ^ 4 + (T + 2) * T + attackCost (3 * T) + 40000 * T
  obtain ⟨c, polynomial⟩ := Shared.polyBounded_iff_eventually.1
    (show Shared.PolyBounded fun T => (2 * need T) ^ 45 by simp only [need, attackCost]; fun_prop)
  refine ⟨c, polynomial.mono fun T polynomial P small => ?_⟩
  obtain ⟨m, above, below⟩ : ∃ m, need T < 2 ^ m ∧ 2 ^ m ≤ 2 * need T :=
    ⟨(need T).log2 + 1, Nat.lt_log2_self, pow_succ' 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.log2_self_le (by simp [need]))⟩
  have budget : (2 ^ m) ^ 45 ≤ T ^ c := (Nat.pow_le_pow_left below 45).trans polynomial
  have square : 2 ^ m ≤ (2 ^ m) ^ 2 := Nat.le_self_pow two_ne_zero _
  clear polynomial below
  simp only [need] at above
  obtain ⟨predict, predicts⟩ := predictable ((2 ^ m) ^ 2) (by omega) ((2 ^ m) ^ 32) (pow_mul _ 2 16).ge
  obtain ⟨plan, rfl, numbers⟩ := exists_plan small (b := 2 ^ m) (by omega) (by omega) (by omega) (predicts.mono square)
  exact plan.exists_eavesdropper numbers (by omega) budget

end OneWayActions.Hashing
