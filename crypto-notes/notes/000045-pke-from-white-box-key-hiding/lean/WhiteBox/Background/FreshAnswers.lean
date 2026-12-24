import Shared.Cryptography.Ideal.Permutations
import Shared.Probability.Coupling

/-!
# Transcripts in which every answer is nearly uniform

An adversary who asks independent random permutations few queries, none of them redundant, gets a nearly uniform answer
each time. That is all one needs to know to bound collisions among the answers, and runs of luck.
-/

noncomputable section
namespace WhiteBox
open Cryptography Finset

variable {Q R : Type}

/-! ## Walks -/

/-- The queries `f 0, …, f w` were asked in this order, and each after the first was formed from the one before and its
answer by the rule `next`. -/
structure IsWalk (next : Q × R → Q) (τ : List (Q × R)) (w : ℕ) (f : ℕ → Q × R) : Prop where
  ordered : ((List.range (w + 1)).map f).Sublist τ
  follows : ∀ j < w, (f (j + 1)).1 = next (f j)

namespace IsWalk
variable {next : Q × R → Q} {τ : List (Q × R)} {w : ℕ} {f : ℕ → Q × R} {e : Q × R}

theorem mem (h : IsWalk next τ w f) {j : ℕ} (le : j ≤ w) : f j ∈ τ :=
  h.ordered.subset (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le le)))

theorem of_cons (h : IsWalk next (e :: τ) w f) : IsWalk next τ w f ∨ f 0 = e := by
  have split : (List.range (w + 1)).map f = f 0 :: _ := congrArg (List.map f) List.range_succ_eq_map
  exact (List.cons_sublist_cons'.1 (split ▸ h.ordered)).imp (fun later => ⟨split ▸ later, h.follows⟩) (·.1)

theorem tail (h : IsWalk next (e :: τ) (w + 1) f) : IsWalk next τ w fun j => f (j + 1) := by
  have ordered := h.ordered
  rw [List.range_succ_eq_map, List.map_cons, List.map_map] at ordered
  exact ⟨ordered.of_cons_cons, fun j hj => h.follows _ (Nat.succ_lt_succ hj)⟩

/-- A walk that is given by its positions in the list. -/
theorem of_positions (i : ℕ → Fin τ.length) (step : ∀ j < w, i j < i (j + 1) ∧ τ[i (j + 1)].1 = next τ[i j]) :
    IsWalk next τ w fun j => τ[i j] := by
  have increasing : ((List.range (w + 1)).map i).IsChain (· < ·) :=
    (List.isChain_map i).2 ((List.isChain_range_succ _ w).2 fun j hj => (step j hj).1)
  have ordered := List.map_getElem_sublist increasing.pairwise
  rw [List.map_map] at ordered
  exact ⟨ordered, fun j hj => (step j hj).2⟩

end IsWalk

/-! ## Fresh answers -/

variable [Finite R] [Nonempty R]

/-- The law of a list of at most `n` distinct queries, with their answers. Given the past, the next query is fixed, and no
set of answers is more than `κ` times as likely as it is for a uniform answer. -/
inductive FreshAnswers (κ : ℝ) : ℕ → Law (List (Q × R)) → Prop
  | stop (n : ℕ) : FreshAnswers κ n (.pure [])
  | ask (n : ℕ) (q : Q) (answer : Law R) (rest : R → Law (List (Q × R))) (spread : ∀ E, answer.pr E ≤ κ * (unif R).pr E)
      (once : ∀ r ∈ answer.support, ∀ τ ∈ (rest r).support, ∀ e ∈ τ, e.1 ≠ q)
      (later : ∀ r ∈ answer.support, FreshAnswers κ n (rest r)) :
      FreshAnswers κ (n + 1) (answer.bind fun r => (rest r).map ((q, r) :: ·))

namespace FreshAnswers
variable {κ ε : ℝ} {n : ℕ} {ν : Law (List (Q × R))}

theorem length_le (h : FreshAnswers κ n ν) : ∀ τ ∈ ν.support, τ.length ≤ n := by
  induction h with
  | stop n => simp
  | ask n q answer rest _ _ _ ih =>
    simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨r, hr, τ, hτ, rfl⟩
    exact Nat.succ_le_succ (ih r hr τ hτ)

/-- The union bound. -/
theorem pr_exists_le (h : FreshAnswers κ n ν) {E : Q × R → Prop} (nonneg : 0 ≤ ε)
    (rare : ∀ q, κ * (unif R).pr (fun r => E (q, r)) ≤ ε) : (ν.pr fun τ => ∃ e ∈ τ, E e) ≤ n * ε := by
  classical
  induction h with
  | stop n => rw [Law.pr_pure, ite_eq_right (by simp)]; positivity
  | ask n q answer rest spread _ _ ih =>
    calc _ ≤ answer.ex fun r => (if E (q, r) then 1 else 0) + n * ε := answer.ex_mono_support fun r hr =>
          ((rest r).pr_le_add (F := fun _ => E (q, r)) fun τ => (List.exists_mem_cons_iff E (q, r) τ).1).trans
            (add_le_add (by rw [Law.pr_eq, Law.ex_const]) (ih r hr))
      _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, Nat.cast_succ]
        linarith [(spread _).trans (rare q)]

/-- The birthday bound. -/
theorem pr_not_pairwise_le (h : FreshAnswers κ n ν) {apart : Q × R → Q × R → Prop} (nonneg : 0 ≤ ε)
    (rare : ∀ e q, κ * (unif R).pr (fun r => ¬apart e (q, r)) ≤ ε) : (ν.pr fun τ => ¬τ.Pairwise apart) ≤ n ^ 2 / 2 * ε := by
  classical
  induction h with
  | stop n => rw [Law.pr_pure, ite_eq_right (by simp)]; positivity
  | ask n q answer rest _ _ later ih =>
    refine answer.ex_le_const_support fun r hr => ?_
    calc ((rest r).pr fun τ => ¬((q, r) :: τ).Pairwise apart)
        ≤ ((rest r).pr fun τ => ∃ e ∈ τ, ¬apart (q, r) e) + (rest r).pr fun τ => ¬τ.Pairwise apart :=
          Law.pr_le_add _ fun τ bad => by
            by_contra! good
            exact bad (.cons good.1 good.2)
      _ ≤ n * ε + n ^ 2 / 2 * ε := add_le_add ((later r hr).pr_exists_le nonneg (rare _)) (ih r hr)
      _ ≤ _ := by push_cast; linarith

variable {next : Q × R → Q} {hit : Q × R → Prop} [DecidablePred hit]

/-- Once its first query is fixed, each query of a walk can be recognized before it is answered. So if an answer is a hit
with probability at most `ε`, then the hits of the walk obey Chernoff's bound. -/
theorem pr_walk_from_le (h : FreshAnswers κ n ν) (nonneg : 0 ≤ ε) (rare : ∀ q, κ * (unif R).pr (fun r => hit (q, r)) ≤ ε)
    (w : ℕ) (start : Q) {θ : ℝ} (pos : 0 < θ) :
    (ν.pr fun τ => ∃ f, IsWalk next τ w f ∧ (f 0).1 = start ∧ θ ≤ 2 ^ #{j ∈ range w | hit (f j)}) ≤ (1 + ε) ^ w / θ := by
  classical
  induction h generalizing w start θ with
  | stop n =>
    rw [Law.pr_pure, ite_eq_right fun ⟨f, walk, _⟩ => List.not_mem_nil (IsWalk.mem walk le_rfl)]
    positivity
  | ask n q answer rest spread once _ ih =>
    obtain _ | w := w
    · exact (Law.pr_le_ex _ (φ := fun _ => (1 + ε) ^ 0 / θ) (fun _ => by positivity)
        fun _ ⟨_, _, _, le⟩ => (one_le_div pos).2 (by simpa using le)).trans (Law.ex_const ..).le
    simp only [Law.pr_bind, Law.pr_map]
    obtain rfl | other := eq_or_ne q start
    · let gain (r : R) : ℝ := if hit (q, r) then 2 else 1
      have gain_pos (r : R) : 0 < gain r := by unfold gain; split_ifs <;> norm_num
      calc _ ≤ answer.ex fun r => (1 + ε) ^ w / (θ / gain r) := answer.ex_mono_support fun r hr => by
            refine le_trans (Law.pr_mono_support _ ?_) (ih r hr w (next (q, r)) (div_pos pos (gain_pos r)))
            rintro τ hτ ⟨f, walk, first, lucky⟩
            have head := walk.of_cons.resolve_left fun later => once r hr τ hτ _ (later.mem (Nat.zero_le _)) first
            refine ⟨_, walk.tail, head ▸ walk.follows 0 w.succ_pos, (div_le_iff₀ (gain_pos r)).2 (lucky.trans_eq ?_)⟩
            rw [card_filter, sum_range_succ', ← card_filter, pow_add, head, pow_ite, pow_one, pow_zero]
        _ = answer.ex gain * ((1 + ε) ^ w / θ) := by
            rw [← Law.ex_mul_const]
            exact answer.ex_congr fun r => by rw [div_div_eq_mul_div]; ring
        _ ≤ (1 + ε) * ((1 + ε) ^ w / θ) := mul_le_mul_of_nonneg_right
            ((answer.ex_ite ..).trans_le (by linarith [(spread _).trans (rare q)])) (by positivity)
        _ = _ := by ring
    · refine answer.ex_le_const_support fun r hr => le_trans (Law.pr_mono _ ?_) (ih r hr (w + 1) start pos)
      exact fun τ ⟨f, walk, first, lucky⟩ =>
        ⟨f, walk.of_cons.resolve_right fun head => other (by rw [← first, head]), first, lucky⟩

/-- A union bound over the first query. -/
theorem pr_walk_le (h : FreshAnswers κ n ν) (nonneg : 0 ≤ ε) (rare : ∀ q, κ * (unif R).pr (fun r => hit (q, r)) ≤ ε)
    (w : ℕ) {θ : ℝ} (pos : 0 < θ) :
    (ν.pr fun τ => ∃ f, IsWalk next τ w f ∧ θ ≤ 2 ^ #{j ∈ range w | hit (f j)}) ≤ n * ((1 + ε) ^ w / θ) := by
  classical
  induction h with
  | stop n =>
    rw [Law.pr_pure, ite_eq_right fun ⟨f, walk, _⟩ => List.not_mem_nil (IsWalk.mem walk le_rfl)]
    positivity
  | ask n q answer rest spread once later ih =>
    have first := (ask n q answer rest spread once later).pr_walk_from_le (next := next) nonneg rare w q pos
    simp only [Law.pr_bind, Law.pr_map] at first ⊢
    rw [Nat.cast_succ, add_one_mul]
    refine le_trans ?_ (add_le_add (answer.ex_le_const_support ih) first)
    rw [← Law.ex_add]
    exact answer.ex_mono fun r => Law.pr_le_add _ fun τ ⟨f, walk, lucky⟩ =>
      walk.of_cons.imp (⟨f, ·, lucky⟩) fun head => ⟨f, walk, congrArg Prod.fst head, lucky⟩

end FreshAnswers

/-! ## Independent random permutations give fresh answers -/

variable {K X α : Type}

/-- A query in either direction, with its answer, says that `π k y = x` for one triple `(k, y, x)`. -/
theorem answer_iff_triple (π : K → Equiv.Perm X) (e : (K × Bool × X) × X) :
    bothWays (π e.1.1) e.1.2 = e.2 ↔ π (tripleOf e).1 (tripleOf e).2.1 = (tripleOf e).2.2 :=
  bothWays_eq_iff (e := (e.1.2, e.2))

variable [Finite K] [Fintype X] [Nonempty X] {n : ℕ} {κ : ℝ} (room : n < Fintype.card X)
  (ratio : 1 / (Fintype.card X - n : ℕ) ≤ κ * (1 / Fintype.card X))
include room ratio

/-- After the answers `τ`, a query that is not redundant has at least `|X| - n` equally likely answers. -/
theorem freshAnswers_of_irredundant (B : QueryAlg (K × Bool × X) X α) {m : ℕ} {τ} (few : B.AtMost m)
    (total : τ.length + m ≤ n) (possible : Possible (idealCipher K X) τ)
    (irredundant : B.Irredundant {O | O ∈ (idealCipher K X).support ∧ Agrees O τ}) :
    FreshAnswers κ m ((given (idealCipher K X) τ).map (B.trace ·)) := by
  classical
  induction B generalizing m τ with
  | ret a => exact (Law.map_const _ []).symm ▸ .stop m
  | ask q k ih =>
    obtain _ | m := m
    · simp at few
    have split : (given (idealCipher K X) τ).map ((QueryAlg.ask q k).trace ·) = ((given (idealCipher K X) τ).map (· q)).bind
        fun r => ((given (idealCipher K X) (τ ++ [(q, r)])).map ((k r).trace ·)).map ((q, r) :: ·) :=
      Law.ext' fun φ => possible.ex_given q fun r O => φ ((q, r) :: (k r).trace O)
    have new (r : X) : tripleOf (q, r) ∉ τ.map tripleOf := fun old => by
      obtain ⟨e, mem, same⟩ := List.mem_map.1 old
      obtain ⟨O, ⟨hO, agrees⟩, differs⟩ := irredundant.1 r
      obtain ⟨π, rfl⟩ := mem_support_law.1 hO
      exact differs ((answer_iff_triple π (q, r)).2 (same ▸ (answer_iff_triple π e).1 (agrees e mem)))
    have next {r : X} (hr : r ∈ ((given (idealCipher K X) τ).map (· q)).support) :
        Possible (idealCipher K X) (τ ++ [(q, r)]) := by
      obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 hr
      exact possible.snoc hO q
    rw [split]
    refine .ask m q _ _ (Law.pr_le_mul_pr_of_mass_le fun r => ?_) (fun r hr σ hσ e he same => ?_) fun r hr => ?_
    · rw [mass_unif]
      exact (pr_given_idealCipher_le possible
        (((List.length_map _).trans_le (List.length_filter_le ..)).trans (by omega)) room (new r)).trans ratio
    · obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 hσ
      obtain rfl : O q = r := ((next hr).mem_support.1 hO).2 (q, r) (by simp)
      have asked := (QueryAlg.mem_trace.1 he).1
      rw [same] at asked
      exact (List.nodup_cons.1 (irredundant.nodup O)).1 asked
    · exact ih r (QueryAlg.atMost_ask_succ.1 few r) (by simp; omega) (next hr) (by simpa [and_assoc] using irredundant.2 r)

/-- We may assume that the adversary never repeats or inverts a query. -/
theorem exists_freshAnswers {A : QueryAlg (K × Bool × X) X α} (few : A.AtMost n) :
    ∃ B : QueryAlg (K × Bool × X) X α, (∀ O ∈ (idealCipher K X).support, B.run O = A.run O) ∧
      FreshAnswers κ n ((idealCipher K X).map (B.trace ·)) := by
  obtain ⟨B, irredundant, cheap, same⟩ := A.exists_irredundant {O | O ∈ (idealCipher K X).support ∧ Agrees O []}
  rw [QueryAlg.atMost_iff_costsAtMost] at few
  exact ⟨B, fun O hO => (same O ⟨hO, agrees_nil⟩).1, given_nil (idealCipher K X) ▸ freshAnswers_of_irredundant room ratio B
    (QueryAlg.atMost_iff_costsAtMost.2 (cheap _ _ few)) (by simp) (possible_nil _) irredundant⟩

end WhiteBox
