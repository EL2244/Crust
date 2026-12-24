import Shared.Cryptography.Ideal.Permutations

/-!
# Games with a state, and lazy sampling

A game answers queries with the help of a state and of fresh coins. This file has the rules for reasoning about games,
including the fundamental lemma of Bellare and Rogaway, and shows that an oracle can be drawn one answer at a time.
-/

noncomputable section
namespace Cryptography
open Finset

variable {Q R σ σ' α β : Type} {n : ℕ}

/-- A game takes a state and a query to an answer and the next state. -/
abbrev Game (Q R σ : Type) : Type := σ → Q → Law (R × σ)

/-- The game whose state is the trace `τ` so far, and which draws its answer to `q` from `next τ q`. -/
def lazyGame (next : List (Q × R) → Q → Law R) : Game Q R (List (Q × R)) :=
  fun τ q => (next τ q).map fun r => (r, τ ++ [(q, r)])

namespace QueryAlg

/-- The output and the last state, when the algorithm plays `G` from the state `s`. -/
def play (G : Game Q R σ) : QueryAlg Q R α → σ → Law (α × σ)
  | ret a, s => Law.pure (a, s)
  | ask q k, s => (G s q).bind fun p => (k p.1).play G p.2

variable {G G' : Game Q R σ} {A : QueryAlg Q R α} {s : σ}

@[simp] theorem play_ret (a : α) : (ret a).play G s = Law.pure (a, s) := rfl
@[simp] theorem play_ask (q : Q) (k : R → QueryAlg Q R α) :
    (ask q k).play G s = (G s q).bind fun p => (k p.1).play G p.2 := rfl

theorem play_bind (A : QueryAlg Q R α) (f : α → QueryAlg Q R β) (s : σ) :
    (A.bind f).play G s = (A.play G s).bind fun p => (f p.1).play G p.2 := by
  induction A generalizing s <;> simp [*]

/-- An invariant holds at the end. -/
theorem play_invariant {I : σ → Prop} (start : I s) (step : ∀ s q, I s → ∀ p ∈ (G s q).support, I p.2) :
    ∀ p ∈ (A.play G s).support, I p.2 := by
  induction A generalizing s with
  | ret a => simpa using start
  | ask q k ih =>
    intro p hp
    obtain ⟨r, hr, hp⟩ := Law.mem_support_bind.1 hp
    exact ih r.1 (step s q start r hr) p hp

/-- The state can be replaced by a function of it that determines the answers. -/
theorem play_map_state {H : Game Q R σ'} (f : σ → σ') {I : σ → Prop} (start : I s)
    (step : ∀ s q, I s → ∀ p ∈ (G s q).support, I p.2) (same : ∀ s q, I s → H (f s) q = (G s q).map (Prod.map id f)) :
    A.play H (f s) = (A.play G s).map (Prod.map id f) := by
  induction A generalizing s with
  | ret a => rfl
  | ask q k ih =>
    rw [play_ask, same s q start]
    exact Law.bind_congr_support (G s q) fun p hp => ih p.1 (step s q start p hp)

/-- The union bound in a game. `I m s` is an invariant that may mention the number `m` of queries left. -/
theorem AtMost.pr_play_bad_le (hA : A.AtMost n) {bad : σ → Prop} {I : ℕ → σ → Prop} {p : ℝ} (nonneg : 0 ≤ p) (start : I n s)
    (good : ¬bad s) (step : ∀ m s q, I (m + 1) s → ¬bad s →
      (G s q).pr (bad ·.2) ≤ p ∧ ∀ r ∈ (G s q).support, ¬bad r.2 → I m r.2) :
    (A.play G s).pr (bad ·.2) ≤ n * p := by
  classical
  induction A generalizing n s with
  | ret a => rw [play_ret, Law.pr_pure, ite_eq_right good]; positivity
  | ask q k ih =>
    obtain _ | n := n
    · simp at hA
    obtain ⟨rare, keeps⟩ := step n s q start good
    refine (Law.ex_mono_support (G s q) (ψ := fun r => (if bad r.2 then 1 else 0) + n * p) fun r hr => ?_).trans ?_
    · split_ifs with h
      · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      · exact (ih r.1 (atMost_ask_succ.1 hA _) (keeps r hr h) h).trans_eq (zero_add _).symm
    · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
      push_cast
      linarith

/-- Two games behave alike until the state is bad, and a bad state stays bad. -/
structure _root_.Cryptography.IdenticalUntil (bad : σ → Prop) (G G' : Game Q R σ) : Prop where
  same : ∀ s q (φ : R × σ → ℝ), ¬bad s → (∀ p, bad p.2 → φ p = 0) → (G s q).ex φ = (G' s q).ex φ
  left : ∀ s q, bad s → ∀ p ∈ (G s q).support, bad p.2
  right : ∀ s q, bad s → ∀ p ∈ (G' s q).support, bad p.2

variable {bad : σ → Prop}

theorem pr_play_good_eq (h : IdenticalUntil bad G G') (A : QueryAlg Q R α) (s : σ) (E : α × σ → Prop) :
    ((A.play G s).pr fun p => E p ∧ ¬bad p.2) = (A.play G' s).pr fun p => E p ∧ ¬bad p.2 := by
  have lost {H : Game Q R σ} (sticks : ∀ s q, bad s → ∀ p ∈ (H s q).support, bad p.2) (B : QueryAlg Q R α) {s} (hs : bad s) :
      ((B.play H s).pr fun p => E p ∧ ¬bad p.2) = 0 :=
    Law.pr_eq_zero_iff.2 fun p hp e => e.2 (play_invariant hs sticks p hp)
  induction A generalizing s with
  | ret a => rfl
  | ask q k ih =>
    by_cases hs : bad s
    · rw [lost h.left _ hs, lost h.right _ hs]
    · simp only [play_ask, Law.pr_bind, ih]
      exact h.same s q _ hs fun p hp => lost h.right _ hp

/-- The state turns bad equally often in both games. -/
theorem pr_play_bad_eq (h : IdenticalUntil bad G G') (A : QueryAlg Q R α) (s : σ) :
    (A.play G s).pr (bad ·.2) = (A.play G' s).pr (bad ·.2) := by
  simpa [Law.pr_not] using pr_play_good_eq h A s fun _ => True

/-- **The fundamental lemma of game playing.** -/
theorem close_play (h : IdenticalUntil bad G G') (A : QueryAlg Q R α) (s : σ) :
    Close ((A.play G s).pr (bad ·.2)) (A.play G s) (A.play G' s) := close_of_pr_le fun E =>
  ((A.play G s).pr_le_add (F := fun p => E p ∧ ¬bad p.2) (G := (bad ·.2)) fun _ _ => by tauto).trans
    (add_le_add ((pr_play_good_eq h A s E).trans_le (Law.pr_mono _ fun _ => And.left)) le_rfl)

/-! ## Lazy sampling -/

variable {μ : Law (Q → R)} {next : List (Q × R) → Q → Law R}

private theorem given_ask {τ : List (Q × R)} (hτ : Possible μ τ) (q : Q) (k : R → QueryAlg Q R α) :
    ((given μ τ).map fun O => ((ask q k).run O, τ ++ (ask q k).trace O)) = ((given μ τ).map (· q)).bind fun r =>
      (given μ (τ ++ [(q, r)])).map fun O => ((k r).run O, τ ++ [(q, r)] ++ (k r).trace O) :=
  Law.ext' fun φ => by simpa using hτ.ex_given q fun r O => φ ((k r).run O, τ ++ (q, r) :: (k r).trace O)

/-- **Lazy sampling.** Drawing each answer from its law given the trace so far is the same as drawing the oracle first. -/
theorem play_lazyGame (h : ∀ τ q, Possible μ τ → next τ q = (given μ τ).map (· q)) (A : QueryAlg Q R α) :
    A.play (lazyGame next) [] = μ.map fun O => (A.run O, A.trace O) := by
  suffices ∀ τ, Possible μ τ → A.play (lazyGame next) τ = (given μ τ).map fun O => (A.run O, τ ++ A.trace O) by
    simpa using this [] (possible_nil μ)
  induction A with
  | ret a => simp
  | ask q k ih =>
    intro τ hτ
    rw [given_ask hτ, play_ask, lazyGame, h τ q hτ]
    exact Law.bind_congr_support (given μ τ) fun O hO => ih (O q) _ (hτ.snoc hO q)

/-- If answer number `i` is drawn from the right law only up to the distance `e i`, then the distances add up. -/
theorem AtMost.close_play_lazyGame (hA : A.AtMost n) {e : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ e i)
    (h : ∀ τ q, Possible μ τ → τ.length < n → Close (e τ.length) (next τ q) ((given μ τ).map (· q))) :
    Close (∑ i ∈ range n, e i) (A.play (lazyGame next) []) (μ.map fun O => (A.run O, A.trace O)) := by
  suffices ∀ (B : QueryAlg Q R α) m τ, B.AtMost m → Possible μ τ → τ.length + m = n →
      Close (∑ i ∈ range m, e (τ.length + i)) (B.play (lazyGame next) τ)
        ((given μ τ).map fun O => (B.run O, τ ++ B.trace O)) by
    simpa using this A n [] hA (possible_nil μ) (by simp)
  intro B
  induction B with
  | ret a => exact fun m τ _ _ _ => .of_eq (by simp) (sum_nonneg fun _ _ => nonneg _)
  | ask q k ih =>
    rintro (_ | m) τ hB hτ total
    · simp at hB
    rw [given_ask hτ, sum_range_succ', add_comm]
    refine ((h τ q hτ (by omega)).bind_left fun r => (k r).play (lazyGame next) (τ ++ [(q, r)])).trans
      (.bind_support _ fun r hr => ?_)
    obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 hr
    exact (ih (O q) m _ (atMost_ask_succ.1 hB _) (hτ.snoc hO q) (by simp; omega)).mono
      (by simp [add_assoc, add_comm 1])

end QueryAlg

/-- The lazy random function repeats an old answer and draws a new one uniformly. -/
def lazyFunction [DecidableEq Q] [Finite R] [Nonempty R] (τ : List (Q × R)) (q : Q) : Law R :=
  (τ.find? (·.1 = q)).elim (unif R) fun e => Law.pure e.2

theorem QueryAlg.play_lazyFunction [DecidableEq Q] [Finite Q] [Finite R] [Nonempty R] (A : QueryAlg Q R α) :
    A.play (lazyGame lazyFunction) [] = (randomOracle Q R).map fun O => (A.run O, A.trace O) := by
  refine play_lazyGame (fun τ q hτ => ?_) A
  rw [lazyFunction]
  cases found : τ.find? (·.1 = q) with
  | none =>
    refine (given_randomOracle_fresh hτ fun old => ?_).symm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 old
    simpa using List.find?_eq_none.1 found e he
  | some e =>
    obtain rfl : e.1 = q := by simpa using List.find?_some found
    exact (hτ.given_map_of_mem (List.mem_of_find?_eq_some found)).symm

/-- An ideal permutation answers a new query, in either direction, almost uniformly. With `close_play_lazyGame` this gives the
switching lemma with inverse queries. -/
theorem close_unif_given_idealPermutation {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] {τ : List ((Bool × X) × X)}
    (hτ : Possible (idealPermutation X) τ) {q : Bool × X} (new : ∀ r, pairOf (q, r) ∉ knownPairs τ) :
    Close (τ.length / Fintype.card X) (unif X) ((given (idealPermutation X) τ).map (· q)) := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rcases le_or_gt (Fintype.card X) τ.length with long | room
  · exact (close_one _ _).mono ((one_le_div pos).2 (Nat.cast_le.2 long))
  have gap : (0 : ℝ) < Fintype.card X - τ.length := sub_pos.2 (Nat.cast_lt.2 room)
  refine (close_of_mass_ratio (g := fun _ => τ.length / Fintype.card X) (fun _ _ => by positivity) fun r _ => ?_).mono
    (Law.ex_const _ _).le
  rw [one_sub_div pos.ne', mass_unif]
  refine (mul_le_mul_of_nonneg_left (pr_given_idealPermutation_le hτ le_rfl room (new r)) (by positivity)).trans_eq ?_
  rw [Nat.cast_sub room.le]
  field_simp

end Cryptography
