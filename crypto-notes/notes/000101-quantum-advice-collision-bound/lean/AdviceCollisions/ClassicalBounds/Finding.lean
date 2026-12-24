import Shared.Cryptography.Ideal.RandomOracle
import Shared.LinearAlgebra.Binomial

/-!
# What few classical queries can find

The answer to each new query to a random function is uniform. So an algorithm with few queries rarely sees an answer in a small
set, or two answers that are related, or many lucky answers.
-/

noncomputable section
namespace AdviceCollisions.ClassicalBounds
open Finset Cryptography
variable {X V α ι : Type} [DecidableEq X] [DecidableEq V] {n : ℕ} {P P' : Finset (X × V) → Prop} {ε ε' : ℝ}

/-- The queries that `D` asks of `H`, each with its answer. -/
def seen (D : QueryAlg X V α) (H : X → V) : Finset (X × V) := (D.trace H).toFinset

theorem mem_seen {D : QueryAlg X V α} {H : X → V} {e : X × V} : e ∈ seen D H ↔ e.1 ∈ D.asked H ∧ H e.1 = e.2 :=
  List.mem_toFinset.trans QueryAlg.mem_trace

theorem card_seen_le {D : QueryAlg X V α} (queries : D.AtMost n) (H : X → V) : #(seen D H) ≤ n :=
  (List.toFinset_card_le _).trans (queries.length_trace_le H)

variable [Fintype X] [Fintype V] [Nonempty V]

/-- Whatever an algorithm with `n` queries to a random function does, what it sees satisfies `P` with probability at most `ε`. -/
def HardToFind (n : ℕ) (P : Finset (X × V) → Prop) (ε : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃D : QueryAlg X V α⦄, D.AtMost n → ((unif (X → V)).pr fun H => P (seen D H)) ≤ ε

/-! ## Union bounds -/

namespace HardToFind

theorem nonneg (h : HardToFind n P ε) : 0 ≤ ε := (Law.pr_nonneg _ _).trans (h (QueryAlg.atMost_ret ()))

theorem mono (h : HardToFind n P ε) (implies : ∀ G, #G ≤ n → P' G → P G) (le : ε ≤ ε') : HardToFind n P' ε' :=
  fun _ _ queries => (Law.pr_mono _ fun H => implies _ (card_seen_le queries H)).trans ((h queries).trans le)

protected theorem or (h : HardToFind n P ε) (h' : HardToFind n P' ε') : HardToFind n (fun G => P G ∨ P' G) (ε + ε') :=
  fun _ _ queries => (Law.pr_or_le _ _ _).trans (add_le_add (h queries) (h' queries))

theorem exists_mem {s : Finset ι} {P : ι → Finset (X × V) → Prop} (h : ∀ i ∈ s, HardToFind n (P i) ε) :
    HardToFind n (fun G => ∃ i ∈ s, P i G) (#s * ε) :=
  fun _ _ queries => Law.pr_exists_mem_le_card_mul _ s fun i mem => h i mem queries

end HardToFind

/-! ## Lazy sampling -/

/-- One more query either shows nothing new or has a uniform answer. -/
theorem ex_next_le {τ : List (X × V)} (possible : Possible (unif (X → V)) τ) (x : X) (φ : Finset (X × V) → ℝ) {c : ℝ}
    (repeated : φ τ.toFinset ≤ c) (fresh : ((unif V).ex fun v => φ (insert (x, v) τ.toFinset)) ≤ c) :
    ((given (unif (X → V)) τ).ex fun H => φ (τ ++ [(x, H x)]).toFinset) ≤ c := by
  suffices ((given (unif (X → V)) τ).map (· x)).ex (fun v => φ (insert (x, v) τ.toFinset)) ≤ c by simpa
  by_cases old : ∃ v, (x, v) ∈ τ
  · obtain ⟨v, old⟩ := old
    rwa [possible.given_map_of_mem old, Law.ex_pure, insert_eq_of_mem (List.mem_toFinset.2 old)]
  · rwa [given_randomOracle_fresh possible (by simpa using old)]

/-- An answer in a given set. -/
theorem hardToFind_answer (n : ℕ) {targets : Finset V} {d : ℕ} (few : #targets ≤ d) :
    HardToFind n (fun G : Finset (X × V) => ∃ e ∈ G, e.2 ∈ targets) (n * (d / Fintype.card V)) := fun _ _ queries =>
  (Law.pr_mono _ fun _ ⟨e, mem, hit⟩ => ⟨e.1, (mem_seen.1 mem).1, (mem_seen.1 mem).2 ▸ hit⟩).trans <|
    queries.pr_hit_le (E := fun _ v => v ∈ targets) (by positivity) fun _ =>
      (pr_unif_mem targets).trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 few) (Nat.cast_nonneg _))

/-- Two answers that are related, if two uniform values are related with probability at most `p`. -/
theorem hardToFind_related (n : ℕ) {Related : V → V → Prop} (symm : ∀ u v, Related u v → Related v u) {p : ℝ}
    (rare : ((unif V).ex fun u => (unif V).pr (Related u)) ≤ p) :
    HardToFind n (fun G : Finset (X × V) => ∃ e ∈ G, ∃ e' ∈ G, e ≠ e' ∧ Related e.2 e'.2) (n ^ 2 * p) := by
  classical
  intro _ D queries
  have nonneg : 0 ≤ p := (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _).trans rare
  let Found (G : Finset (X × V)) := ∃ e ∈ G, ∃ e' ∈ G, e ≠ e' ∧ Related e.2 e'.2
  -- Each of the `m` remaining answers may be related to one that is known, or to another of them.
  let risk (G : Finset (X × V)) := ∑ e ∈ G, (unif V).pr (Related e.2)
  let Φ (m : ℕ) (G : Finset (X × V)) := (if Found G then 1 else 0) + m * risk G + m ^ 2 * p
  have risk_nonneg (G) : 0 ≤ risk G := sum_nonneg fun _ _ => Law.pr_nonneg _ _
  have risk_grows (G x) : ((unif V).ex fun v => risk (insert (x, v) G)) ≤ p + risk G := by
    refine (Law.ex_mono _ (ψ := fun v => (unif V).pr (Related v) + risk G) fun v => ?_).trans (by simpa [Law.ex_add] using rare)
    by_cases mem : (x, v) ∈ G
    · simpa [insert_eq_of_mem mem] using Law.pr_nonneg _ _
    · exact (sum_insert mem).le
  have finds (G x) : ((unif V).pr fun v => Found (insert (x, v) G)) ≤ (if Found G then 1 else 0) + risk G := by
    split_ifs with before
    · exact le_add_of_le_of_nonneg (Law.pr_le_one _ _) (risk_nonneg G)
    refine le_add_of_nonneg_of_le le_rfl ((Law.pr_mono _ ?_).trans (Law.pr_exists_mem_le _ G _))
    rintro v ⟨e, he, e', he', ne, related⟩
    rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 he' with rfl | he'
    exacts [absurd rfl ne, ⟨e', he', symm _ _ related⟩, ⟨e, he, related⟩, absurd ⟨e, he, e', he', ne, related⟩ before]
  rw [Law.pr_eq]
  refine (queries.ex_le_potential (φ := fun τ => if Found τ.toFinset then 1 else 0) (fun m τ => Φ m τ.toFinset)
    (fun m τ _ _ => ?_) fun m τ x possible _ => ex_next_le possible x (Φ m) ?_ ?_).trans (by simp [Φ, Found, risk])
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg m.cast_nonneg (risk_nonneg _))) (by positivity)
  · simp only [Φ, Nat.cast_succ]
    linarith [risk_nonneg τ.toFinset, mul_nonneg m.cast_nonneg nonneg]
  · simp only [Φ, Nat.cast_succ, Law.ex_add, Law.ex_const, Law.ex_const_mul]
    rw [← Law.pr_eq]
    linarith [finds τ.toFinset x, mul_le_mul_of_nonneg_left (risk_grows τ.toFinset x) m.cast_nonneg,
      mul_nonneg m.cast_nonneg nonneg]

/-- A count of `k` in `k t` queries, if each query has at most `d` lucky answers, and only those raise the count, by one. -/
theorem hardToFind_count (k t d : ℕ) {count : Finset (X × V) → ℕ} (start : count ∅ = 0)
    (step : ∀ G x, ∃ lucky : Finset V, #lucky ≤ d ∧ ∀ v, count (insert (x, v) G) ≤ count G + if v ∈ lucky then 1 else 0) :
    HardToFind (k * t) (fun G => k ≤ count G) ((3 * t * (d / Fintype.card V)) ^ k) := by
  intro _ D queries
  choose lucky few step using step
  have nonneg : (0 : ℝ) ≤ d / Fintype.card V := by positivity
  have choices : ((k * t).choose k : ℝ) ≤ (3 * t) ^ k := by
    rcases k.eq_zero_or_pos with rfl | pos
    · simp
    refine (Nat.choose_le_exp_mul_div_pow _ k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [div_le_iff₀ (Nat.cast_pos.2 pos), Nat.cast_mul, mul_assoc, mul_comm (t : ℝ)]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  rw [mul_pow]
  refine le_trans (queries.pr_count_ge_le (count := fun τ => count τ.toFinset) start (fun τ e => ?_) nonneg
    (fun τ x possible _ => ?_) k) (mul_le_mul_of_nonneg_right choices (pow_nonneg nonneg k))
  · simpa using (step τ.toFinset e.1 e.2).trans (by split_ifs <;> omega : _ ≤ count τ.toFinset + 1)
  rw [Law.pr_eq]
  refine ex_next_le possible x (fun G => if count τ.toFinset < count G then 1 else 0) (by simpa using nonneg) ?_
  rw [← Law.pr_eq]
  refine (Law.pr_mono _ fun v more => by_contra fun unlucky => more.not_ge ?_).trans
    ((pr_unif_mem (lucky τ.toFinset x)).trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 (few _ _)) (Nat.cast_nonneg _)))
  simpa only [ite_eq_right unlucky, add_zero] using step τ.toFinset x v

end AdviceCollisions.ClassicalBounds
