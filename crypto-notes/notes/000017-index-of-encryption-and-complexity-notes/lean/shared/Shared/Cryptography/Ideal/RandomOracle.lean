import Shared.Cryptography.Ideal.Adaptive
import Shared.Probability.Birthday

/-!
# Random oracles

The values that an algorithm has not seen are still independent and uniform. The standard bounds for finding preimages and
collisions follow.
-/

noncomputable section
namespace Cryptography
open Finset

variable {Q R V α : Type} [Finite Q] {τ : List (Q × R)} {n : ℕ} {p : ℝ}

/-! ## What is left of the oracle -/

/-- If the values of the oracle are independent, then a trace fixes those that it lists and leaves the others alone. -/
theorem given_pi [DecidableEq Q] {ρ : Q → Law R} {O : Q → R} (hO : O ∈ (Law.pi ρ).support) (h : Agrees O τ) :
    given (Law.pi ρ) τ = (Law.pi ρ).map fun O' x => if x ∈ τ.map Prod.fst then O x else O' x := by
  have event (O' : Q → R) : Agrees O' τ ↔ ∀ x, x ∈ τ.map Prod.fst → O' x = O x := by
    rw [List.forall_mem_map]
    exact forall₂_congr fun e he => by rw [h e he]
  have pos x : 0 < (ρ x).pr fun r => x ∈ τ.map Prod.fst → r = O x :=
    Law.pr_pos_iff.2 ⟨O x, Law.mem_support_pi.1 hO x, fun _ => rfl⟩
  simp only [given, event]
  rw [Law.pi_cond (E := fun x r => x ∈ τ.map Prod.fst → r = O x) pos,
    ← Law.pi_map ρ fun x r => if x ∈ τ.map Prod.fst then O x else r]
  refine congrArg Law.pi (funext fun x => ?_)
  by_cases old : x ∈ τ.map Prod.fst
  · simp only [ite_eq_left old, Law.map_const]
    exact (Law.map_congr_support _ (f := id) fun r hr => ((Law.mem_support_cond (pos x)).1 hr).2 old).trans
      (Law.map_const _ _)
  · simp only [ite_eq_right old]
    exact Law.cond_eq_self fun _ _ h => absurd h old

theorem given_pi_fresh {ρ : Q → Law R} (h : Possible (Law.pi ρ) τ) {q : Q} (fresh : q ∉ τ.map Prod.fst) :
    (given (Law.pi ρ) τ).map (· q) = ρ q := by
  classical
  obtain ⟨O, hO, h⟩ := h
  simp only [given_pi hO h, Law.map_map, ite_eq_right fresh]
  exact Law.pi_map_apply ρ q

section
variable [Finite R] [Nonempty R]

/-- **Lazy sampling:** the answer to a new query is uniform. -/
theorem given_randomOracle_fresh (h : Possible (randomOracle Q R) τ) {q : Q} (fresh : q ∉ τ.map Prod.fst) :
    (given (randomOracle Q R) τ).map (· q) = unif R := by
  rw [randomOracle, unif_fun] at h ⊢
  exact given_pi_fresh h fresh

/-- After a run, the values that were not asked for can be drawn afresh. -/
theorem QueryAlg.ex_resample [DecidableEq Q] (A : QueryAlg Q R α) (φ : α → List (Q × R) → (Q → R) → ℝ) :
    ((randomOracle Q R).ex fun O => φ (A.run O) (A.trace O) O) = (randomOracle Q R).ex fun O =>
      (randomOracle Q R).ex fun O' => φ (A.run O) (A.trace O) fun x => if x ∈ A.asked O then O x else O' x := by
  rw [A.ex_given_trace, randomOracle, unif_fun]
  refine Law.ex_congr_support _ fun O hO => ?_
  rw [given_pi hO (A.agrees_trace O), map_fst_trace, Law.ex_map]

end

/-- The probability of prescribed values at distinct points. -/
theorem pr_randomOracle_forall_eq [Fintype R] [Nonempty R] {ι : Type} (s : Finset ι) {x : ι → Q} (hx : Set.InjOn x s)
    (y : ι → R) : ((randomOracle Q R).pr fun O => ∀ i ∈ s, O (x i) = y i) = 1 / Fintype.card R ^ s.card := by
  simpa using pr_fun_forall_eq (x := fun i : s => x i) (fun i j h => Subtype.ext (hx i.2 j.2 h)) fun i => y i

theorem Agrees.injOn_fst {Q : Type} [DecidableEq Q] [DecidableEq R] {τ : List (Q × R)} {O : Q → R} (h : Agrees O τ) :
    Set.InjOn Prod.fst (τ.toFinset : Set (Q × R)) := fun e he e' he' same =>
  Prod.ext same (by rw [← h e (by simpa using he), ← h e' (by simpa using he'), same])

/-- The probability of a consistent trace. -/
theorem pr_agrees_randomOracle [Fintype R] [Nonempty R] [DecidableEq Q] [DecidableEq R] {O : Q → R} (h : Agrees O τ) :
    (randomOracle Q R).pr (Agrees · τ) = 1 / Fintype.card R ^ τ.toFinset.card := by
  simpa only [List.mem_toFinset, Agrees] using pr_randomOracle_forall_eq τ.toFinset h.injOn_fst Prod.snd

/-! ## Preimages and collisions -/

namespace QueryAlg.AtMost
variable [Finite R] [Nonempty R] {A : QueryAlg Q R α}

/-- The adaptive union bound for a random oracle. `T` is the table of the values known before query number `i`. -/
theorem pr_bad_le_randomOracle [DecidableEq Q] [DecidableEq R] (hA : A.AtMost n) {bad : Finset (Q × R) → Prop}
    (start : ¬bad ∅) {p : ℕ → ℝ} (nonneg : ∀ i < n, 0 ≤ p i)
    (step : ∀ i < n, ∀ (T : Finset (Q × R)) q, T.card ≤ i → Set.InjOn Prod.fst (T : Set (Q × R)) → ¬bad T →
      (∀ r, (q, r) ∉ T) → ((unif R).pr fun r => bad (insert (q, r) T)) ≤ p i) :
    ((randomOracle Q R).pr fun O => bad (A.trace O).toFinset) ≤ ∑ i ∈ range n, p i := by
  refine hA.pr_bad_le_sum (bad := fun τ => bad τ.toFinset) start nonneg fun τ q hτ short good => ?_
  have table e : (τ ++ [e]).toFinset = insert e τ.toFinset := by ext; simp [or_comm]
  simp only [table]
  change ((given _ τ).map (· q)).pr (fun r => bad (insert (q, r) τ.toFinset)) ≤ _
  by_cases old : ∃ r, (q, r) ∈ τ
  · obtain ⟨r, old⟩ := old
    classical
    rw [hτ.given_map_of_mem old, Law.pr_pure, insert_eq_of_mem (List.mem_toFinset.2 old), ite_eq_right good]
    exact nonneg _ short
  · rw [given_randomOracle_fresh hτ (by simpa using old)]
    exact step _ short _ q τ.toFinset_card_le hτ.choose_spec.2.injOn_fst good (by simpa using old)

/-- If each point succeeds with probability at most `p`, then `n` queries find one with probability at most `n p`. -/
theorem pr_hit_le (hA : A.AtMost n) {E : Q → R → Prop} (nonneg : 0 ≤ p) (rare : ∀ x, (unif R).pr (E x) ≤ p) :
    ((randomOracle Q R).pr fun O => ∃ x ∈ A.asked O, E x (O x)) ≤ n * p := by
  classical
  have := hA.pr_bad_le_randomOracle (bad := fun T => ∃ e ∈ T, E e.1 e.2) (p := fun _ => p) (by simp) (fun _ _ => nonneg)
    fun _ _ T q _ _ good _ => (Law.pr_mono _ fun r h => ((exists_mem_insert ..).1 h).resolve_right good).trans (rare q)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  exact (Law.pr_mono _ fun O ⟨x, mem, h⟩ => ⟨(x, O x), List.mem_toFinset.2 (mem_trace.2 ⟨mem, rfl⟩), h⟩).trans this

/-- The same for the output, which need not have been queried. -/
theorem pr_output_hit_le {A : QueryAlg Q R Q} (hA : A.AtMost n) {E : Q → R → Prop} (nonneg : 0 ≤ p)
    (rare : ∀ x, (unif R).pr (E x) ≤ p) : ((randomOracle Q R).pr fun O => E (A.run O) (O (A.run O))) ≤ (n + 1) * p :=
  (Law.pr_mono _ fun O h => ⟨A.run O, by simp, h⟩).trans
    (((hA.bind (n := 1) atMost_query).pr_hit_le nonneg rare).trans_eq (by push_cast; rfl))

/-- **The birthday bound,** for collisions in any part `h` of the answer. -/
theorem pr_collision_le (hA : A.AtMost n) {h : Q → R → V} (nonneg : 0 ≤ p) (rare : ∀ x v, (unif R).pr (h x · = v) ≤ p) :
    ((randomOracle Q R).pr fun O => ∃ x ∈ A.asked O, ∃ y ∈ A.asked O, x ≠ y ∧ h x (O x) = h y (O y)) ≤ n.choose 2 * p := by
  classical
  have total (m : ℕ) : ∑ i ∈ range m, i * p = m.choose 2 * p := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring
  refine le_trans (Law.pr_mono _ ?_) ((hA.pr_bad_le_randomOracle
    (bad := fun T => ∃ e ∈ T, ∃ e' ∈ T, e.1 ≠ e'.1 ∧ h e.1 e.2 = h e'.1 e'.2) (p := fun i => i * p) (by simp)
    (fun _ _ => by positivity) fun i _ T q small _ good _ => ?_).trans_eq (total n))
  · exact fun O ⟨x, hx, y, hy, e⟩ => ⟨(x, O x), List.mem_toFinset.2 (mem_trace.2 ⟨hx, rfl⟩), (y, O y),
      List.mem_toFinset.2 (mem_trace.2 ⟨hy, rfl⟩), e⟩
  · refine (Law.pr_mono _ ?_).trans (((unif R).pr_exists_mem_le_card_mul T fun e _ => rare q (h e.1 e.2)).trans (by gcongr))
    rintro r ⟨e, he, e', he', ne, eq⟩
    rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 he' with rfl | he'
    exacts [absurd rfl ne, ⟨e', he', eq⟩, ⟨e, he, eq.symm⟩, absurd ⟨e, he, e', he', ne, eq⟩ good]

/-- A random oracle is collision resistant. -/
theorem pr_output_collision_le {A : QueryAlg Q R (Q × Q)} (hA : A.AtMost n) :
    ((randomOracle Q R).pr fun O => (A.run O).1 ≠ (A.run O).2 ∧ O (A.run O).1 = O (A.run O).2) ≤
      (n + 2).choose 2 / Nat.card R := by
  have check : (A.bind fun x => ask x.1 fun _ => query x.2).AtMost (n + 2) := hA.bind fun _ => by simp
  rw [div_eq_mul_one_div]
  exact (Law.pr_mono _ fun O h => ⟨(A.run O).1, by simp, (A.run O).2, by simp, h⟩).trans
    (check.pr_collision_le (h := fun _ r => r) (by positivity) fun _ v => (mass_unif' v).le)

end QueryAlg.AtMost

/-- A secret that is independent of the run is rarely among the queries. `guess x k` says that the query `x` hits the secret `k`. -/
theorem QueryAlg.AtMost.pr_guess_le {Q K : Type} {A : QueryAlg Q R α} (hA : A.AtMost n) (O : Q → R) {secret : Law K}
    {guess : Q → K → Prop} (nonneg : 0 ≤ p) (rare : ∀ x, secret.pr (guess x) ≤ p) :
    (secret.pr fun k => ∃ x ∈ A.asked O, guess x k) ≤ n * p := by
  classical
  have := secret.pr_exists_mem_le_card_mul (A.asked O).toFinset fun x _ => rare x
  simp only [List.mem_toFinset] at this
  exact this.trans (by gcongr; exact hA.card_le O)

/-- A random oracle is one-way. -/
theorem randomOracle_oneWay [Nonempty Q] [Finite R] [Nonempty R] {A : R → QueryAlg Q R Q} (hA : ∀ y, (A y).AtMost n) :
    ((unif Q).ex fun x => (randomOracle Q R).pr fun O => O ((A (O x)).run O) = O x) ≤
      (n + 1) / Nat.card Q + (n + 1) / Nat.card R := by
  classical
  -- Draw the challenge `y` apart from the oracle, and plant it at `x`.
  have plant x : ((randomOracle Q R).pr fun O => O ((A (O x)).run O) = O x) ≤ (unif R).ex fun y =>
      ((randomOracle Q R).pr fun O => x ∈ ((A y).bind .query).asked O) + (randomOracle Q R).pr fun O => O ((A y).run O) = y := by
    rw [randomOracle, unif_fun, Law.pr_pi_update _ x]
    refine (Law.ex_comm _ (unif R) _).trans_le (Law.ex_mono _ fun y => Law.pr_le_add _ fun O win => ?_)
    refine or_iff_not_imp_left.2 fun unseen => ?_
    simp only [QueryAlg.asked_bind, QueryAlg.asked_query, List.mem_append, List.mem_singleton, not_or] at unseen
    simp only [Function.update_self] at win
    rwa [QueryAlg.run_congr (O := O) fun q hq => Function.update_of_ne (fun e : q = x => unseen.1 (e ▸ hq)) _ _,
      Function.update_of_ne (Ne.symm unseen.2)] at win
  refine (Law.ex_mono _ plant).trans ((Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun y => ?_))
  rw [Law.ex_add, Law.ex_const, div_eq_mul_one_div, div_eq_mul_one_div _ (Nat.card R : ℝ)]
  refine add_le_add ((Law.ex_comm _ (randomOracle Q R) _).trans_le (Law.ex_le_const _ fun O => ?_))
    ((hA y).pr_output_hit_le (E := fun _ r => r = y) (by positivity) fun _ => (mass_unif' y).le)
  have := ((hA y).bind (n := 1) QueryAlg.atMost_query).pr_guess_le O (secret := unif Q) (guess := fun q x => x = q)
    (by positivity) fun q => (mass_unif' q).le
  rw [Nat.cast_succ] at this
  exact (Law.pr_mono _ fun x h => ⟨x, h, rfl⟩).trans this

end Cryptography
