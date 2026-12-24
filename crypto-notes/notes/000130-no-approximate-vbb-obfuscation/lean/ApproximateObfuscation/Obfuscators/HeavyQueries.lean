import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Learning the queries that matter

This is the argument of Canetti, Kalai and Paneth. An obfuscator asks a random oracle a few queries and outputs a program that
uses the same oracle. We run the program on `N` random inputs, keep the answers that it receives, and answer all other queries
at random. On a new input, this makes a difference only if the program asks one of the obfuscator's queries that it did not ask
in the `N` earlier runs. For each of these queries, that has probability at most `1 / N`.
-/

noncomputable section

namespace ApproximateObfuscation

open Cryptography
open scoped Classical

variable {Q R P X Y : Type}

/-- An event is unlikely to happen for the first time after `N` independent trials. -/
theorem pr_first_time_le [Finite X] [Nonempty X] (E : X → Prop) {N : ℕ} (pos : 0 < N) :
    ((unif ((Fin N → X) × X)).pr fun s => (∀ t, ¬E (s.1 t)) ∧ E s.2) ≤ 1 / N := by
  rw [← unif_prod_unif, Law.pr_prod_and _ _ (fun s : Fin N → X => ∀ t, ¬E (s t)) E, pr_unif_forall fun x => ¬E x, Law.pr_not,
    Fintype.card_fin, le_div_iff₀ (by positivity)]
  have nonneg := (unif X).pr_nonneg E
  have le_one := sub_nonneg.2 ((unif X).pr_le_one E)
  generalize (unif X).pr E = p at nonneg le_one
  have : (1 - p) ^ N * (1 + N * p) ≤ 1 := by
    grw [one_add_mul_le_pow (by linarith) N, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith [sq_nonneg p])
  linarith [pow_nonneg le_one N]

variable [Finite Q] [Finite R] [Nonempty R]

/-- A random oracle may be drawn afresh outside a set that is determined by the answers inside it. -/
theorem pr_piecewise (S : (Q → R) → Set Q) [∀ O q, Decidable (q ∈ S O)]
    (determined : ∀ O O', (S O).EqOn O' O → S O' = S O) (E : (Q → R) → Prop) :
    ((unif (Q → R)).ex fun O => (unif (Q → R)).pr fun O' => E ((S O).piecewise O O')) = (unif (Q → R)).pr E := by
  let swap (p : (Q → R) × (Q → R)) := ((S p.1).piecewise p.1 p.2, (S p.1).piecewise p.2 p.1)
  have twice : Function.Involutive swap := fun p => by
    have same := determined p.1 _ ((S p.1).piecewise_eqOn p.1 p.2)
    ext q <;> by_cases h : q ∈ S p.1 <;> simp [swap, same, h]
  exact (pr_unif_prod _).symm.trans ((pr_unif_comp (law_bijective twice.bijective) fun p => E p.1).trans (pr_unif_fst E))

/-- **Forgetting all but the learned answers adds at most `m / N` to the error.** The obfuscator `B` makes `m` queries and outputs
a program `p`. With the oracle `O` and the input `x`, this asks the queries `asks p O x` and returns `run p O x`. -/
theorem error_learned_le [Finite X] [Nonempty X] {B : QueryAlg Q R P} {m N : ℕ} (few : B.AtMost m) (pos : 0 < N)
    (run : P → (Q → R) → X → Y) (asks : P → (Q → R) → X → Set Q)
    (same : ∀ p O O' x, (∀ q ∈ asks p O x, O' q = O q) → run p O' x = run p O x ∧ asks p O' x = asks p O x) (f : X → Y) :
    ((unif (Q → R)).ex fun O => (unif (Fin N → X)).ex fun samples => (unif X).ex fun x => (unif (Q → R)).pr fun O' =>
        run (B.run O) ((⋃ t, asks (B.run O) O (samples t)).piecewise O O') x ≠ f x) ≤
      ((unif (Q → R)).ex fun O => (unif X).pr fun x => run (B.run O) O x ≠ f x) + m / N := by
  let seen (samples : Fin N → X) (O : Q → R) : Set Q := {q | q ∈ B.asked O} ∪ ⋃ t, asks (B.run O) O (samples t)
  let Missed (O : Q → R) (s : (Fin N → X) × X) : Prop :=
    ∃ q ∈ (B.asked O).toFinset, (∀ t, q ∉ asks (B.run O) O (s.1 t)) ∧ q ∈ asks (B.run O) O s.2
  have rare (O) : (unif _).pr (Missed O) ≤ m / N := by
    refine (Law.pr_exists_mem_le_card_mul _ _ fun q _ => pr_first_time_le (q ∈ asks (B.run O) O ·) pos).trans ?_
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast few.card_le O) N.cast_nonneg
  have replay (samples O O') (agree : ∀ q ∈ seen samples O, O' q = O q) : B.asked O' = B.asked O ∧ B.run O' = B.run O ∧
      ∀ t, asks (B.run O) O' (samples t) = asks (B.run O) O (samples t) :=
    ⟨B.asked_congr fun q h => agree q (.inl h), B.run_congr fun q h => agree q (.inl h),
      fun t => (same (B.run O) O O' (samples t) fun q h => agree q (.inr (Set.mem_iUnion_of_mem t h))).2⟩
  -- If the obfuscator's answers are kept too, the oracle is as good as the true one. They matter only if one was missed.
  have compare (samples : Fin N → X) (x : X) : ((unif (Q → R)).ex fun O => (unif (Q → R)).pr fun O' =>
      run (B.run O) ((⋃ t, asks (B.run O) O (samples t)).piecewise O O') x ≠ f x) ≤
        (unif (Q → R)).pr fun O => run (B.run O) O x ≠ f x ∨ Missed O (samples, x) := by
    refine le_trans (Law.ex_mono _ fun O => Law.pr_mono _ fun O' wrong => ?_)
      (pr_piecewise (seen samples) (fun O O' agree => ?_) _).le
    · obtain ⟨asked, program, runs⟩ := replay samples O ((seen samples O).piecewise O O') fun q h => ite_eq_left h
      simp only [Missed, asked, program, runs, List.mem_toFinset]
      by_contra! h
      refine wrong ((same _ _ _ x fun q mem => if_congr ⟨.inr, ?_⟩ rfl rfl).1.trans h.1)
      exact fun old => old.elim (fun old => Set.mem_iUnion.2 (not_forall_not.1 fun new => h.2 q old new mem)) id
    · obtain ⟨asked, program, runs⟩ := replay samples O O' agree
      simp only [seen, asked, program, runs]
  calc _ = (unif ((Fin N → X) × X)).ex fun s => (unif (Q → R)).ex fun O => (unif (Q → R)).pr fun O' =>
          run (B.run O) ((⋃ t, asks (B.run O) O (s.1 t)).piecewise O O') s.2 ≠ f s.2 := by
        rw [(unif ((Fin N → X) × X)).ex_comm]
        simp only [ex_unif_pair]
    _ ≤ (unif ((Fin N → X) × X)).ex fun s => (unif (Q → R)).pr fun O => run (B.run O) O s.2 ≠ f s.2 ∨ Missed O s :=
        Law.ex_mono _ fun s => compare s.1 s.2
    _ = (unif (Q → R)).ex fun O => (unif ((Fin N → X) × X)).pr fun s => run (B.run O) O s.2 ≠ f s.2 ∨ Missed O s :=
        Law.ex_comm ..
    _ ≤ (unif (Q → R)).ex fun O => ((unif X).pr fun x => run (B.run O) O x ≠ f x) + m / N := Law.ex_mono _ fun O =>
        (Law.pr_or_le ..).trans (add_le_add (pr_unif_snd fun x => run (B.run O) O x ≠ f x).le (rare O))
    _ = _ := by rw [Law.ex_add, Law.ex_const]

end ApproximateObfuscation
