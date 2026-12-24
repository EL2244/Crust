import RefutingSat.Dense.Locks.Circuits
import RefutingSat.Dense.Votes
import RefutingSat.Dense.Walks
import RefutingSat.Hints.Finding

/-!
# Locks for a solution that we do not know (for Lemma 10.14)

Walks are reliable for nearly all variables, votes extend this to all variables, and the two together give locks.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Filter

/-- Given reliable walks, random ballots give locks for a good assignment with probability one half. -/
theorem locks_of_reliable_walks (s : ℕ) [DecidableEq (Leaves (s + 1))] : ∃ C : ℕ, ∀ᶠ Λ : ℕ in atTop,
    ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {walk} {t : ℕ}, H.Quasirandom Λ →
      H.HasReliableWalks Λ walk → Fintype.card V ≤ Λ ^ s → C * t ≤ Λ →
      1 / 2 ≤ (Law.pi (H.ballot (s + 1))).pr fun β =>
        ∃ z, H.error z ≤ 1 / 8 ∧ AreLocks (fun p => lock t walk (β p)) unlock z (C / 2 ^ t) := by
  obtain ⟨K, one_le, force⟩ := ballots_force (s + 1)
  obtain ⟨C, large⟩ := exists_nat_gt (max (32 * Fintype.card (Leaves (s + 1) → Option F2))
    (16 * Fintype.card (Leaves (s + 1)) * (1 + K)) : ℝ)
  obtain ⟨guesses, leaves⟩ := max_lt_iff.1 large
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈48 * K⌉₊] with Λ above V I _ _ _ H walk t tests ⟨x, solves, reliable⟩ few short
  replace above : 48 * K ≤ Λ := Nat.ceil_le.1 above
  have pos : (0 : ℝ) < Λ := by linarith
  have tolerant : tolerance Λ ≤ 1 / Λ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have θ_pos : (0 : ℝ) < 1 / Λ ^ 2 := by positivity
  have small : K * (1 / Λ ^ 2) ≤ 1 / 48 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  refine (force ⟨tests, θ_pos, by nlinarith, tolerant, solves, reliable⟩ ?_).trans (Law.pr_mono _ ?_)
  · calc _ ≤ ((Λ : ℝ) ^ s) ^ 2 * (K * (1 / Λ ^ 2) ^ (s + 1)) := by gcongr; exact_mod_cast few
      _ = K * (1 / Λ ^ 2) := by rw [one_div_pow]; field_simp; ring
      _ ≤ 1 := by linarith
  rintro β ⟨z, forces, near⟩
  refine ⟨z, by nlinarith [tests.error_le_of_near x z], fun p m => (lock_opens (forces p) ?_ m).trans ?_,
    fun p b m ne => (lock_hides (forces p) (by exact_mod_cast (by linarith : (8 : ℝ) ≤ Λ)) ne m).mono (by gcongr)⟩
  · have slots : (Fintype.card (I ⊕ I) : ℝ) ≤ Λ := Nat.cast_le.2 (by simpa [two_mul] using tests.few_slots)
    calc _ ≤ Fintype.card (Leaves (s + 1)) * (2 * t) * (1 / Λ + Λ * (K * (1 / Λ ^ 2)) : ℝ) := by gcongr
      _ = 16 * Fintype.card (Leaves (s + 1)) * (1 + K) * t / (8 * Λ) := by field_simp; ring
      _ ≤ C * t / (8 * Λ) := by gcongr
      _ ≤ Λ / (8 * Λ) := by gcongr; exact_mod_cast short
      _ = _ := by field_simp
  · gcongr ?_ / _
    linarith [(Fintype.card (Leaves (s + 1) → Option F2)).cast_nonneg (α := ℝ)]

/-- **Locks from a system.** One can choose at random small circuits that make locks. For each solvable system, with
noticeable probability, their key is an assignment that satisfies seven eighths of the equations. -/
theorem exists_locks (s d : ℕ) : ∃ C d' : ℕ, ∀ᶠ Λ : ℕ in atTop,
    ∀ {X I : Type} [Bits X] [Fintype I] {n N : ℕ} [NeZero n] {H : X → System (Fin n) I}, Explicit N d H → Λ ≤ N →
      n ≤ Λ ^ s → ∀ t, C * t ≤ Λ →
      ∃ (Text : Type) (_ : Bits Text) (unlock : Text × Str n → F2) (locks : Law (X → Fin n → F2 → F2 → Law Text)),
        Cheap N d' unlock ∧ (∀ lock ∈ locks.support, ∀ p b m, Sampled (Bitwise N d') (lock · p b m)) ∧
        ∀ Φ, (H Φ).Solvable Λ → 1 / Λ ^ 2 / 2 ≤
          locks.pr fun lock => ∃ z, (H Φ).error z ≤ 1 / 8 ∧ AreLocks (lock Φ) unlock z (C / 2 ^ t) := by
  classical
  obtain ⟨C, votes⟩ := locks_of_reliable_walks s
  obtain ⟨e, walks⟩ := exists_walks d
  refine ⟨C + 32 + 2 * Fintype.card (Leaves (s + 1)), d + 5 * (s + 1) + e + 12 + 5, ?_⟩
  filter_upwards [votes, walks, eventually_ge_atTop (Fintype.card (Leaves (s + 1) → Option F2))]
    with Λ votes walks guesses X I _ _ n N _ H explicit le few t short
  obtain ⟨walks, sampled, reliable⟩ := walks H explicit le
  obtain ⟨ballots, easy, draws⟩ := Sampled.pi (sampled_ballot explicit.equation (s + 1))
  have few_walks : Fintype.card (Leaves (s + 1)) * (2 * t) ≤ N := by nlinarith [Nat.zero_le (C * t)]
  have few_copies : 32 * t ≤ N := (Nat.mul_le_mul_right t (by omega)).trans (short.trans le)
  refine ⟨Locked (Fin n) I (Leaves (s + 1)) t, inferInstance, unlock,
    walks.bind fun walk => ballots.map fun β Φ p => lock t (walk Φ) (β Φ p), ?_, fun _ mem p b m => ?_,
    fun Φ solvable => ?_⟩
  · have := explicit.few_slots
    have := explicit.few_variables
    exact (easy_unlock (N := N + N) (by omega) (by omega) (by omega) (by rw [Fintype.card_sum]; omega)
      (by omega)).hasCirc.mono ((budget_le_budget (e := 1) (add_le_budget (le_budget (N.le_add_right 2))
        (le_budget (by omega))) _).trans (budget_mono le_rfl (by omega)))
  · obtain ⟨walk, hw, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨β, hβ, rfl⟩ := Law.mem_support_map.1 mem
    exact sampled_lock (fun p => (sampled walk hw p).mono fun _ h => h.bitwise.mono) (easy β hβ p).mono few_walks b m
  · refine (div_le_div_of_nonneg_right (reliable Φ solvable) two_pos.le).trans ?_
    rw [Law.pr_eq, ← Law.ex_div_const, Law.pr_bind]
    refine walks.ex_mono fun walk => ?_
    split_ifs with good
    · have often := votes solvable.1 good (by simpa using few) ((Nat.mul_le_mul_right t (by omega)).trans short)
      rw [show Law.pi _ = _ from draws Φ] at often
      exact often.trans (ballots.pr_mono fun β ⟨z, solves, locks⟩ => ⟨z, solves, locks.mono (by gcongr; omega)⟩)
    · simpa using Law.pr_nonneg ..

end RefutingSat.Dense
