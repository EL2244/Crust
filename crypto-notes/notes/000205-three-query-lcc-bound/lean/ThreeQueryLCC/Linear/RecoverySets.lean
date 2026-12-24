import ThreeQueryLCC.Definitions
import Shared.Cryptography.Ideal.Basic
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Uniform

/-!
# A linear code is corrected by linear combinations (Lemma 6.1)

Suppose that every small set of positions that determines position `i` meets a small set `T`. An adversary sets the
positions in `T` to zero. For each small set `Q` of the remaining positions there is a codeword that is zero on `Q` and
one at `i`, and the adversary sends a random combination of these codewords. Whichever `Q` the corrector reads, it
learns nothing about the coefficient that belongs to `Q`, so it can only guess.
-/

namespace ThreeQueryLCC

open Finset Function Submodule
open Cryptography (QueryAlg)

variable {F ι : Type} [Field F] [Fintype ι]

/-- Against every random pair of a codeword and a nearby word, some deterministic algorithm corrects position `i` with
probability at least `1 - ε`. This is all that the bounds on linear codes use of a corrector. -/
def IsCorrectableOnAverage {A : Type} [DecidableEq A] (q : ℕ) (ρ ε : ℝ) (C : Set (ι → A)) : Prop :=
  ∀ i, ∀ μ : Law ((ι → A) × (ι → A)), (∀ p ∈ μ.support, p.1 ∈ C ∧ hammingDist p.1 p.2 ≤ ρ * Fintype.card ι) →
    ∃ T : QueryAlg ι A A, T.AtMost q ∧ 1 - ε ≤ μ.pr fun p => T.run p.2 = p.1 i

/-- Fix the best coins of the corrector. -/
theorem IsLCC.onAverage {A : Type} [DecidableEq A] {q : ℕ} {ρ ε : ℝ} {C : Set (ι → A)} (h : IsLCC q ρ ε C) :
    IsCorrectableOnAverage q ρ ε C := fun i μ hμ => by
  obtain ⟨corrector, queries, correct⟩ := h i
  obtain ⟨T, hT, best⟩ := corrector.exists_mem_ex_le fun T => μ.pr fun p => T.run p.2 = p.1 i
  have average := μ.const_le_ex_support fun p hp => correct _ (hμ p hp).1 _ (hμ p hp).2
  exact ⟨T, queries T hT, average.trans ((Law.ex_comm _ _ _).trans_le best)⟩

namespace Linear

/-- The columns of a generator matrix: the codeword of the message `w` has the symbol `v j ⬝ᵥ w` at position `j`. -/
theorem exists_columns (C : LinearCode F ι) :
    ∃ v : ι → Fin C.dim → F, span F (Set.range v) = ⊤ ∧ ∀ x, x ∈ C ↔ ∃ w, (fun j => v j ⬝ᵥ w) = x := by
  obtain ⟨b, independent, spans⟩ := C.exists_linearIndependent_span_eq (d := C.dim) rfl
  have encode (w : Fin C.dim → F) : ∑ k, w k • b k = fun j => (fun k => b k j) ⬝ᵥ w := by
    ext j
    simp [dotProduct, mul_comm]
  exact ⟨fun j k => b k j, span_flip_eq_top_iff_linearIndependent.2 independent, fun x => by
    simp only [← encode, ← mem_span_range_iff_exists_fun, spans]⟩

/-- Either position `i` is a linear combination of the positions in `Q`, or some codeword is one at `i` and zero on
`Q`. -/
theorem combination_or_hidden (C : LinearCode F ι) (i : ι) (Q : Finset ι) :
    (∃ c : ι → F, ∀ x ∈ C, x i = ∑ j ∈ Q, c j * x j) ∨ ∃ x ∈ C, x i = 1 ∧ ∀ j ∈ Q, x j = 0 := by
  obtain ⟨v, -, mem⟩ := exists_columns C
  by_cases h : v i ∈ span F (v '' Q)
  · obtain ⟨c, hc⟩ := (mem_span_image_finset_iff_exists_fun' F).1 h
    refine .inl ⟨c, fun x hx => ?_⟩
    obtain ⟨w, rfl⟩ := (mem x).1 hx
    simp [← hc, sum_dotProduct]
  · obtain ⟨w, hw, one⟩ := exists_mem_perp_dotProduct_eq_one h
    exact .inr ⟨_, (mem _).2 ⟨w, rfl⟩, one, fun j hj => mem_perp_span.1 hw _ ⟨j, hj, rfl⟩⟩

/-- Draw independent values `t k`. Suppose that some coordinate `hidden t` can be changed without changing which
coordinate it is, and that the event `E` allows only one value there. Then `E` is no likelier than a guess. -/
theorem pr_le_of_hidden {κ α : Type} [Fintype κ] [DecidableEq κ] {μ : Law α} {p : ℝ} (hμ : ∀ a, μ.mass a ≤ p)
    (hidden : (κ → α) → κ) {E : (κ → α) → Prop} (stable : ∀ t a, hidden (update t (hidden t) a) = hidden t)
    (unique : ∀ t a, E t → E (update t (hidden t) a) → a = t (hidden t)) : (μ.iid κ).pr E ≤ p := by
  have resample (k : κ) (t : κ → α) :
      (μ.pr fun a => hidden (update t k a) = k ∧ E (update t k a)) ≤ p * μ.pr fun a => hidden (update t k a) = k := by
    by_cases h : ∃ a, hidden (update t k a) = k ∧ E (update t k a)
    · obtain ⟨a₀, hk, hE⟩ := h
      rw [μ.pr_eq_one (E := fun a => hidden (update t k a) = k) fun a => by simpa [hk] using stable (update t k a₀) a,
        mul_one]
      refine (μ.pr_mono fun a ha => ?_).trans (hμ a₀)
      simpa [hk, ha.2] using unique (update t k a₀) a hE
    · rw [μ.pr_eq_zero (not_exists.1 h)]
      exact mul_nonneg ((μ.mass_nonneg _).trans (hμ μ.nonempty.some)) (μ.pr_nonneg _)
  calc (μ.iid κ).pr E = ∑ k, (μ.iid κ).pr fun t => hidden t = k ∧ E t := Law.pr_eq_sum_fiber _ _ _
    _ ≤ ∑ k, p * (μ.iid κ).pr (hidden · = k) := sum_le_sum fun k _ => by
      rw [Law.pr_pi_update _ k, Law.pr_pi_update _ k (hidden · = k), ← Law.ex_const_mul]
      exact Law.ex_mono _ (resample k)
    _ = p := by simp only [← mul_sum, ← Law.mass_map, Law.sum_mass, mul_one]

/-- To beat guessing is to beat the best guess of some random symbol. -/
theorem exists_unguessable {ε : ℝ} (h : BeatsGuessing F ε) : ∃ μ : Law F, ∃ p < 1 - ε, ∀ a, μ.mass a ≤ p := by
  classical
  cases finite_or_infinite F
  · exact ⟨unif F, _, h, fun a => (mass_unif' a).le⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 1 - ε from lt_of_le_of_lt (by positivity) h)
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq F (n + 1)
    refine ⟨unifOn A (card_pos.1 (by omega)), _, hn, fun a => ?_⟩
    rw [mass_unifOn, hA]
    split_ifs
    · simp
    · positivity

/-- A set `T` that leaves no small set of positions from which to compute position `i` is too large to corrupt. -/
theorem lt_card_of_hidden [DecidableEq F] {q : ℕ} {ρ ε : ℝ} {C : LinearCode F ι}
    (h : IsCorrectableOnAverage q ρ ε (C : Set (ι → F))) (hε : BeatsGuessing F ε) {i : ι} {T : Finset ι}
    (hT : ∀ Q, ∃ x ∈ C, #Q ≤ q → Disjoint Q T → x i = 1 ∧ ∀ j ∈ Q, x j = 0) : ρ * Fintype.card ι < #T := by
  classical
  by_contra! small
  choose c mem hc using hT
  obtain ⟨μ, p, hp, hμ⟩ := exists_unguessable hε
  let x (t : Finset ι → F) : ι → F := ∑ Q, t Q • c Q
  let y (t : Finset ι → F) (j : ι) : F := if j ∈ T then 0 else x t j
  have x_update (t Q a j) : x (update t Q a) j = x t j + (a - t Q) * c Q j := by
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single Q (fun R _ hR => by simp [hR]) (by simp)]
    simp [sub_mul]
  obtain ⟨D, queries, succeeds⟩ := h i ((μ.iid _).map fun t => (x t, y t)) fun _ hp => by
    obtain ⟨t, -, rfl⟩ := Law.mem_support_map.1 hp
    exact ⟨C.sum_mem fun Q _ => C.smul_mem _ (mem Q),
      (Nat.cast_le.2 (hammingDist_le_card fun j hj => (ite_eq_right hj).symm)).trans small⟩
  let Q (t) := (D.asked (y t)).toFinset \ T
  have hQ (t) := hc (Q t) ((card_le_card sdiff_subset).trans (queries.card_le _)) sdiff_disjoint
  have same (t a) : ∀ j ∈ D.asked (y t), y (update t (Q t) a) j = y t j := fun j hj => by
    by_cases hjT : j ∈ T
    · simp only [y, ite_eq_left hjT]
    · simp only [y, x_update, (hQ t).2 j (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hjT⟩), mul_zero, add_zero]
  have guesses : ((μ.iid _).pr fun t => D.run (y t) = x t i) ≤ p := by
    refine pr_le_of_hidden hμ Q (fun t a => congrArg (·.toFinset \ T) (QueryAlg.asked_congr (same t a)))
      fun t a old new => ?_
    rw [QueryAlg.run_congr (same t a), old, x_update, (hQ t).1] at new
    linear_combination -new
  exact hp.not_ge (succeeds.trans guesses)

end Linear

/-- **Lemma 6.1.** In a linear code, a position that is not always zero is a linear combination of the positions in each
of more than `ρ n / q` disjoint sets of size at most `q`. -/
theorem IsCorrectableOnAverage.exists_recovery_sets [DecidableEq F] {q : ℕ} {ρ ε : ℝ} {C : LinearCode F ι}
    (h : IsCorrectableOnAverage q ρ ε (C : Set (ι → F))) (hε : BeatsGuessing F ε) {i : ι} (hi : ∃ x ∈ C, x i ≠ 0) :
    ∃ M : Finset (Finset ι), ρ * Fintype.card ι < q * M.card ∧ (∀ Q ∈ M, ∀ Q' ∈ M, Q ≠ Q' → Disjoint Q Q') ∧
      ∀ Q ∈ M, Q.card ≤ q ∧ ∃ c : ι → F, ∀ x ∈ C, x i = ∑ j ∈ Q, c j * x j := by
  classical
  -- Take a largest family of disjoint sets of this kind. No further set avoids its union.
  obtain ⟨M, ⟨disjoint, recovers⟩, largest⟩ := Set.exists_max_image
    {M : Finset (Finset ι) | (∀ Q ∈ M, ∀ Q' ∈ M, Q ≠ Q' → Disjoint Q Q') ∧
      ∀ Q ∈ M, Q.card ≤ q ∧ ∃ c : ι → F, ∀ x ∈ C, x i = ∑ j ∈ Q, c j * x j} Finset.card (Set.toFinite _) ⟨∅, by simp⟩
  have union : #(M.biUnion id) ≤ q * #M :=
    (card_biUnion_le_card_mul _ _ _ fun Q hQ => (recovers Q hQ).1).trans_eq (mul_comm _ _)
  refine ⟨M, (Linear.lt_card_of_hidden h hε (i := i) (T := M.biUnion id) fun Q => ?_).trans_le (mod_cast union),
    disjoint, recovers⟩
  obtain ⟨c, hc⟩ | ⟨x, hx, hidden⟩ := Linear.combination_or_hidden C i Q
  · refine ⟨0, C.zero_mem, fun size avoids => False.elim ?_⟩
    replace avoids (R) (hR : R ∈ M) : Disjoint Q R := avoids.mono_right (subset_biUnion_of_mem id hR)
    have new : Q ∉ M := fun hQ => by
      obtain ⟨x, hx, ne⟩ := hi
      simp [hc x hx, show Q = ∅ from disjoint_self.1 (avoids Q hQ)] at ne
    have := largest (insert Q M) ⟨by grind [Disjoint.symm], (forall_mem_insert _ _ _).2 ⟨⟨size, c, hc⟩, recovers⟩⟩
    simp [new] at this
  · exact ⟨x, hx, fun _ _ => hidden⟩

theorem IsLCC.exists_recovery_sets [DecidableEq F] {q : ℕ} {ρ ε : ℝ} {C : LinearCode F ι}
    (h : IsLCC q ρ ε (C : Set (ι → F))) (hε : BeatsGuessing F ε) {i : ι} (hi : ∃ x ∈ C, x i ≠ 0) :
    ∃ M : Finset (Finset ι), ρ * Fintype.card ι < q * M.card ∧ (∀ Q ∈ M, ∀ Q' ∈ M, Q ≠ Q' → Disjoint Q Q') ∧
      ∀ Q ∈ M, Q.card ≤ q ∧ ∃ c : ι → F, ∀ x ∈ C, x i = ∑ j ∈ Q, c j * x j :=
  h.onAverage.exists_recovery_sets hε hi

end ThreeQueryLCC
