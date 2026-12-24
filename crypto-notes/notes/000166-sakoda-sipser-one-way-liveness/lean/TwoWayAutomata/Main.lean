import TwoWayAutomata.Statements
import TwoWayAutomata.Labeling
import TwoWayAutomata.Equations
import TwoWayAutomata.Binary
import TwoWayAutomata.Savitch
import TwoWayAutomata.CountingPaths

/-!
# The theorems

The lower bound is put together from three steps.

1. A deterministic automaton is a system of equations (`Labeling.lean`).
2. A system of equations for liveness gives a linear cover (`Equations.lean`).
3. In a linear cover, the loss of an edge doubles with every seven lanes (`Doubling.lean`, and `BetterExponent.lean` for
   the sharper count).
-/

namespace TwoWayAutomata

open BoolMatrix

/-! ## The lower bound -/

/-- Theorem 1.1, for any alphabet whose letters stand for matrices. -/
theorem two_pow_le_states {α : Type} {h s : ℕ} [NeZero h] (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h))
    (four : fourLetters h ⊆ Set.range layer) (M : TwoDFA α (Fin s)) (hM : M.accepts = (guessPath layer).accepts) :
    2 ^ ((h - 2) / 7) ≤ 2 * s :=
  have solvable (w : List α) : M.equations.Solvable w ↔ (w.map layer).prod = ∅ := by
    rw [M.solvable_equations, hM, mem_accepts_guessPath, not_not]
  (M.equations.two_pow_le_finrank hh layer four solvable).trans_eq (TwoDFA.finrank_cut s)

theorem liveness_by_guessing : LivenessByGuessing := fun _ _ => Language.ext fun _ => mem_accepts_guessPath _

theorem liveness_lower_bound : LivenessLowerBound := fun h _ hh Γ four _ M hM =>
  two_pow_le_states hh Subtype.val (by simpa using four) M (hM.trans (liveness_by_guessing h Γ).symm)

theorem better_exponent : BetterExponent := fun h _ hh Γ four s M hM => by
  have bound := M.equations.rpow_le_finrank hh Subtype.val (by simpa using four) fun w => by
    rw [M.solvable_equations, hM]; exact not_not
  rw [TwoDFA.finrank_cut, Nat.cast_mul, Nat.cast_two] at bound
  rw [Real.rpow_sub_one two_ne_zero]
  linarith

/-- The four letters, numbered. -/
def fourLayers (h : ℕ) [NeZero h] : Fin 4 → BoolMatrix (Fin h) :=
  ![perm (Equiv.swap 0 1), perm (finRotate h), addEdge 0 1, breakLane 0]

theorem fourLetters_subset_range (h : ℕ) [NeZero h] : fourLetters h ⊆ Set.range (fourLayers h) := by
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The hard automaton guesses a path through the four layers. For `h < 2`, any automaton will do. -/
theorem exists_hard_nfa (h : ℕ) : ∃ N : NFA (Fin 4) (Fin h), ∀ (s : ℕ) (M : TwoDFA (Fin 4) (Fin s)),
    M.accepts = N.accepts → 2 ^ ((h - 2) / 7) ≤ 2 * s := by
  obtain small | hh := lt_or_ge h 2
  · refine ⟨guessPath fun _ => 1, fun s M _ => ?_⟩
    have := M.start.pos
    rw [Nat.sub_eq_zero_of_le small.le]
    omega
  · have : NeZero h := ⟨by omega⟩
    exact ⟨guessPath (fourLayers h), fun _ => two_pow_le_states hh _ (fourLetters_subset_range h)⟩

theorem exponential_gap : ExponentialGap := by
  refine ⟨1 / 8, by norm_num, fun h => (exists_hard_nfa h).imp fun N hard s M hM => ?_⟩
  have bound : (2 : ℝ) ^ ((h - 2) / 7) ≤ 2 * s := by exact_mod_cast hard s M hM
  have rounding : (2 : ℝ) ^ (h / 7 : ℝ) ≤ 2 ^ ((h - 2) / 7 + 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ (by norm_num)).2 ?_)
    exact_mod_cast (by omega : h ≤ ((h - 2) / 7 + 2) * 7)
  rw [pow_add] at rounding
  linarith

theorem exponential_gap_two_way : ExponentialGapTwoWay := by
  obtain ⟨c, hc, gap⟩ := exponential_gap
  refine ⟨c, hc, fun h hh => ?_⟩
  obtain ⟨N, hard⟩ := gap h
  exact ⟨.ofNFA N ⟨0, hh⟩, by rwa [TwoNFA.accepts_ofNFA]⟩

/-- Each of the four letters is written with two bits, and the automaton that guesses a path has `3 h` states. -/
theorem exists_hard_binary_nfa (n : ℕ) : ∃ N : NFA (Fin 2) (Fin n), ∀ (s : ℕ) (M : TwoDFA (Fin 2) (Fin s)),
    M.accepts = N.accepts → 2 ^ ((n / 3 - 2) / 7) ≤ 2 * s := by
  obtain small | hh := lt_or_ge (n / 3) 2
  · refine ⟨guessPath fun _ => 1, fun s M _ => ?_⟩
    have := M.start.pos
    rw [Nat.sub_eq_zero_of_le small.le]
    omega
  have : NeZero (n / 3) := ⟨by omega⟩
  let bits : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let layer := fourLayers (n / 3) ∘ bits
  have four : fourLetters (n / 3) ⊆ Set.range layer :=
    (fourLetters_subset_range _).trans (bits.surjective.range_comp _).ge
  obtain ⟨e⟩ : Nonempty (Fin (n / 3) × Option (Fin 2) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨N, hN⟩ := exists_nfa_of_embedding (readPairs (guessPath layer)) e
  refine ⟨N, fun s M hM => (M.equations.pairs.two_pow_le_finrank hh layer four fun w => ?_).trans_eq
    (TwoDFA.finrank_cut s)⟩
  rw [LinearSystem.solvable_pairs, M.solvable_equations, hM, hN, spell_mem_readPairs, mem_accepts_guessPath, not_not]

theorem exponential_gap_binary : ExponentialGapBinary := by
  refine ⟨1 / 8, by norm_num, fun n => (exists_hard_binary_nfa n).imp fun N hard s M hM => ?_⟩
  have bound : (2 : ℝ) ^ ((n / 3 - 2) / 7) ≤ 2 * s := by exact_mod_cast hard s M hM
  have rounding : (2 : ℝ) ^ (n / 21 : ℝ) ≤ 2 ^ ((n / 3 - 2) / 7 + 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ (by norm_num)).2 ?_)
    exact_mod_cast (by omega : n ≤ ((n / 3 - 2) / 7 + 2) * 21)
  rw [pow_add] at rounding
  linarith

/-- The subset construction. -/
theorem exponential_suffices : ExponentialSuffices := fun _ h N => by
  rw [← N.toDFA_correct, ← TwoDFA.accepts_ofDFA]
  exact TwoDFA.exists_numbered _ (by simp)

/-- An exponential overtakes every polynomial. -/
theorem exists_lt_exponential (p : Polynomial ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ h : ℕ, 1 ≤ h ∧ (p.eval h : ℕ) < c * 2 ^ (h / 7 : ℝ) := by
  have base : (1 : ℝ) < 2 ^ (7⁻¹ : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
  have slower : (fun h => ((p.eval h : ℕ) : ℝ)) =o[.atTop] fun h => ((2 : ℝ) ^ (7⁻¹ : ℝ)) ^ h := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using hp.add hq
    | monomial n a => simpa using (isLittleO_pow_const_const_pow_of_one_lt n base).const_mul_left (a : ℝ)
  obtain ⟨h, hh, small⟩ :=
    ((Filter.eventually_ge_atTop 1).and (slower.tendsto_div_nhds_zero.eventually_lt_const hc)).exists
  rw [div_lt_iff₀ (by positivity), ← Real.rpow_mul_natCast zero_le_two, inv_mul_eq_div] at small
  exact ⟨h, hh, small⟩

theorem sakoda_sipser : SakodaSipser := by
  rintro ⟨p, simulate⟩
  obtain ⟨c, hc, gap⟩ := exponential_gap
  obtain ⟨h, -, small⟩ := exists_lt_exponential p hc
  obtain ⟨N, hard⟩ := gap h
  obtain ⟨s, hs, M, hM⟩ := simulate h N
  exact small.not_ge ((hard s M hM).trans (Nat.cast_le.2 hs))

theorem sakoda_sipser_two_way : SakodaSipserTwoWay := by
  rintro ⟨p, simulate⟩
  obtain ⟨c, hc, gap⟩ := exponential_gap_two_way
  obtain ⟨h, hh, small⟩ := exists_lt_exponential p hc
  obtain ⟨N, hard⟩ := gap h hh
  obtain ⟨s, hs, M, hM⟩ := simulate h N
  exact small.not_ge ((hard s M hM).trans (Nat.cast_le.2 hs))

/-! ## The method -/

theorem determinism_gives_equations : DeterminismGivesEquations := fun _ s M =>
  (M.equations.exists_coordinates (TwoDFA.finrank_cut s)).imp fun _ same w => (same w).trans (M.solvable_equations w)

theorem equations_lower_bound : EquationsLowerBound := fun _ _ hh _ four _ S hS =>
  (S.two_pow_le_finrank hh Subtype.val (by simpa using four) fun w => (hS w).trans not_not).trans_eq
    (Module.finrank_fin_fun _)

/-! ## The limits of the method -/

theorem short_words_automaton : ShortWordsAutomaton := by
  refine ⟨9, fun h hh n hn Γ => ?_⟩
  have : NeZero h := ⟨by omega⟩
  have := Nat.log_pos one_lt_two hn
  obtain ⟨s, hs, M, hM⟩ := exists_automaton_for_short_words (α := Γ) Subtype.val (by simpa using hh)
    (Nat.le_add_left 1 (Nat.log 2 n))
  rw [Fintype.card_fin] at hs
  exact ⟨s, hs.trans (Nat.pow_le_pow_right (by omega) (by omega)), M, fun w short =>
    hM w (short.trans (Nat.lt_pow_succ_log_self one_lt_two n).le)⟩

theorem rational_equations : RationalEquations := fun _ _ =>
  ⟨.ofMatrices 1 (unweighted Subtype.val), fun w =>
    (LinearSystem.solvable_ofMatrices _ _ w).trans ((after_unweighted_eq_zero _ w).trans not_not.symm)⟩

theorem short_words_matrices : ShortWordsMatrices := by
  intro h _ n hn d
  have : NeZero n := ⟨by omega⟩
  let _ := Fintype.ofFinite (fourLetters h)
  have four : Fintype.card (fourLetters h) ≤ 2 ^ 2 := by
    simpa using (Nat.card_mono (Set.toFinite _) (fourLetters_subset_range h)).trans (Finite.card_range_le _)
  obtain ⟨ξ, T, hT⟩ := exists_matrices_for_short_words Subtype.val one_le_two four n (d := d) (by rw [Fintype.card_fin])
  exact ⟨ξ, T, fun w short => (hT w short).not.symm⟩

theorem short_words_equations : ShortWordsEquations := by
  refine ⟨3, fun h hh n hn Γ => ?_⟩
  have : NeZero h := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let _ := Fintype.ofFinite Γ
  have letters : Fintype.card Γ ≤ 2 ^ (h * h) := by simpa using set_fintype_card_le_univ Γ
  have hb : 1 ≤ h * h := Nat.mul_pos hh hh
  obtain ⟨ξ, T, hT⟩ := exists_matrices_for_short_words Subtype.val hb letters n rfl
  refine ⟨_, ?_, .ofMatrices ξ T, fun w short =>
    (LinearSystem.solvable_ofMatrices ξ T w).trans ((hT w short).trans not_not.symm)⟩
  have : h * h ≤ h * h * n := Nat.le_mul_of_pos_right _ hn
  calc _ = h * n * ((h * h + 1) * n + h * h) := by rw [Fintype.card_fin]
    _ ≤ h * n * ((h * h + h * h) * n + h * h * n) := by gcongr h * n * ((h * h + ?_) * n + ?_)
    _ = 3 * h ^ 3 * n ^ 2 := by ring

end TwoWayAutomata
