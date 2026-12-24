import BraidConjugacy.LowerBound.LongConjugators
import BraidConjugacy.Length.Landau

/-!
# Checks on the definitions

Both answers occur, the answer is not decided by exponent sums and permutations alone, and extended words and
straight-line programs compress as much as they should and no more. The shortest conjugator and the largest order take
the expected values, and so do the notions in which the main idea of the proof is stated.
-/

noncomputable section

namespace BraidConjugacy.Examples

/-- The two generators on three strands. -/
def a : BraidWord 3 := [(0, true)]

@[inherit_doc a] def b : BraidWord 3 := [(1, true)]

/-- By the braid relation, `σ₀ σ₁` conjugates `σ₀` to `σ₁`. -/
theorem generators_are_conjugate : IsConjugator (BraidWord.value (a ++ b)) [(a, b)] :=
  isConjugator_iff.2 (by simpa [a, b, BraidWord.letters, braid_cons, mul_assoc] using σ_braid 0)

/-- A generator is not conjugate to its inverse. -/
theorem not_conjugate_to_inverse (φ : BraidGroup 3) : ¬ IsConjugator φ [(a, [(0, false)])] := fun h => by
  obtain ⟨φ, rfl⟩ := BraidWord.value_surjective φ
  have := congrArg exponentSum (isConjugator_iff.1 h _ (List.mem_singleton_self _))
  rw [exponentSum_mul, exponentSum_mul, add_comm, add_left_inj, exponentSum_braid, exponentSum_braid] at this
  exact absurd this (by decide)

/-- The pairs `(σ₀², σ₀²)` and `(σ₀², σ₁²)` are conjugate member by member, with equal exponent sums and trivial
permutations, but not simultaneously. -/
theorem not_simultaneously_conjugate (φ : BraidGroup 3) :
    ¬ IsConjugator φ [(a ++ a, a ++ a), (a ++ a, b ++ b)] := fun h => by
  obtain ⟨φ, rfl⟩ := BraidWord.value_surjective φ
  have h := isConjugator_iff.1 h
  have : σ 0 * σ 0 = σ 1 * σ 1 := by
    simpa [a, b, BraidWord.letters, braid_cons] using
      mul_right_cancel ((h (a ++ a, a ++ a) (by simp)).symm.trans (h (a ++ a, b ++ b) (by simp)))
  have := congrArg (fun β : Braid => (β • (.of 2 : F)).toWord) this
  simp [mul_smul, σ_smul_of] at this
  exact absurd this (by decide)

/-- The full twist on three strands is `(σ₀ σ₁)³`, and a thousand of them make an extended word of size 11. -/
theorem thousand_twists : ExtendedWord.value [.twists 0 2 1000] = (BraidWord.value (a ++ b) ^ 3) ^ (1000 : ℤ) ∧
    ExtendedWord.size (n := 3) [.twists 0 2 1000] = 11 := by
  have : Nat.size 1000 = 10 := le_antisymm (Nat.size_le.2 (by decide)) (Nat.lt_size.2 (by decide))
  exact ⟨(mul_one _).trans (congrArg (· ^ (1000 : ℤ)) (show twist 0 2 = BraidWord.value (a ++ b) ^ 3 by
    simp [twist, a, b, BraidWord.value, FreeGroup.evalWord])), by simp [ExtendedWord.size, this]⟩

/-- The full twist on the last two of three strands is `σ₁²`. -/
theorem twist_last_two : twist (n := 3) 1 2 = BraidWord.value (b ++ b) := by
  simp [twist, b, BraidWord.value, FreeGroup.evalWord, pow_two]

variable {α : Type}

theorem words_concat (p : Program α) (r : Rule α) : Program.words (p ++ [r]) = p.words ++ [r.word p.words] := by
  simp [Program.words]

/-- A rule at most doubles the length. -/
theorem length_word_le (p : Program α) : p.word.length ≤ 2 ^ p.length := by
  have all : ∀ i, (p.words.getD i []).length ≤ 2 ^ p.length := by
    induction p using List.reverseRecOn with
    | nil => simp [Program.words]
    | append_singleton p r ih =>
      intro i
      have pos := Nat.two_pow_pos p.length
      rw [words_concat, List.length_append, List.length_singleton, pow_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append]
      split_ifs
      · exact (ih i).trans (by omega)
      obtain _ | k := i - (Program.words p).length
      · obtain _ | x | ⟨j, k⟩ := r
        exacts [Nat.zero_le _, show 1 ≤ _ by omega,
          List.length_append.trans_le ((Nat.add_le_add (ih j) (ih k)).trans (by omega))]
      · exact Nat.zero_le _
  simpa [Program.word, List.getLast?_eq_getElem?] using all (p.words.length - 1)

/-- Repeated squaring writes a word of length `2 ^ k` with `k + 1` rules. -/
theorem repeated_squaring (x : α) (k : ℕ) :
    Program.word (.letter x :: (List.range k).map fun i => .product i i) = List.replicate (2 ^ k) x := by
  have : Program.words (.letter x :: (List.range k).map fun i => .product i i) =
      (List.range (k + 1)).map fun i => List.replicate (2 ^ i) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ (n := k), List.map_append, ← List.cons_append, List.map_singleton, words_concat, ih,
        List.range_succ (n := k + 1)]
      simp [Rule.word, pow_succ, mul_two]
  rw [Program.word, this]
  simp [List.range_succ]

/-! ## The two measures of a pair of tuples -/

/-- No word of fewer than two letters conjugates `σ₀` to `σ₁`. -/
theorem shortestConjugator_generators : shortestConjugator [(a, b)] = 2 := by
  have mem : 2 ∈ {ℓ | ∃ φ : BraidWord 3, IsConjugator φ.value [(a, b)] ∧ φ.length = ℓ} :=
    ⟨a ++ b, generators_are_conjugate, rfl⟩
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨2, mem⟩ ?_)
  rintro _ ⟨φ, h, rfl⟩
  have := congrArg (fun β => perm β 2) (isConjugator_iff.1 h _ (List.mem_singleton_self _))
  have := congrArg (fun β => perm β 0) (isConjugator_iff.1 h _ (List.mem_singleton_self _))
  have := congrArg (fun β => perm β 1) (isConjugator_iff.1 h _ (List.mem_singleton_self _))
  obtain _ | ⟨⟨i, s⟩, _ | ⟨_, _⟩⟩ := φ
  · simp_all [a, b, BraidWord.letters, braid_cons, Equiv.swap_apply_def]
  · fin_cases i <;> cases s <;> simp_all [a, b, BraidWord.letters, braid_cons, Equiv.swap_apply_def]
  · simp

/-- The permutation of a word depends only on its braid. -/
theorem permutation_eq_of_value_eq {n : ℕ} {v w : BraidWord n} (h : v.value = w.value) :
    v.permutation = w.permutation := by
  have (w : BraidWord n) : w.permutation = perm (artinAction n w.value) := by
    simp [perm_braid, BraidWord.permutation, BraidWord.letters, FreeGroup.evalWord, Function.comp_def]
  rw [this, this, h]

/-- The supremum in `largestOrder` is a maximum: it is the order of a member of the group, and no member has a larger
order. -/
theorem isGreatest_largestOrder {n : ℕ} (L : TuplePair n) :
    IsGreatest {q | ∃ π ∈ Subgroup.closure {π | ∃ f ∈ L, f.1.permutation = π}, orderOf π = q} (largestOrder L) := by
  have bounded : BddAbove {q | ∃ π ∈ Subgroup.closure {π | ∃ f ∈ L, f.1.permutation = π}, orderOf π = q} := by
    refine ⟨n.factorial, ?_⟩
    rintro _ ⟨π, mem, rfl⟩
    exact orderOf_le_of_pow_eq_one n.factorial_pos (pow_factorial_eq_one fun i le => fixes_of_mem_closure mem le)
  exact ⟨Nat.sSup_mem ⟨_, 1, one_mem _, rfl⟩ bounded, fun _ => le_csSup bounded⟩

/-- The largest order is taken in the group, and not only among its generators: two transpositions give `3`. -/
theorem largestOrder_generators : largestOrder [(a, a), (b, b)] = 3 := by
  refine le_antisymm ?_ ((isGreatest_largestOrder _).2 ⟨a.permutation * b.permutation,
    mul_mem (Subgroup.subset_closure ⟨_, .head _, rfl⟩) (Subgroup.subset_closure ⟨_, .tail _ (.head _), rfl⟩), ?_⟩)
  · obtain ⟨π, mem, order⟩ := (isGreatest_largestOrder [(a, a), (b, b)]).1
    obtain ⟨τ, rfl⟩ := exists_ofSubtype_eq (n := 3) fun i le => fixes_of_mem_closure mem le
    rw [← order, orderOf_injective _ Equiv.Perm.ofSubtype_injective]
    have : ∀ τ : Equiv.Perm (Finset.range 3), τ ^ 2 = 1 ∨ τ ^ 3 = 1 := by decide +kernel
    exact (this τ).elim (fun h => (orderOf_le_of_pow_eq_one two_pos h).trans (by decide))
      (orderOf_le_of_pow_eq_one three_pos)
  · haveI := Fact.mk Nat.prime_three
    refine orderOf_eq_prime (Equiv.ext fun i => ?_) fun e => absurd (congrArg (· 0) e) (by decide)
    obtain _ | _ | _ | i := i <;>
      simp [a, b, BraidWord.permutation, FreeGroup.evalWord, pow_succ, Equiv.swap_apply_def]

/-! ## Loops and their crossings -/

/-- The loop around the first two pegs in their order is simple. The loop in the other order is not. -/
theorem simple_and_not_simple : Simple (.of 0 * .of 1 : F) ∧ ¬ Simple (.of 1 * .of 0 : F) := by
  refine ⟨simple_around 0 2, fun h => h (.of 1) ?_⟩
  have : Cross (.of 1 : F)⁻¹ (.of 0) 1 (.of 1 * .of 0) :=
    .inl ⟨cyc_of_cyc_dir (cyc_def.2 (by decide)), cyc_of_cyc_dir (cyc_def.2 (by decide))⟩
  simpa [crossings] using this.mul (.of 1)

/-- Some braid stretches, moves a simple loop up and never reveals a fixed loop. So `exists_onAxis_of_braid` and
`Stretches.exists_onAxis` give its axis. -/
theorem exists_braid_with_axis :
    ∃ (n : ℕ) (g : Braid) (x : F), Stretches n g ∧ Essential n x ∧ x < g • x ∧ ∀ m, ¬ RevealsFixed g m x := by
  obtain ⟨p, s, h⟩ : ∃ p s, OddPrimes p s :=
    (exists_oddPrimes (S := {3, 5, 7}) (by simp [Nat.prime_three, Nat.prime_five, Nat.prime_seven]) (by simp)).imp
      fun _ h => ⟨_, h.1⟩
  have := h.le_offset
  have := h.three
  obtain ⟨pos, steady⟩ := steadyExponents_spec (by omega) h.onStrands
  generalize steadyExponents _ _ = e at pos steady
  rw [braid_turnedPower] at steady
  have stretches : Stretches _ _ := ⟨steady, fun hx => h.not_periodic hx _ pos⟩
  have hx : Essential (2 * offset p s) (around 0 1) := essential_around one_pos (by omega) (by omega)
  rcases lt_or_gt_of_ne (stretches.moved hx) with down | up
  exacts [⟨_, _, _, stretches.inv, hx, lt_inv_smul down, fun _ => stretches.inv.not_revealsFixed hx⟩,
    ⟨_, _, _, stretches, hx, up, fun _ => stretches.not_revealsFixed hx⟩]

/-- Without any iteration, nothing lies on the axis. -/
theorem not_onAxis_zero {g : Braid} {x u : F} (hx : Simple x) : ¬ OnAxis g x 0 0 u := fun h =>
  hx u (h.mem x mem_basin_self x mem_basin_self (by simp) (by simp))

end BraidConjugacy.Examples
