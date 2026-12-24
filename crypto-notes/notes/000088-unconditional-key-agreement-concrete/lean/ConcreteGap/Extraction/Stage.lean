import ConcreteGap.Extraction.Information
import ConcreteGap.Extraction.Tail
import ConcreteGap.Extraction.Hash

/-!
# Each stage is an extractor

Suppose that the public string has enough entropy, and that the seed is uniform and independent of it. The entropy of
the string is also in its symbols. The sampled symbols catch their share of it, by the tail bound for limited
independence. The hash function extracts that share.
-/

namespace ConcreteGap
open Complexity Finset

/-- The error of one stage, if the hash function needs `T` bits of entropy and the sample is expected to catch `ν χ`. -/
def stageError (H : Hash) (θ : ℕ) (ν χ : ℚ) (T : ℕ) : ℚ :=
  127 / 128 * lowerTail θ ν ((T + 8 : ℕ) / χ) + 1 / 128 * lowerTail θ ν ((T + 61 : ℕ) / χ) + H.error T

variable {Row X Z Sym Seed Bucket Mask : Type} [Fintype Row] [Fintype X] [Nonempty X] [Fintype Z] [DecidableEq Z]
  [Finite Seed] [Nonempty Seed] [Fintype Bucket] [Fintype Mask] [Nonempty Mask]

/-- A way of sampling symbols from the strings in `A`. Each bucket has a mask, which decides whether it takes a symbol,
and from which row and position. -/
structure IsSampler (θ k₀ : ℕ) (masks : Seed → Bucket → Mask) (take : Bucket → Mask → Option (Row × Z))
    (A : Finset (Row → X)) : Prop where
  /-- The masks are uniform and `θ`-wise independent. -/
  independent : (law masks).KWiseUniform θ
  /-- Different buckets take different rows. -/
  different : ∀ β m β' m' ρ z z', take β m = some (ρ, z) → take β' m' = some (ρ, z') → β = β'
  /-- All but `k₀` symbols of a row can be taken, unless the row is the same in all strings. -/
  covers : ∀ ρ, (∀ t ∈ A, ∀ t' ∈ A, t ρ = t' ρ) ∨
    ∃ erased : Finset Z, #erased ≤ k₀ ∧ ∀ z ∉ erased, ∃ β m, take β m = some (ρ, z)

variable {V : X → Z → Sym} {θ k₀ : ℕ} {masks : Seed → Bucket → Mask} {take : Bucket → Mask → Option (Row × Z)}
  {A : Finset (Row → X)} {ν χ : ℚ} {loss : ℝ}

theorem elim_eq_sum {α : Type} [Fintype α] [DecidableEq α] (o : Option α) (G : α → ℝ) :
    o.elim 0 G = ∑ p, if o = some p then G p else 0 := by cases o <;> simp

/-- **The sample catches its share of the entropy.** Here `Y` is any record of the symbols taken. -/
theorem IsSampler.ex_excess_le (sampler : IsSampler θ k₀ masks take A) (χ0 : 0 < χ) (shows : ShowsEntropy V k₀ χ loss)
    (nonempty : A.Nonempty) (large : (2 : ℝ) ^ (ν * χ * Fintype.card Mask + loss * Fintype.card Row + 120 : ℝ) ≤ #A)
    {Record : Type} [Fintype Record] (Y : Seed → (Row → X) → Record) (overflow : Seed → Prop)
    (records : ∀ π, ¬overflow π → ∀ t t', Y π t = Y π t' → ∀ β ρ z, take β (masks π β) = some (ρ, z) → V (t ρ) z = V (t' ρ) z)
    (x : ℕ) :
    (unif Seed).ex (fun π => excess ((unifOn A nonempty).map (Y π)) (1 / 2 ^ x)) ≤
      lowerTail θ ν (x / χ) + 1 / 2 ^ 60 + (unif Seed).pr overflow + (unifOn A nonempty).pr (Exceptional V) := by
  classical
  have χ0' : (0 : ℝ) < χ := by exact_mod_cast χ0
  obtain ⟨P, predicts⟩ := exists_predictsRows (unifOn A nonempty)
  let G (t : Row → X) (p : Row × Z) : ℝ := surprise V χ (P p.1 t) (t p.1) p.2
  have bounds (t) (o : Option (Row × Z)) : 0 ≤ o.elim 0 (G t) ∧ o.elim 0 (G t) ≤ χ := by
    cases o
    exacts [⟨le_rfl, χ0'.le⟩, surprise_bounds V χ0'.le _ _ _]
  have rows (ρ : Row) : ∃ erased : Finset Z, #erased ≤ k₀ ∧
      ∀ t ∈ A, ∀ z ∉ erased, G t (ρ, z) = 0 ∨ ∃ β m, take β m = some (ρ, z) := by
    rcases sampler.covers ρ with constant | ⟨erased, few, taken⟩
    · exact ⟨∅, Nat.zero_le _, fun t mem z _ => .inl <|
        predicts.surprise_eq_zero (by simpa) (fun t' mem' => constant t' (by simpa using mem') t mem) z⟩
    · exact ⟨erased, few, fun _ _ z hz => .inr (taken z hz)⟩
  choose erased few taken using rows
  -- Step 1: all symbols together earn `ν χ |Mask|` bits, for almost every string.
  have allSymbols := predicts.pr_total_lt (I := ν * χ * Fintype.card Mask) χ0'.le shows few fun t => by
    rw [mass_unifOn]
    split_ifs
    exacts [one_div_le_one_div_of_le (by positivity) large, by positivity]
  -- Step 2: for such a string, the sampled symbols almost always earn `x` bits.
  let little (π : Seed) (t : Row → X) : Prop := ∑ β, (take β (masks π β)).elim 0 (G t) ≤ x
  have sampled (t) (mem : t ∈ A) (much : ν * χ * Fintype.card Mask ≤ ∑ ρ, ∑ z ∈ (erased ρ)ᶜ, G t (ρ, z)) :
      (unif Seed).pr (little · t) ≤ lowerTail θ ν (x / χ) := by
    have nonneg (c : Bucket × Mask) (p) : 0 ≤ if take c.1 c.2 = some p then G t p else 0 := by
      split_ifs
      exacts [(bounds t (some p)).1, le_rfl]
    have total : ∑ ρ, ∑ z ∈ (erased ρ)ᶜ, G t (ρ, z) ≤ ∑ c : Bucket × Mask, (take c.1 c.2).elim 0 (G t) := by
      simp only [elim_eq_sum]
      rw [sum_comm (s := (univ : Finset (Bucket × Mask))), Fintype.sum_prod_type]
      refine sum_le_sum fun ρ _ => (sum_le_sum fun z hz => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ (erased ρ)ᶜ) fun z _ _ => sum_nonneg fun c _ => nonneg c _)
      rcases taken ρ t mem z (mem_compl.1 hz) with zero | ⟨β, m, h⟩
      · exact zero.trans_le (sum_nonneg fun c _ => nonneg c _)
      · exact (ite_eq_left h).ge.trans (single_le_sum (fun c _ => nonneg c (ρ, z)) (mem_univ (β, m)))
    refine le_of_eq_of_le ?_ (pr_sum_le sampler.independent univ (f := fun β m => (take β m).elim 0 (G t) / χ)
      (fun β m => ⟨div_nonneg (bounds t _).1 χ0'.le, (div_le_one χ0').2 (bounds t _).2⟩) ?_ (x / χ))
    · rw [pr_law]
      exact Law.pr_congr _ fun π => by rw [← sum_div]; push_cast; exact (div_le_div_iff_of_pos_right χ0').symm
    · simp only [ex_unif, ← sum_div]
      rw [Fintype.sum_prod_type] at total
      rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos), le_div_iff₀ χ0']
      linarith
  -- Step 3: apart from these failures, the record of the sample has min-entropy `x`.
  have recorded (π : Seed) : excess ((unifOn A nonempty).map (Y π)) (1 / 2 ^ x) ≤
      (unifOn A nonempty).pr (little π) + if overflow π then 1 else 0 := by
    split_ifs with full
    · exact (excess_le_one _ (by positivity)).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
    refine (excess_le_pr _ _ _ fun y => ?_).trans_eq (add_zero _).symm
    by_cases possible : ∃ guess, Y π guess = y
    swap
    · exact (Law.pr_eq_zero _ fun t h => possible ⟨t, h.1⟩).trans_le (by positivity)
    obtain ⟨guess, rfl⟩ := possible
    rw [← Real.rpow_natCast]
    refine (Law.pr_mono _ fun t right => ⟨fun p hp => ?guessed, (not_le.1 right.2).le.trans_eq ?earned⟩).trans
      (predicts.pr_guess_le (V := V) χ0'.le (S := {p | ∃ β, take β (masks π β) = some p}) ?oneInEachRow guess x)
    case guessed =>
      obtain ⟨β, h⟩ := (mem_filter.1 hp).2
      exact records π full t guess right.1 β _ _ h
    case earned =>
      simp only [elim_eq_sum]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with h
      · obtain ⟨β, h⟩ := h
        rw [Fintype.sum_eq_single β fun β' ne => ite_eq_right fun h' => ne (sampler.different _ _ _ _ _ _ _ h' h), ite_eq_left h]
      · exact sum_eq_zero fun β _ => ite_eq_right fun h' => h ⟨β, h'⟩
    case oneInEachRow =>
      rintro ⟨ρ, z⟩ hp ⟨_, z'⟩ hp' rfl
      obtain ⟨β, h⟩ := (mem_filter.1 hp).2
      obtain ⟨β', h'⟩ := (mem_filter.1 hp').2
      obtain rfl := sampler.different _ _ _ _ _ _ _ h h'
      exact Option.some.inj (h.symm.trans h')
  have failures : (unif Seed).ex (fun π => (unifOn A nonempty).pr (little π)) ≤ lowerTail θ ν (x / χ) +
      (unifOn A nonempty).pr fun t => ∑ ρ, ∑ z ∈ (erased ρ)ᶜ, G t (ρ, z) < ν * χ * Fintype.card Mask := by
    rw [← Law.pr_prod _ _ fun c => little c.1 c.2, Law.pr_prod', (unifOn A nonempty).pr_eq,
      ← (unifOn A nonempty).ex_const (lowerTail θ ν (x / χ)), ← Law.ex_add]
    refine Law.ex_mono_support _ fun t mem => ?_
    split_ifs with h
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (by exact_mod_cast tailBound_nonneg _ _ _ _))
    · exact (sampled t (by simpa using mem) (not_lt.1 h)).trans_eq (add_zero _).symm
  have either := (unifOn A nonempty).pr_le_add (F := Exceptional V)
    (E := fun t => ∑ ρ, ∑ z ∈ (erased ρ)ᶜ, G t (ρ, z) < ν * χ * Fintype.card Mask)
    fun t h => (em (Exceptional V t)).imp_right (And.intro · h)
  have average := (unif Seed).ex_mono recorded
  rw [Law.ex_add, ← Law.pr_eq] at average
  linarith

/-- **One stage extracts.** The `ℓ` bits hashed from the sample are nearly uniform, with the tolerance `ι = 2⁻ᵃ`. -/
theorem stage_extracts (sampler : IsSampler θ k₀ masks take A) (χ0 : 0 < χ) (shows : ShowsEntropy V k₀ χ loss)
    (nonempty : A.Nonempty) (large : (2 : ℝ) ^ (ν * χ * Fintype.card Mask + loss * Fintype.card Row + 120 : ℝ) ≤ #A)
    {H : Hash} {d ℓ : ℕ} (fieldF : H.F.IsField) (fieldV : H.V.IsField) (fits : H.Fits d ℓ) (a : ℕ)
    (Y : Seed → (Row → X) → ℕ → F2) (overflow : Seed → Prop)
    (records : ∀ π, ¬overflow π → ∀ t t', (∀ i < d * H.F.degree, Y π t i = Y π t' i) →
      ∀ β ρ z, take β (masks π β) = some (ρ, z) → V (t ρ) z = V (t' ρ) z) :
    (unif Seed).ex (fun π => (unif (Fin H.seedLength → F2)).ex fun seed =>
      excess ((unifOn A nonempty).map fun t (i : Fin ℓ) => H.apply d (pad seed) (Y π t) i) ((1 + 1 / 2 ^ a) / 2 ^ ℓ)) ≤
        stageError H θ ν χ (H.threshold ℓ a) + 1 / 2 ^ 60 + (unif Seed).pr overflow +
          (unifOn A nonempty).pr (Exceptional V) := by
  have sample := sampler.ex_excess_le χ0 shows nonempty large (fun π t (i : Fin (d * H.F.degree)) => Y π t i) overflow
    fun π fine t t' same => records π fine t t' fun i hi => congrFun same ⟨i, hi⟩
  have hash := (unif Seed).ex_mono fun π =>
    Hash.ex_excess_apply fieldF fieldV fits a ((unifOn A nonempty).map fun t (i : Fin (d * H.F.degree)) => Y π t i)
  have cut (seed π t) : H.apply d seed (pad fun i : Fin (d * H.F.degree) => Y π t i) = H.apply d seed (Y π t) :=
    H.apply_congr (fun _ _ => rfl) fun i hi => pad_of_lt _ hi
  simp only [Law.map_map, cut, Law.ex_add, Law.ex_const_mul, Law.ex_const] at hash
  simp only [stageError, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  linarith [sample (H.threshold ℓ a + 8), sample (H.threshold ℓ a + 61)]

end ConcreteGap
