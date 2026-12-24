import Shared.Probability.Uniform
import Shared.Probability.Duality.Separation
import Shared.Probability.Duality.LinearProgram

/-!
# The minimax theorem

One player picks `i` and wants the payoff `A i j` to be small; the other picks `j` and wants it to be large. Think of
`i` as an input, `j` as a circuit, and `A i j` as its success. Mixed strategies are laws. In most forms only one of
the players needs to have finitely many choices.
-/

open Finset

variable {X ι κ : Type*} {v : ℝ}

/-- The easy direction of Yao's principle: a random strategy that is good on every input contains, for every law of
inputs, a fixed strategy that is good on average. -/
theorem exists_pure_of_mixed {A : ι → κ → ℝ} (ν : Law κ) (μ : Law ι) (h : ∀ i ∈ μ.support, v ≤ ν.ex (A i)) :
    ∃ j ∈ ν.support, v ≤ μ.ex (A · j) := by
  obtain ⟨j, hj, le⟩ := ν.exists_mem_ex_le fun j => μ.ex (A · j)
  exact ⟨j, hj, ((μ.const_le_ex_support h).trans_eq (μ.ex_comm ν A)).trans le⟩

/-- Von Neumann's minimax theorem. -/
theorem minimax [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] (A : ι → κ → ℝ) :
    ∃ (v : ℝ) (μ : Law ι) (ν : Law κ), (∀ j, μ.ex (A · j) ≤ v) ∧ ∀ i, v ≤ ν.ex (A i) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨v, p, q, p0, p1, q0, q1, hp, hq⟩ := matrix_game_value A
  exact ⟨v, .ofMass p p0 p1, .ofMass q q0 q1, hp, hq⟩

/-- The minimax theorem when the first player picks from a convex set, on which the payoffs are convex. -/
theorem minimax_convexLike [Finite κ] [Nonempty κ] {C : Set X} (A : X → κ → ℝ) (mix : ConvexLike C fun j x => A x j)
    (h : ∀ x ∈ C, ∃ j, v ≤ A x j) : ∃ ν : Law κ, ∀ x ∈ C, v ≤ ν.ex (A x) := by
  have := Fintype.ofFinite κ
  obtain ⟨q, q0, q1, hq⟩ := mix.exists_weights h
  exact ⟨.ofMass q q0 q1, hq⟩

/-- Any two laws can be mixed. -/
theorem Law.exists_mixture (μ ν : Law ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    ∃ ρ : Law ι, ∀ φ, ρ.ex φ = a * μ.ex φ + b * ν.ex φ :=
  ⟨(Law.ofMass (fun c : Bool => if c then a else b) (fun _ => ite_nonneg ha hb) (by simpa using e)).bind
    fun c => if c then μ else ν, fun φ => by rw [Law.ex_bind, Law.ex_ofMass]; simp⟩

/-- The minimax theorem when the first player is confined to a convex set `C` of laws. -/
theorem minimax_laws [Finite κ] [Nonempty κ] (C : Law ι → Prop) (A : ι → κ → ℝ)
    (convex : ∀ (μ ν ρ : Law ι) (a b : ℝ), C μ → C ν → 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∀ φ, ρ.ex φ = a * μ.ex φ + b * ν.ex φ) → C ρ)
    (h : ∀ μ, C μ → ∃ j, v ≤ μ.ex (A · j)) : ∃ ν : Law κ, ∀ μ, C μ → v ≤ μ.ex fun i => ν.ex (A i) := by
  obtain ⟨ν, hν⟩ := minimax_convexLike (C := {μ | C μ}) (fun (μ : Law ι) j => μ.ex (A · j))
    (fun μ hμ ν hν a b ha hb e => by
      obtain ⟨ρ, hρ⟩ := μ.exists_mixture ν ha hb e
      exact ⟨ρ, convex μ ν ρ a b hμ hν ha hb e hρ, fun j => (hρ _).le⟩) h
  exact ⟨ν, fun μ hμ => (hν μ hμ).trans_eq (μ.ex_comm ν A).symm⟩

/-- If every law of inputs has a good reply, then one random strategy is good on every input. -/
theorem minimax_le [Finite κ] [Nonempty κ] (A : ι → κ → ℝ) (h : ∀ μ : Law ι, ∃ j, v ≤ μ.ex (A · j)) :
    ∃ ν : Law κ, ∀ i, v ≤ ν.ex (A i) :=
  (minimax_laws (fun _ => True) A (by intros; trivial) fun μ _ => h μ).imp fun _ hν i => hν (.pure i) trivial

/-- Yao's principle: if every random strategy does badly on some input, then there is one law of inputs on which every
strategy does badly. There may be infinitely many strategies. -/
theorem exists_hard_law [Finite ι] [Nonempty ι] (A : ι → κ → ℝ) (h : ∀ ν : Law κ, ∃ i, ν.ex (A i) ≤ v) :
    ∃ μ : Law ι, ∀ j, μ.ex (A · j) ≤ v := by
  simpa only [Law.ex_neg, neg_le_neg_iff] using minimax_le (v := -v) (fun j i => -A i j)
    (by simpa only [Law.ex_neg, neg_le_neg_iff] using h)

/-- `minimax_le` with strict inequalities. Here the inputs are finite and the strategies need not be. -/
theorem minimax_lt [Finite ι] [Nonempty ι] (A : ι → κ → ℝ) (h : ∀ μ : Law ι, ∃ j, v < μ.ex (A · j)) :
    ∃ ν : Law κ, ∀ i, v < ν.ex (A i) := by
  by_contra! bad
  obtain ⟨μ, hμ⟩ := exists_hard_law A bad
  exact (h μ).elim fun j lt => lt.not_ge (hμ j)

/-- Yao's principle with strict inequalities. There may be infinitely many inputs. -/
theorem exists_hard_law_lt [Finite κ] [Nonempty κ] (A : ι → κ → ℝ) (h : ∀ ν : Law κ, ∃ i, ν.ex (A i) < v) :
    ∃ μ : Law ι, ∀ j, μ.ex (A · j) < v := by
  by_contra! good
  obtain ⟨ν, hν⟩ := minimax_le A good
  exact (h ν).elim fun i lt => lt.not_ge (hν i)

/-- The minimax theorem for a finite set `s` of inputs and any class `Q` of strategies: some law on `s` is hard for the
whole class, or some mixture from the class is good on all of `s`. -/
theorem minimax_on (s : Finset ι) (hs : s.Nonempty) (Q : κ → Prop) (A : ι → κ → ℝ) (v : ℝ) :
    (∃ μ : Law ι, μ.support ⊆ s ∧ ∀ j, Q j → μ.ex (A · j) ≤ v) ∨
      ∃ ν : Law κ, (∀ j ∈ ν.support, Q j) ∧ ∀ i ∈ s, v < ν.ex (A i) := by
  have : Nonempty s := hs.elim fun i hi => ⟨⟨i, hi⟩⟩
  by_cases h : ∀ ν : Law {j // Q j}, ∃ i : s, (ν.ex fun j => A i j) ≤ v
  · obtain ⟨μ, hμ⟩ := exists_hard_law (fun (i : s) (j : {j // Q j}) => A i j) h
    refine .inl ⟨μ.map Subtype.val, fun i hi => ?_, fun j hj => hμ ⟨j, hj⟩⟩
    obtain ⟨i, -, rfl⟩ := Law.mem_support_map.1 hi
    exact i.2
  · push Not at h
    obtain ⟨ν, hν⟩ := h
    refine .inr ⟨ν.map Subtype.val, fun j hj => ?_, fun i hi => hν ⟨i, hi⟩⟩
    obtain ⟨j, -, rfl⟩ := Law.mem_support_map.1 hj
    exact j.2

/-- The minimax step of Impagliazzo's hard-core lemma: some law of density `δ` in `μ₀` is hard for the whole class `Q`,
or some mixture from the class is good on all inputs but a fraction below `δ`. -/
theorem minimax_dense (μ₀ : Law ι) {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) (Q : κ → Prop) (A : ι → κ → ℝ) (v : ℝ) :
    (∃ μ : Law ι, (∀ i, δ * μ.mass i ≤ μ₀.mass i) ∧ ∀ j, Q j → μ.ex (A · j) ≤ v) ∨
      ∃ ν : Law κ, (∀ j ∈ ν.support, Q j) ∧ (μ₀.pr fun i => ν.ex (A i) ≤ v) < δ := by
  classical
  -- the first player picks an event of probability at least `δ`
  rcases minimax_on (μ₀.support.powerset.filter fun E => δ ≤ μ₀.pr (· ∈ E))
    ⟨μ₀.support, mem_filter.2 ⟨mem_powerset.2 subset_rfl, one.trans (Law.pr_eq_one_iff.2 fun _ h => h).ge⟩⟩ Q
    (fun E j => (μ₀.cond (· ∈ E)).ex (A · j)) v with ⟨ρ, sub, hard⟩ | ⟨ν, hν, good⟩
  · refine .inl ⟨ρ.bind fun E => μ₀.cond (· ∈ E), fun i => ?_, hard⟩
    rw [Law.mass_bind, ← Law.ex_const_mul]
    refine ρ.ex_le_const_support fun E hE => ?_
    exact (mul_le_mul_of_nonneg_right (mem_filter.1 (sub hE)).2 (Law.mass_nonneg _ i)).trans
      ((μ₀.pr_mul_pr_cond _ _).trans_le (μ₀.pr_mono fun _ h => h.2))
  · refine .inr ⟨ν, hν, not_le.1 fun big => ?_⟩
    have big' : δ ≤ μ₀.pr (· ∈ μ₀.support.filter fun i => ν.ex (A i) ≤ v) :=
      big.trans (μ₀.pr_mono_support fun i hi le => mem_filter.2 ⟨hi, le⟩)
    refine (good _ (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), big'⟩)).not_ge ?_
    rw [Law.ex_comm]
    exact Law.ex_le_const_support _ fun i hi => (mem_filter.1 ((Law.mem_support_cond (pos.trans_le big')).1 hi).2).2

/-- A law with rational probabilities is that of a uniform entry of a list. -/
theorem exists_list_of_rat [Fintype ι] (p : ι → ℚ) (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) :
    ∃ (N : ℕ) (x : Fin (N + 1) → ι), ∀ φ, (law x).ex φ = ∑ i, (p i : ℝ) * φ i := by
  obtain ⟨N, dvd⟩ : ∃ N : ℕ, ∀ i, (p i).den ∣ N + 1 := ⟨∏ i, (p i).den - 1, fun i => by
    rw [Nat.sub_add_cancel (prod_pos fun i _ => (p i).den_pos)]
    exact dvd_prod_of_mem _ (mem_univ i)⟩
  have count (i) : ∃ k : ℕ, (k : ℚ) = p i * (N + 1 : ℕ) := by
    obtain ⟨c, hc⟩ := dvd i
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (p0 i))
    exact ⟨a * c, by rw [hc, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, ha, Int.cast_natCast]⟩
  choose k hk using count
  have card : Fintype.card (Σ i, Fin (k i)) = N + 1 := Nat.cast_injective (R := ℚ) (by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, hk, ← sum_mul, p1, one_mul])
  have e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨N, fun t => (e t).1, fun φ => ?_⟩
  rw [ex_law, ex_unif, e.sum_comp fun ω => φ ω.1, Fintype.sum_sigma, sum_div, Fintype.card_fin]
  refine sum_congr rfl fun i _ => ?_
  have real : (k i : ℝ) = p i * (N + 1 : ℕ) := by exact_mod_cast hk i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, real]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 N.succ_ne_zero)]

/-- If the payoffs are rational, each player has an optimal strategy that is a uniform entry of a list. -/
theorem minimax_rational [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] (A : ι → κ → ℝ)
    (rat : ∀ i j, ∃ r : ℚ, A i j = r) : ∃ (v : ℝ) (M N : ℕ) (x : Fin (M + 1) → ι) (y : Fin (N + 1) → κ),
      (∀ j, (law x).ex (A · j) ≤ v) ∧ ∀ i, v ≤ (law y).ex (A i) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  choose B hB using rat
  obtain ⟨v, p, q, p0, p1, q0, q1, hp, hq⟩ := matrix_game_value B
  obtain ⟨M, x, hx⟩ := exists_list_of_rat p p0 p1
  obtain ⟨N, y, hy⟩ := exists_list_of_rat q q0 q1
  refine ⟨v, M, N, x, y, fun j => ?_, fun i => ?_⟩
  · simp only [hx, hB]
    exact_mod_cast hp j
  · simp only [hy, hB]
    exact_mod_cast hq i
