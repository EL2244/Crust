import ConstantNoise.Simulation.Intermediate

/-!
# What has not been asked for is uniform

Every bad event has the same shape. The attacker makes a limited number of *tries*, and a try is *lucky* or not
depending on a value that the attacker has not seen when it makes the try.
-/

noncomputable section
namespace ConstantNoise

/-- If the value behind each try can be drawn again without changing the chance of the try, then a lucky try has at most
the number of tries times the chance of luck. -/
theorem lucky_try_le {Ω R J V : Type} [Finite J] [Finite V] [Nonempty V] {μ : Law Ω} (run : Ω → Law R)
    {redraw : J → V → Ω → Ω} (keeps : ∀ a, Keeps μ (redraw a)) (tried : J → Ω → R → Prop) (lucky : J → Ω → Prop)
    {p : Ω → ℝ} {count : ℕ} (nonneg : ∀ ω, 0 ≤ p ω)
    (same : ∀ a v ω, (run (redraw a v ω)).pr (tried a (redraw a v ω)) = (run ω).pr (tried a ω))
    (rare : ∀ a ω, ((unif V).pr fun v => lucky a (redraw a v ω)) ≤ p ω)
    (few : ∀ ω, ∀ r ∈ (run ω).support, ∀ s : Finset J, (∀ a ∈ s, tried a ω r) → s.card ≤ count) :
    (μ.ex fun ω => (run ω).pr fun r => ∃ a, tried a ω r ∧ lucky a ω) ≤ count * μ.ex p := by
  classical
  let _ := Fintype.ofFinite J
  have one (a : J) : (μ.ex fun ω => (run ω).pr fun r => tried a ω r ∧ lucky a ω) ≤
      μ.ex fun ω => (run ω).pr (tried a ω) * p ω := by
    have split (ω) : ((run ω).pr fun r => tried a ω r ∧ lucky a ω) = (run ω).pr (tried a ω) * if lucky a ω then 1 else 0 := by
      split_ifs with h <;> simp [h, Law.pr_false]
    rw [keeps a, Law.ex_comm]
    simp only [split, same, Law.ex_const_mul, ← Law.pr_eq]
    exact Law.ex_mono _ fun ω => mul_le_mul_of_nonneg_left (rare a ω) (Law.pr_nonneg _ _)
  have tries (ω) : ∑ a, (run ω).pr (tried a ω) ≤ count := by
    rw [← Law.ex_card_filter]
    exact Law.ex_le_const_support _ fun r hr => Nat.cast_le.2 (few ω r hr _ fun a ha => (Finset.mem_filter.1 ha).2)
  calc _ ≤ μ.ex fun ω => ∑ a, (run ω).pr fun r => tried a ω r ∧ lucky a ω := Law.ex_mono _ fun ω => Law.pr_exists_le _ _
    _ ≤ μ.ex fun ω => ∑ a, (run ω).pr (tried a ω) * p ω := by
      rw [Law.ex_sum, Law.ex_sum]; exact Finset.sum_le_sum fun a _ => one a
    _ ≤ _ := by
      simp only [← Finset.sum_mul, ← Law.ex_const_mul]
      exact Law.ex_mono _ fun ω => mul_le_mul_of_nonneg_right (tries ω) (nonneg ω)

theorem isHash_of_chainInput {q : Query} {x : ChainInput} (h : q.chainInput = some x) : q.IsHash :=
  let ⟨_, _, e⟩ := of_chainInput h
  ⟨_, _, _, e⟩

/-- A query is a step of at most one chain. -/
theorem IsStep.unique {H : Hash} {ch ch' : Chain} {j j' : ℕ} {q : Query} (h : IsStep H ch j q) (h' : IsStep H ch' j' q)
    (lt : j < chainLength ch.2) (lt' : j' < chainLength ch'.2) : ch = ch' ∧ j = j' :=
  Chain.input_inj lt lt' (Option.some.inj (Eq.trans (Eq.symm h) h'))

variable {U c B : ℕ} {μ : Law Hash}

theorem World.withBlock_eq (W : World U c) (H : Hash) (ch : Chain) (j : ℕ) (v : Str 1088) :
    (W.withOracle (H.withBlock ch j v)).pk = (W.withOracle H).pk ∧
      (W.withOracle (H.withBlock ch j v)).setup = (W.withOracle H).setup :=
  (W.withOracle H).public_eq (withBlock_differs H v ch j) fun u isPublic e => by rwa [e] at isPublic

/-- **Fresh blocks.** The value behind the try `a` is a block of a chain, and the try is made before this block is seen. -/
theorem IsRandom.fresh_block (random : IsRandom μ B) (A : Attacker U) (W : World U c) {J : Type} [Finite J] (ch : J → Chain)
    (step : J → ℕ) (lt : ∀ a, step a < chainLength (ch a).2) (tried : J → Hash → List Query → Query → Prop)
    (lucky : J → Hash → Prop) {p : Hash → ℝ} {count : ℕ} (nonneg : ∀ H, 0 ≤ p H) {E : Hash → List Query → Prop}
    (shape : ∀ H history, E H history → ∃ a, Before (IsStep H (ch a) (step a)) (tried a H) history ∧ lucky a H)
    (same : ∀ a H v, tried a (H.withBlock (ch a) (step a) v) = tried a H)
    (rare : ∀ a H, ((unif _).pr fun v => lucky a (H.withBlock (ch a) (step a) v)) ≤ p H)
    (few : ∀ H, ∀ history ∈ ((W.withOracle H).run A).support, ∀ s : Finset J,
      (∀ a ∈ s, Before (IsStep H (ch a) (step a)) (tried a H) history) → s.card ≤ count) :
    (μ.ex fun H => ((W.withOracle H).run A).pr (E H)) ≤ count * μ.ex p := by
  refine (Law.ex_mono _ fun H => Law.pr_mono _ (shape H)).trans (lucky_try_le (fun H => (W.withOracle H).run A)
    (fun a => random.withBlock (lt a)) (fun a H => Before (IsStep H (ch a) (step a)) (tried a H)) lucky nonneg
    (fun a v H => ?_) rare few)
  have query : IsStep (H.withBlock (ch a) (step a) v) (ch a) (step a) = IsStep H (ch a) (step a) := by
    unfold IsStep
    rw [stepInput_withBlock H v (lt a) (lt a).le fun _ => le_rfl]
  simp only [World.run, W.withBlock_eq, same, query]
  exact Strategy.pr_before_congr _ (simulatedAnswer_withBlock _ v)

end ConstantNoise
