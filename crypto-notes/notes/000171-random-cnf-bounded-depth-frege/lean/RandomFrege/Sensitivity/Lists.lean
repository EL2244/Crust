import RandomFrege.Sensitivity.Tail
/-!
# Short lists, long lists and lucky guesses (Lemma 10.7 and equation (9.2))

The predictors that give a simple function its limits are small. A list of about `K` clauses is unlikely to predict
anything.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {ι : Type*} {α : ι → Type} {Φ : ι → SparseCNF κ} {W W' : ∀ i, Predictor (Φ i)}

theorem Small.empty : Small Φ fun i _ => (∅ : Finset (Φ i).Clause) := ⟨.clauses, .const, .of_le 0 (by simp)⟩

theorem Small.union (h : Small Φ W) (h' : Small Φ W') : Small Φ fun i x => W i x ∪ W' i x :=
  ⟨.clauses, (Simple.or h.mem h'.mem).congr fun _ _ => mem_union, (h.few.add h'.few).mono fun _ _ => card_union_le ..⟩

theorem SimpleFun.small_sensitiveVars {F : ∀ i, Point (Φ i).Var → α i} (h : SimpleFun Φ F) :
    Small Φ fun i => sensitiveVars (F i) where
  candidates := .vars
  mem := ((h.reindex fun p : Σ i, (Φ i).Var => p.1).changes fun p => .pop p.2).congr (by simp [sensitiveVars, Move.act])
  few := h.few_moves.mono fun i x => card_le_card_of_injOn Move.pop
    (fun v hv => by classical exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩) fun _ _ _ _ => Move.pop.inj

/-- **Lemma 10.7.** If `F` is simple, then `N_F` is small. -/
theorem SimpleFun.small {F : ∀ i, Point (Φ i).Var → α i} (h : SimpleFun Φ F) : Small Φ fun i => sensitiveClauses (F i) := by
  have vars := h.small_sensitiveVars.nearby κ.ρ
  refine ⟨.clauses, ?_, ((vars.few.add (.of_le 1 fun _ _ => le_rfl)).pow (κ.q + 1)).mono fun _ _ => card_heavyClauses_le _⟩
  have count : SimpleIn Φ fun i C x => κ.q < #((Φ i).vars C ∩ nearby κ.ρ (sensitiveVars (F i)) x) :=
    .lt_card .vars (.const _) (Simple.congr (.and .const (vars.mem.at _)) fun _ _ => mem_inter)
  exact Simple.congr count (by simp [sensitiveClauses, heavyClauses])

/-- **Lemma 10.7.** The selector of the first set with a simple property has a small predictor `N*`. -/
theorem small_selectorList {P : ∀ i, Finset (Φ i).Clause → Point (Φ i).Var → Prop} (h : SimpleIn Φ P) :
    Small Φ fun i => selectorList fun x => firstSet fun J => P i J x := by
  have selector := SimpleFun.firstSet h
  exact selector.small.union (Small.nearby ⟨.clauses,
    (selector.reindex fun p : Σ i, (Φ i).Clause => p.1).test fun p J => p.2 ∈ J,
    .of_le κ.r fun _ _ => (firstSet_spec _).1⟩ _)

/-- **This is where the fan-in disappears.** A simple predictor `W` may have lists of any length, and `N*` of `π_W` is
still small. -/
theorem small_firstPredicted (h : SimpleIn Φ fun i C x => C ∈ W i x) :
    Small Φ fun i => selectorList (firstPredicted (W i)) :=
  small_selectorList (P := fun i J x => ∃ C, J = {C} ∧ Predicts (W i) x C) <|
    .ex .clauses (.and .const (.and .violated (SimpleIn.at (E := fun i C x => C ∈ W i x⟪C⟫) (Simple.pop h _) _)))

/-- Membership in the lists is simple, and outside a negligible event they have at most `K polylog n` entries. -/
structure Long (Φ : ι → SparseCNF κ) (W : ∀ i, Predictor (Φ i)) : Prop where
  mem : SimpleIn Φ fun i C x => C ∈ W i x
  length : ∃ X, Few Φ X ∧ ∀ i x, #(W i x) ≤ 2 ^ ((Φ i).k / 4) * X i x

theorem Small.long (h : Small Φ W) : Long Φ W :=
  ⟨h.mem, _, h.few, fun _ _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)⟩

theorem Long.congr (h : Long Φ W) (same : ∀ i x C, C ∈ W' i x ↔ C ∈ W i x) : Long Φ W' :=
  (show W' = W from funext₂ fun i x => ext (same i x)) ▸ h

theorem Long.union (h : Long Φ W) (h' : Long Φ W') : Long Φ fun i x => W i x ∪ W' i x :=
  let ⟨_, few, le⟩ := h.length
  let ⟨_, few', le'⟩ := h'.length
  ⟨(Simple.or h.mem h'.mem).congr fun _ _ => mem_union, _, few.add few',
    fun i x => (card_union_le ..).trans ((Nat.add_le_add (le i x) (le' i x)).trans (mul_add ..).ge)⟩

/-- **Equation (9.2).** Each entry of a list is a guess that is right with probability `2⁻ᵏ`. -/
theorem Pr_not_evades_le {Φ : SparseCNF κ} (W : Predictor Φ) :
    Pr (fun x => ¬ Evades x W) ≤ meanSize univ (fun x C => C ∈ W x) / 2 ^ Φ.k :=
  calc _ ≤ meanSize univ (Predicts W) := Pr_le_meanSize fun x lucky => by simpa [Evades, Predicts] using lucky
    _ = _ := (sum_congr rfl fun C _ => Φ.card_vars C ▸ Pr_pop (Φ.vars C) (Φ.falsifying C) (C ∈ W ·)).trans (sum_div ..).symm

/-- A list of about `2ˢ` entries makes a lucky guess with probability at most about `2ˢ / 2ᵏ`. -/
theorem rare_lucky {s t : ι → ℕ} {X : ∀ i, Point (Φ i).Var → ℕ} (mem : SimpleIn Φ fun i C x => C ∈ W i x) (few : Few Φ X)
    (length : ∀ i x, #(W i x) ≤ 2 ^ s i * X i x) (sum : ∀ i, s i + t i = (Φ i).k) :
    Rare Φ t fun i x => ¬ Evades x (W i) := by
  obtain ⟨e, he, clauses⟩ := (Quasipoly.clauses (Φ := Φ)).exponent
  obtain ⟨w, hw, w', hw', tooLong⟩ := few e he
  refine ⟨_, hw.add hw', fun i => (Pr_not_evades_le _).trans ?_⟩
  have usual : meanSize univ (fun x C => C ∈ truncate (2 ^ s i * w i) (W i) x) ≤ (2 ^ s i * w i : ℕ) :=
    meanSize_mem_le (measurable_truncate _ (mem.measurable_list i)) card_truncate_le
  have unusual : meanSize univ (fun x (_ : (Φ i).Clause) => w i < X i x) ≤ w' i := by
    rw [meanSize, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast clauses i) (Pr_nonneg _)).trans
      ((le_div_iff₀' (by positivity)).1 (tooLong i))
  have mean : meanSize univ (fun x C => C ∈ W i x) ≤ (2 ^ s i * w i : ℕ) + w' i := by
    refine le_trans ?_ (add_le_add usual unusual)
    rw [meanSize, meanSize, meanSize, ← sum_add_distrib]
    refine sum_le_sum fun C _ => Pr_le_add fun x mem => (le_or_gt ..).imp_left fun short => ?_
    rwa [truncate, ite_eq_left ((length i x).trans (Nat.mul_le_mul_left _ short))]
  calc _ ≤ (2 ^ s i * (w i + w' i : ℕ) : ℝ) / 2 ^ (Φ i).k := by
        gcongr
        push_cast at mean ⊢
        linarith [le_mul_of_one_le_left (w' i).cast_nonneg (one_le_pow₀ (n := s i) (one_le_two (α := ℝ)))]
    _ = _ := by rw [← sum i, pow_add, mul_div_mul_left _ _ (by positivity)]

theorem Small.rare_lucky (h : Small Φ W) : Rare Φ (fun i => (Φ i).k) fun i x => ¬ Evades x (W i) :=
  RandomFrege.rare_lucky (s := 0) h.mem h.few (by simp) (by simp)

theorem Long.rare_lucky (h : Long Φ W) : Rare Φ (fun i => (Φ i).k - (Φ i).k / 4) fun i x => ¬ Evades x (W i) :=
  let ⟨_, few, length⟩ := h.length
  RandomFrege.rare_lucky h.mem few length fun _ => by omega

/-- Even a long list is unlikely to make a lucky guess. -/
theorem Long.unlikely (h : Long Φ W) : Unlikely Φ fun i x => ¬ Evades x (W i) := h.rare_lucky.weaken fun _ => by omega

end RandomFrege
