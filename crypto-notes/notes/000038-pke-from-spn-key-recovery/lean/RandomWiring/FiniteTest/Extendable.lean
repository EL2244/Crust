import RandomWiring.Trees.Rules

/-!
# Four words that extend to every large tree

The condition (Quartets) says that any four words at any port are *extendable*. There are finitely many of these, so one
radius serves for all that are extendable, and the rules for trees can be stated without a radius.
-/

namespace RandomWiring
open Filter Function

variable {F : Type} [Words F] {a : ℕ}

/-! ## Paired words -/

theorem Paired.of_factorsThrough {α β : Type} {σ : Fin 4 → α} {τ : Fin 4 → β} (paired : Paired σ)
    (determined : τ.FactorsThrough σ) : Paired τ :=
  have both {i j k l : Fin 4} (same : σ i = σ j ∧ σ k = σ l) : τ i = τ j ∧ τ k = τ l :=
    ⟨determined same.1, determined same.2⟩
  Or.imp both (Or.imp both both) paired

theorem Paired.map {α β : Type} {σ : Fin 4 → α} (paired : Paired σ) (φ : α → β) : Paired fun i => φ (σ i) :=
  paired.of_factorsThrough fun _ _ same => congrArg φ same

theorem Paired.sum_eq_zero {σ : Fin 4 → F} (paired : Paired σ) : ∑ i, σ i = 0 := by
  rw [Fin.sum_univ_four]
  grind [Paired]

/-- Paired words have at most two values. -/
theorem Paired.two_values {α : Type} {σ : Fin 4 → α} (paired : Paired σ) :
    ∃ (f : Fin 4 → Fin 2) (φ : Fin 2 → α), ∀ i, σ i = φ (f i) := by
  obtain ⟨first, second⟩ | ⟨first, second⟩ | ⟨first, second⟩ := paired
  · exact ⟨![0, 0, 1, 1], ![σ 1, σ 3], fun | 0 => first | 1 => rfl | 2 => second | 3 => rfl⟩
  · exact ⟨![0, 1, 0, 1], ![σ 2, σ 3], fun | 0 => first | 1 => second | 2 => rfl | 3 => rfl⟩
  · exact ⟨![0, 1, 1, 0], ![σ 3, σ 2], fun | 0 => first | 1 => second | 2 => rfl | 3 => rfl⟩

/-- If four words have the sum zero and two of them are equal, then so are the other two. -/
theorem paired_or_injective {σ : Fin 4 → F} (sum : ∑ i, σ i = 0) : Paired σ ∨ Injective σ := by
  rw [Fin.sum_univ_four] at sum
  have either : Paired σ ∨ [σ 0, σ 1, σ 2, σ 3].Nodup := by grind [Paired]
  exact either.imp_right List.nodup_ofFn.1

/-! ## Rules for extendable words -/

/-- On every large tree with the root port `p`, there are four configurations that have the words `σ` at the root and
are paired at each leaf port. -/
def Extendable (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (p : Port a) (σ : Fin 4 → F) : Prop :=
  ∃ t, ExtendableAt S M Paired t p σ

theorem exists_radius (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) :
    ∃ t, ∀ p σ, Extendable S M p σ → ExtendableAt S M Paired t p σ := by
  refine Eventually.exists (f := atTop) (eventually_all.2 fun p => eventually_all.2 fun σ => ?_)
  exact eventually_imp_distrib_left.2 fun ⟨t, extend⟩ => (eventually_ge_atTop t).mono fun _ => extend.mono

variable {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} {p : Port a} {σ : Fin 4 → F}

theorem Paired.extendable (mds : IsMDS M) (paired : Paired σ) : Extendable S M p σ :=
  ⟨0, Produces.of_leaf (f := σ) mds (fun _ => paired.of_factorsThrough) p σ fun _ _ same => same⟩

/-- The root node may pass the task on to its neighbours. -/
theorem Extendable.of_node (node : ∀ (key : Port a → F) (far : Port a → Fin a), NodeExtends M p σ fun q τ =>
    Extendable S M (opposite q (far q)) fun i => across S (key q) q (τ i)) : Extendable S M p σ := by
  obtain ⟨t, radius⟩ := exists_radius S M
  exact ⟨t + 1, .of_node fun key far => (node key far).mono fun _ _ _ => radius _ _⟩

/-- Four configurations may be reordered and repeated. They then have at most two values at each leaf port. -/
theorem Extendable.comp (extendable : Extendable S M p σ) (π : Fin 4 → Fin 4)
    (two_values : ∀ q (f : Fin 4 → Fin 2) (φ : Fin 2 → F), Extendable S M q fun i => φ (f i)) :
    Extendable S M p fun i => σ (π i) := by
  obtain ⟨t, radius⟩ := exists_radius S M
  obtain ⟨s, extend⟩ := extendable
  refine ⟨t + s + 1, .of_trees fun T => (extend _ s.lt_succ_self T).comp π fun τ paired q ρ determined => ?_⟩
  obtain ⟨f, φ, values⟩ := paired.two_values
  obtain rfl := funext values
  obtain ⟨ψ, rfl⟩ := (factorsThrough_iff ρ).1 determined
  exact radius _ _ (two_values q (fun i => f (π i)) fun b => ψ (φ b))

/-- The key word of a wire only shifts the word before or after the S-box. -/
theorem across_eq_shift (S : Equiv.Perm F) (key : F) (q : Port a) :
    ∃ before after, ∀ x, across S key q x = across S 0 q (x + before) + after := by
  obtain j | i := q
  · exact ⟨0, key, by simp [across]⟩
  · exact ⟨key, 0, by simp [across]⟩

theorem across_injective (S : Equiv.Perm F) (key : F) (q : Port a) : Injective (across S key q) := by
  obtain j | i := q
  · exact fun x y same => S.symm.injective (add_right_cancel same)
  · exact fun x y same => add_right_cancel (S.injective same)

end RandomWiring
