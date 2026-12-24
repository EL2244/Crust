import TweakableRounds.Model.Universal

/-! # Showing that a layer is universal given a random variable (Section 5.2) -/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv

variable {X Tw Ω Ω' β β' U : Type} {w : ℕ} {δ : ℝ} {μ : Law Ω} {T : Ω → Layer Tw X w} {Y : Ω → β}

/-- The equations that a universal layer rarely satisfies. -/
inductive Coincidence : (Layer Tw X w → Prop) → Prop
  | collision {t x a t' x' a'} (ne : (t, x, a) ≠ (t', x', a')) : Coincidence fun T => T t x a = T t' x' a'
  | constant {t x a c} : Coincidence fun T => T t x a = c

theorem universal_iff {layer : Law (Layer Tw X w)} : Universal δ layer ↔ ∀ P, Coincidence P → layer.pr P ≤ δ := by
  refine ⟨fun h P hP => ?_, fun h => ⟨fun _ _ _ _ _ _ ne => h _ (.collision ne), fun _ _ _ _ => h _ .constant⟩⟩
  cases hP with
  | collision ne => exact h.collision _ _ _ _ _ _ ne
  | constant => exact h.constant ..

private theorem universalGiven_of_pr_le
    (h : ∀ y P, Coincidence P → (μ.pr fun a => Y a = y ∧ P (T a)) ≤ δ * μ.pr (Y · = y)) : UniversalGiven δ μ T Y :=
  fun y pos => universal_iff.2 fun P hP => by
    rw [Law.pr_map, Law.pr_cond pos, div_le_iff₀ pos]
    exact h y P hP

/-- The layer and the condition may be computed from an underlying key. -/
theorem universalGiven_map {ν : Law Ω'} {g : Ω' → Ω} :
    UniversalGiven δ (ν.map g) T Y ↔ UniversalGiven δ ν (fun k => T (g k)) fun k => Y (g k) := by
  simp only [UniversalGiven, Law.pr_map, Law.cond_map, Law.map_map]

/-- Only the joint law of the layer and the condition matters. -/
theorem UniversalGiven.of_map_eq {ν : Law Ω} (h : UniversalGiven δ ν T Y)
    (same : (μ.map fun a => (T a, Y a)) = ν.map fun a => (T a, Y a)) : UniversalGiven δ μ T Y :=
  have joint (μ : Law Ω) := universalGiven_map (δ := δ) (ν := μ) (g := fun a => (T a, Y a)) (T := Prod.fst) (Y := Prod.snd)
  (joint μ).1 (same ▸ (joint ν).2 h)

/-- The condition `Y` may be replaced by a function of `Y`. -/
theorem UniversalGiven.mono (h : UniversalGiven δ μ T Y) {Y' : Ω → β'} (decides : Y'.FactorsThrough Y) :
    UniversalGiven δ μ T Y' :=
  universalGiven_of_pr_le fun _ P hP => h.pr_and_le (fun _ => P) (fun a b e ha => ⟨(decides e).trans ha, id⟩)
    fun _ _ _ universal => universal_iff.1 universal P hP

/-- Among independent keys, it is enough that one key, which `Y` does not involve, makes the layer universal. -/
theorem universalGiven_pi {ι K : Type} [Finite ι] [DecidableEq ι] {keys : ι → Law K} {T : (ι → K) → Layer Tw X w}
    {Y : (ι → K) → β} (i : ι) (unseen : ∀ k a, Y (update k i a) = Y k)
    (universal : ∀ k, Universal δ ((keys i).map fun a => T (update k i a))) : UniversalGiven δ (Law.pi keys) T Y := by
  classical
  refine universalGiven_of_pr_le fun y P hP => ?_
  rw [Law.pr_pi_update _ i, (Law.pi keys).pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun k => ?_
  by_cases e : Y k = y
  · simpa [unseen, e] using universal_iff.1 (universal k) P hP
  · simp [unseen, e]

/-- A block has to take some value, so δ ≥ 1/N. -/
theorem UniversalGiven.one_div_card_le [Fintype X] (h : UniversalGiven δ μ T Y) (t : Tw) (x : Fin w → X) (a : Fin w) :
    1 / Fintype.card X ≤ δ := by
  obtain ⟨key, possible⟩ := μ.support_nonempty
  rw [div_le_iff₀' (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x a⟩))]
  simpa using Law.pr_exists_le_card_mul_const _ ((h _ (Law.pr_fiber_pos Y possible)).constant t x a)

/-! ## The user as a part of the tweak -/

variable [Finite U]

/-- Output blocks of different users are independent, so they are equal no more often than a block equals a constant. -/
theorem universal_users {keys : U → Law Ω} (h : ∀ user, Universal δ ((keys user).map T)) :
    Universal δ ((Law.pi keys).map fun key (t : U × Tw) => T (key t.1) t.2) where
  constant t x a c := (Law.pr_pi_apply keys t.1 fun k => T k t.2 x a = c).trans_le ((h t.1).constant t.2 x a c)
  collision := by
    classical
    rintro ⟨user, t⟩ x a ⟨user', t'⟩ x' a' ne
    rw [Law.pr_map, Law.pr_pi_update _ user]
    refine Law.ex_le_const _ fun key => ?_
    by_cases same : user' = user
    · subst same
      simpa using (h user').collision t x a t' x' a' (by simpa using ne)
    · simpa [update_of_ne same] using (h user).constant t x a (T (key user') t' x' a')

theorem UniversalGiven.users (h : UniversalGiven δ μ T Y) :
    UniversalGiven δ (μ.iid U) (fun key (t : U × Tw) => T (key t.1) t.2) fun key user => Y (key user) := by
  intro y pos
  obtain ⟨key, possible, rfl⟩ := Law.pr_pos_iff.1 pos
  have each (user : U) : 0 < μ.pr (Y · = Y (key user)) := Law.pr_fiber_pos Y (Law.mem_support_pi.1 possible user)
  simp only [funext_iff]
  rw [Law.pi_cond (μ := fun _ : U => μ) each]
  exact universal_users fun user => h _ (each user)

end TweakableRounds
