import BeyondAlekhnovich.Conventions.Sums

/-!
# Changing the list or the noise of a noisy combination
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {A κ V : Type} [Fintype κ] [AddCommGroup V] [Module F2 V]

/-- The noise may be drawn first. -/
theorem noisy_eq_noise_bind (lists : Law (κ → V)) (noise : Law V) :
    noisy lists noise = noise.bind fun E => (lists.prod (unif (κ → F2))).map fun p => (p.1, combine p.1 p.2 + E) :=
  Law.ext' fun φ => (lists.prod (unif (κ → F2))).ex_comm noise fun p E => φ (p.1, combine p.1 p.2 + E)

theorem bind_noisy (lists : Law (κ → V)) (ρ : Law A) (noise : A → Law V) :
    (ρ.bind fun a => noisy lists (noise a)) = noisy lists (ρ.bind noise) := by
  simp only [noisy_eq_noise_bind, Law.bind_bind]

end

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [hV : PolySpace V]
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] [PolyCard κ] {lists lists' : ∀ n, Law (κ n → V n)} {noise noise' : ∀ n, Law (V n)}

theorem indist_add_law (h : Indistinguishable noise noise') (ν : ∀ n, Law (V n)) :
    Indistinguishable (fun n => noise n + ν n) fun n => noise' n + ν n :=
  have := hV.linear
  h.bind_map ν (f := fun _ a b => a + b) fun _ => polySize_of_affine fun _ => .add .id (.const _)

theorem indist_smul_law (h : Indistinguishable noise noise') (a : ℕ) :
    Indistinguishable (fun n => n ^ a • noise n) fun n => n ^ a • noise' n := by
  have := hV.linear
  have sums := (h.iid _ (PolyCard.card fun n => Fin (n ^ a))).map (f := fun n x => ∑ i, x i)
    (polySize_of_affine fun _ => .sum _ fun i => .apply i)
  simpa only [← card_smul_law, Fintype.card_fin] using sums

theorem indist_noisy_lists (h : Indistinguishable lists lists') (noise : ∀ n, Law (V n)) :
    Indistinguishable (fun n => noisy (lists n) (noise n)) fun n => noisy (lists' n) (noise n) :=
  have := hV.linear
  h.bind_map (fun n => (unif (κ n → F2)).prod (noise n)) (f := fun _ T p => (T, combine T p.1 + p.2)) fun _ =>
    polySize_of_affine fun _ => .prodMk .id (.add (.sum _ fun i => .const_smul _ (.apply i)) (.const _))

theorem indist_noisy_noise (lists : ∀ n, Law (κ n → V n)) (h : Indistinguishable noise noise') :
    Indistinguishable (fun n => noisy (lists n) (noise n)) fun n => noisy (lists n) (noise' n) := by
  have := hV.linear
  simp only [noisy_eq_noise_bind]
  exact h.bind_map (fun n => (lists n).prod (unif (κ n → F2))) (f := fun _ E p => (p.1, combine p.1 p.2 + E)) fun _ =>
    polySize_of_affine fun _ => .prodMk (.const _) (.add (.const _) .id)

variable [∀ n, Finite (V n)]

theorem Hides.of_indist_lists (h : Hides lists noise) (e : Indistinguishable lists' lists) : Hides lists' noise :=
  LooksUniformGiven.congr h (indist_noisy_lists e noise)

theorem Hides.of_indist_noise (h : Hides lists noise) (e : Indistinguishable noise' noise) : Hides lists noise' :=
  LooksUniformGiven.congr h (indist_noisy_noise lists e)

omit hV [PolyCard κ] in
/-- If adding a fixed vector to the noise cannot be noticed, then neither can adding a uniform one. -/
theorem Hides.of_shifts (h : ∀ K : ∀ n, V n,
    Indistinguishable (fun n => noisy (lists n) (noise n)) fun n => noisy (lists n) ((noise n).map (· + K n))) :
    Hides lists noise := by
  refine LooksUniformGiven.of_indist (ρ := lists) ((Indistinguishable.of_eq fun n => (Law.bind_const (unif (V n)) _).symm).trans
    ((Indistinguishable.bind (fun n => unif (V n)) (f := fun n _ => noisy (lists n) (noise n))
      (g := fun n K => noisy (lists n) ((noise n).map (· + K))) fun K _ => h K).trans (.of_eq fun n => Law.ext' fun φ => ?_)))
  have uniform (T : κ n → V n) (c : V n) : ((unif (V n)).ex fun K => φ (T, c + K)) = (unif (V n)).ex fun K => φ (T, K) :=
    ex_unif_comp (law_add_left c) fun K => φ (T, K)
  refine Eq.trans ?_ (((unif (V n)).ex_comm (noisy (lists n) (noise n)) fun K x => φ (x.1, x.2 + K)).trans ?_)
  · simp only [noisy, Law.ex_bind, Law.ex_map, add_assoc]
  · simp only [noisy, Law.ex_bind, Law.ex_map, uniform, Law.ex_const, Law.ex_prod]

omit hV [PolyCard κ] in
/-- With a uniform list, the whole pair is pseudorandom. -/
theorem Hides.looksUniform (h : Hides (fun n => unif (κ n → V n)) noise) :
    LooksUniform fun n => noisy (unif (κ n → V n)) (noise n) :=
  Indistinguishable.trans h (.of_eq fun _ => Law.ext' fun φ => by
    simp only [noisy, Law.ex_prod, Law.ex_bind, Law.ex_map, Law.ex_const, ex_unif_pair])

/-- More noise hides at least as well. -/
theorem Hides.more_noise (h : Hides lists noise) (ν : ∀ n, Law (V n)) : Hides lists fun n => noise n + ν n := by
  have := hV.linear
  refine (LooksUniformGiven.bind ν (μ := fun n e => (noisy (lists n) (noise n)).map fun x => (x.1, x.2 + e))
    fun e _ => LooksUniformGiven.transform h (fun _ T => T) (fun n _ => e n) (fun _ => .id)
      (fun _ => degLE_of_affine .id) (fun _ => .const _) (.of_forall fun _ => Function.surjective_id)).of_eq
    fun n => Law.ext' fun φ => ?_
  simp only [Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm (ν n)]
  simp only [noisy, Law.ex_bind, Law.ex_map, ex_add_law, add_assoc]

/-- Fresh uniform entries may be appended to a uniform list and to the secret. -/
theorem Hides.longer {κ' : ℕ → Type} [∀ n, Fintype (κ' n)] [PolyCard κ'] (h : Hides (fun n => unif (κ n → V n)) noise)
    (le : ∀ᶠ n in atTop, Fintype.card (κ n) ≤ Fintype.card (κ' n)) : Hides (fun n => unif (κ' n → V n)) noise := by
  have := hV.linear
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ n, r n = Fintype.card (κ' n) - Fintype.card (κ n) := ⟨_, fun _ => rfl⟩
  have e (n : ℕ) : κ' n ↪ κ n ⊕ Fin (r n) :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_sum, Fintype.card_fin, hr]; omega)).some
  refine (LooksUniformGiven.bind (fun n => unif ((Fin (r n) → V n) × Str (r n)))
    (μ := fun n p => (noisy (unif (κ n → V n)) (noise n)).map fun x =>
      (fun i => Sum.elim x.1 p.1 (e n i), x.2 + combine p.1 p.2))
    fun p _ => LooksUniformGiven.transform h (fun n T i => Sum.elim T (p n).1 (e n i)) (fun n _ => combine (p n).1 (p n).2)
      (fun _ => .id) (fun n => degLE_of_affine (.pi fun i => (IsAffine.apply (e n i)).comp (affine_sumElim .id (.const _))))
      (fun _ => .const _) (.of_forall fun _ => Function.surjective_id)).congr
    (.of_eventuallyEq (le.mono fun n le => Law.ext' fun φ => ?_))
  let E := Equiv.ofBijective (e n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨(e n).injective, by rw [Fintype.card_sum, Fintype.card_fin, hr]; omega⟩)
  have split (M : Type) [Finite M] [Nonempty M] (ψ : (κ' n → M) → ℝ) : (unif (κ' n → M)).ex ψ =
      (unif (Fin (r n) → M)).ex fun y => (unif (κ n → M)).ex fun x => ψ fun i => Sum.elim x y (e n i) := by
    rw [← ex_unif_equiv ((Equiv.sumArrowEquivProdArrow _ _ M).symm.trans (E.symm.arrowCongr (.refl M))), ex_unif_pair,
      Law.ex_comm]
    rfl
  have sum (T : κ n → V n) (T' : Fin (r n) → V n) (s s') :
      combine (fun i => Sum.elim T T' (e n i)) (fun i => Sum.elim s s' (e n i)) = combine T s + combine T' s' :=
    (E.sum_comp fun i => Sum.elim s s' i • Sum.elim T T' i).trans (Fintype.sum_sum_type _)
  simp only [noisy, Law.ex_bind, Law.ex_map, ex_unif_pair, split, sum]
  refine Law.ex_congr _ fun T' => (Law.ex_comm ..).trans (Law.ex_congr _ fun s' => ?_)
  simp only [add_right_comm _ (combine T' s')]

end BeyondAlekhnovich
