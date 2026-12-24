import Shared.Probability.Basic

/-! # Two arguments from symmetry -/

namespace OneWayActions
open Classical

/-- If a guess is the same for all the secrets `σ k x`, and there are at least `N` of these, then it gives the `code` of a
uniform secret with probability at most `1 / N`. -/
theorem pr_guess_le {X K Y : Type} [Finite X] [Nonempty X] [Finite K] (σ : K → Equiv.Perm X)
    (distinct : ∀ x, Function.Injective fun k => σ k x) {guess code : X → Y} (faithful : code.Injective)
    (blind : ∀ k x, guess (σ k x) = guess x) {N : ℝ} (pos : 0 < N) (many : N ≤ Nat.card K) :
    ((unif X).pr fun x => guess x = code x) ≤ 1 / N := by
  have := Fintype.ofFinite K
  rw [le_div_iff₀' pos]
  calc _ ≤ ∑ _k : K, (unif X).pr fun x => guess x = code x := by
        simpa using mul_le_mul_of_nonneg_right many (Law.pr_nonneg (unif X) fun x => guess x = code x)
    _ = ∑ k : K, (unif X).pr fun x => guess x = code (σ k x) := Finset.sum_congr rfl fun k _ => by
        simp only [← pr_unif_comp (law_bijective (σ k).bijective) fun x => guess x = code x, blind]
    _ ≤ 1 := by
        rw [← Law.ex_card_filter]
        exact Law.ex_le_const _ fun x => Nat.cast_le_one.2 <| Finset.card_le_one.2 fun k hk k' hk' =>
          distinct x (faithful ((Finset.mem_filter.1 hk).2.symm.trans (Finset.mem_filter.1 hk').2))

/-- Let an action pass to the classes `cls`. If two independent points usually have their classes in one orbit, then the
classes of `(x, g x)` are close to those of two independent points. -/
theorem close_of_one_orbit {G X Y : Type} [Group G] [Finite G] (act : G → X → X)
    (act_mul : ∀ g h x, act (g * h) x = act g (act h x)) (μ : Law X) (invariant : ∀ g, μ.map (act g) = μ) (cls : X → Y)
    (passes : ∀ g x x', cls x = cls x' → cls (act g x) = cls (act g x')) :
    Close ((μ.prod μ).pr fun x => ¬∃ g, cls (act g x.1) = cls x.2)
      (μ.bind fun x => law fun g => (cls x, cls (act g x))) ((μ.prod μ).map fun x => (cls x.1, cls x.2)) := by
  intro E
  -- The probability of the event when the second point is a random image of `x'`.
  let p (x x' : X) := (unif G).pr fun g => E (cls x, cls (act g x'))
  have real : (μ.bind fun x => law fun g => (cls x, cls (act g x))).pr E = (μ.prod μ).ex fun x => p x.1 x.1 := by
    simp only [Law.ex_prod, Law.ex_const]
    rfl
  have ideal : ((μ.prod μ).map fun x => (cls x.1, cls x.2)).pr E = (μ.prod μ).ex fun x => p x.1 x.2 := by
    rw [Law.pr_map, Law.pr_prod, Law.ex_prod]
    refine μ.ex_congr fun x => Eq.trans ?_ (Law.ex_comm (unif G) μ _)
    exact ((unif G).ex_const _).symm.trans <| Law.ex_congr _ fun g =>
      congrArg (Law.pr · fun x' => E (cls x, cls x')) (invariant g).symm
  rw [real, ideal, Law.pr_eq]
  refine Law.abs_ex_sub_le _ fun x => ?_
  by_cases related : ∃ g, cls (act g x.1) = cls x.2
  · obtain ⟨h, eq⟩ := id related
    have same : p x.1 x.1 = p x.1 x.2 := (pr_unif_comp (law_mul_right h) _).symm.trans <|
      Law.pr_congr _ fun g => by rw [act_mul, passes g _ _ eq]
    rw [ite_eq_right (not_not.2 related), same, sub_self, abs_zero]
  · rw [ite_eq_left related]
    exact abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

end OneWayActions
