import ApproximateObfuscation.Background.Machines

/-!
# Random examples of a function

A few random examples nearly determine a function with a short description, and anyone with oracle access can collect them.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- **Occam's razor.** It is unlikely that a hypothesis far from `f` fits `m` random examples. -/
theorem pr_far_fits_le {H X Y : Type} [Fintype H] [Finite X] [Nonempty X] (hypothesis : H → X → Y) (f : X → Y) {δ : ℝ}
    (hδ : δ ≤ 1) (m : ℕ) :
    ((unif (Fin m → X)).pr fun x => ∃ h, δ < distance (hypothesis h) f ∧ ∀ i, hypothesis h (x i) = f (x i)) ≤
      Fintype.card H * (1 - δ) ^ m := by
  refine Law.pr_exists_le_card_mul_const _ fun h => ?_
  by_cases far : δ < distance (hypothesis h) f
  · refine (Law.pr_mono _ fun _ => And.right).trans ((pr_unif_forall fun x => hypothesis h x = f x).trans_le ?_)
    rw [distance, Law.pr_not] at far
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) (by linarith) m
  · exact (Law.pr_eq_zero _ fun _ h => far h.1).trans_le (pow_nonneg (sub_nonneg.2 hδ) m)

/-- An oracle machine can collect random examples of its oracle, and give them to any efficient test, beside its own input. -/
theorem exists_machine_on_examples {α : Type} {e : α → Tree} {X : α → Type} [∀ p, Coded (X p)] {a b m : α → ℕ} (hX : Bounded e X)
    (ha : PTime e a) (hb : PTime e b) (hm : PTime e m) (T : ∀ p, X p × (Fin (m p) → Str (a p) × Str (b p)) → Law F2)
    (hT : PSample (ext e fun p => X p × (Fin (m p) → Str (a p) × Str (b p))) fun q => T q.1 q.2) :
    ∃ M : ∀ p, OracleMachine (X p) (Str (a p)) (Str (b p)), OracleMachine.Computed e M ∧
      ∀ p x O, (M p).accepts x O = (examples (m p) O).ex fun E => (T p (x, E)).pr (· = 1) := by
  obtain ⟨r, test, hr, htest, tests⟩ := hT.common (Z := fun _ _ => F2) (by ptime)
  obtain ⟨coins, draw, hcoins, hdraw, draws⟩ : PSample e fun p => unif ((Fin (m p) → Str (a p)) × Str (r p)) := by ptime
  let M (p : α) : OracleMachine (X p) (Str (a p)) (Str (b p)) :=
    { coins := coins p
      rounds := m p
      query v := orZero (draw p v.2.1).1 v.2.2.length
      output v := test p (v.1, fun i => ((draw p v.2.1).1 i, v.2.2.getD i 0)) (draw p v.2.1).2 }
  refine ⟨M, by constructor <;> dsimp only [M] <;> ptime, fun p x O => ?_⟩
  have answers (ρ) : (M p).answers x ρ O = (List.range (m p)).map fun i => O (orZero (draw p ρ).1 i) := by
    suffices ∀ (f : ℕ → Str (b p)) t, (fun l => l ++ [f l.length])^[t] [] = (List.range t).map f from
      this (fun i => O (orZero (draw p ρ).1 i)) _
    intro f t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [List.range_succ]
  simp only [examples, tests, ex_law, pr_law]
  refine Eq.trans (Law.pr_congr _ fun ρ => ?_)
    ((pr_unif_comp (draws p).symm fun c => test p (x, fun i => (c.1 i, O (c.1 i))) c.2 = 1).trans (pr_unif_prod _))
  rw [answers]
  simp [M, orZero]

end ApproximateObfuscation
