import ThreeXors.AnyPredicate.ToParities.ProjectingOneSample

/-! # Conditioning on distinct positions

A uniform element of a subset is a uniform element conditioned on that subset (`pr_subtype_mul_pr`). A uniform tuple of
k positions among 2^u has a repetition with probability at most k²/2^u (`pr_repeated_position_le`). An event that is
invariant under a common shift of all positions, such as distinctness, is independent of each single position
(`position_independent_of_shift_invariant`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- A uniform element of the subset D is a uniform element conditioned on D. -/
theorem pr_subtype_mul_pr {R : Type} [Finite R] [Nonempty R] (D : R → Prop) [Nonempty {a // D a}] (E : R → Prop) :
    (unif {a // D a}).pr (fun a => E a.1) * (unif R).pr D = (unif R).pr fun a => D a ∧ E a := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite {a // D a}
  have c (F : R → Prop) : #(univ.filter fun a : {a // D a} => F a.1) = #(univ.filter fun a => D a ∧ F a) := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine congrArg _ (Finset.ext fun a => ?_)
    rw [mem_image, mem_filter]
    exact ⟨fun ⟨b, hb, e⟩ => ⟨mem_univ _, e ▸ ⟨b.2, (mem_filter.1 hb).2⟩⟩,
      fun h => ⟨⟨a, h.2.1⟩, mem_filter.2 ⟨mem_univ _, h.2.2⟩, rfl⟩⟩
  have d : Fintype.card {a // D a} = #(univ.filter D) := by
    rw [← card_univ, ← card_image_of_injective _ Subtype.val_injective]
    refine congrArg _ (Finset.ext fun a => ?_)
    rw [mem_image, mem_filter]
    exact ⟨fun ⟨b, _, e⟩ => ⟨mem_univ _, e ▸ b.2⟩, fun h => ⟨⟨a, h.2⟩, mem_univ _, rfl⟩⟩
  have p : (0 : ℝ) < Fintype.card {a // D a} := Nat.cast_pos.2 Fintype.card_pos
  have q : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
  rw [pr_unif, pr_unif, pr_unif, c, ← d]
  field_simp

/-- An event is at least as likely within D as it is together with D. -/
theorem pr_and_le_pr_subtype {R : Type} [Finite R] [Nonempty R] (D : R → Prop) [Nonempty {a // D a}] (E : R → Prop) :
    ((unif R).pr fun a => D a ∧ E a) ≤ (unif {a // D a}).pr fun a => E a.1 := by
  rw [← pr_subtype_mul_pr]
  exact mul_le_of_le_one_right (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- The birthday bound for a tuple of k positions. -/
theorem pr_repeated_position_le {u k : ℕ} :
    ((unif (Hyperedge u k)).pr fun a => ¬Function.Injective a) ≤ k ^ 2 / 2 ^ u := by
  have h := pr_not_injective (ι := Fin k) (A := V u)
  have cu : Fintype.card (V u) = 2 ^ u := by simp
  rw [cu, Fintype.card_fin] at h
  push_cast at h
  exact h

/-- An event that is invariant under a common shift of all positions is independent of each position. -/
theorem position_independent_of_shift_invariant {u : ℕ} {I : Type} [Finite I] (D : (I → V u) → Prop)
    (hD : ∀ a c, D (fun l => a l + c) ↔ D a) (i : I) (v : V u) :
    ((unif (I → V u)).pr fun a => a i = v ∧ D a) = 1 / 2 ^ u * (unif (I → V u)).pr D := by
  -- A uniform shift keeps the tuple uniform.
  have l : (law fun p : V u × (I → V u) => fun l => p.2 l + p.1) = unif (I → V u) :=
    law_prod_const fun c => law_add_right (Ω := I → V u) fun _ => c
  have cu : Fintype.card (V u) = 2 ^ u := by simp
  -- For a fixed tuple, it makes position i uniform and does not affect D.
  have one (a : I → V u) :
      ((unif (V u)).pr fun c => a i + c = v ∧ D fun l => a l + c) = 1 / 2 ^ u * if D a then 1 else 0 := by
    have e : (fun c => a i + c = v ∧ D fun l => a l + c) = fun c => D a ∧ a i + c = v :=
      funext fun c => propext ⟨fun h => ⟨(hD a c).1 h.2, h.1⟩, fun h => ⟨h.2, (hD a c).2 h.1⟩⟩
    have f := pr_eq_of_unif (law_add_left (a i)) v
    rw [cu] at f
    push_cast at f
    rw [e, pr_const_and_eq_mul, f]
  refine (congrArg (fun μ : Law (I → V u) => μ.pr fun a => a i = v ∧ D a) l).symm.trans ?_
  show ((law fun p : V u × (I → V u) => fun l => p.2 l + p.1).pr fun a => a i = v ∧ D a) = _
  rw [law_prod', Law.pr_bind]
  refine (congrArg (unif (I → V u)).ex (funext one)).trans ?_
  rw [Law.ex_const_mul, ← Law.pr_eq]

/-- Distinctness is such an event. -/
theorem injective_shifted_tuple_iff {u : ℕ} {I : Type} (a : I → V u) (c : V u) :
    Function.Injective (fun l => a l + c) ↔ Function.Injective a :=
  ⟨fun h _ _ e => h (congrArg (· + c) e), fun h _ _ e => h (add_right_cancel e)⟩

end DistinctPositions
