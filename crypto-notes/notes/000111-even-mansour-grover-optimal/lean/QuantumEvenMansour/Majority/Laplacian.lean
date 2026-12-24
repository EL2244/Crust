import QuantumEvenMansour.Majority.Average

/-! # The rounds in which a function has seen some paths

The Laplacians of a set of paths in the different rounds are commuting projectors (Lemma 7.4). So a function splits into
orthogonal branches, each of which has seen these paths in a definite set of rounds. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open scoped BigOperators

theorem sum_powersetCard_insert {α : Type} [DecidableEq α] {T : Finset α} {c : α} (new : c ∉ T) (s : ℕ)
    (f : Finset α → ℝ) : ∑ A ∈ (insert c T).powersetCard (s + 1), f A =
      ∑ A ∈ T.powersetCard (s + 1), f A + ∑ A ∈ T.powersetCard s, f (insert c A) := by
  have without {s : ℕ} {A : Finset α} (h : A ∈ T.powersetCard s) : c ∉ A := fun hc => new ((mem_powersetCard.1 h).1 hc)
  rw [powersetCard_succ_insert new, sum_union, sum_image]
  · intro A hA B hB same
    rw [← erase_insert (without hA), same, erase_insert (without hB)]
  · refine disjoint_left.2 fun A hA hA' => ?_
    obtain ⟨B, -, rfl⟩ := mem_image.1 hA'
    exact without hA (mem_insert_self c B)

theorem isAction_twist {X : Type} {ℓ : ℕ} (c : Fin ℓ) : IsAction (twist (X := X) c) := ⟨twist_one c, twist_twist c⟩

variable {X : Type} [DecidableEq X] {ℓ : ℕ} {U : Finset X}

theorem laplacian_eq (c : Fin ℓ) (f : Layers ℓ X → ℝ) : laplacian U c f = f - average (twist c) U f := rfl

/-- A function that has not seen the paths in round `c` does not notice when they are reconnected there. -/
theorem twist_of_laplacian_eq_zero {c : Fin ℓ} {f : Layers ℓ X → ℝ} (unseen : laplacian U c f = 0) {σ : Perm X}
    (hσ : σ ∈ permsOfFinset U) (H : Layers ℓ X) : f (twist c σ H) = f H := by
  rw [laplacian_eq, sub_eq_zero] at unseen
  rw [unseen]
  exact (isAction_twist c).average_act hσ f H

theorem average_comm (c c' : Fin ℓ) (f : Layers ℓ X → ℝ) :
    average (twist c) U (average (twist c') U f) = average (twist c') U (average (twist c) U f) := by
  wlog le : (c : ℕ) ≤ c' generalizing c c'
  · exact (this c' c (by omega)).symm
  -- Moving a reconnection past one in an earlier round conjugates it.
  have move (σ τ : Perm X) (H : Layers ℓ X) : twist c σ (twist c' τ H) = twist c' (σ⁻¹ * τ * σ) (twist c σ H) := by
    funext i
    by_cases late : (c' : ℕ) < i
    · simp only [twist, late, le.trans_lt late, ite_true, mul_assoc, mul_inv_cancel_left]
    · simp only [twist, late, ite_false]
  funext H
  simp only [average_apply]
  refine Eq.trans (expect_congr rfl fun σ hσ => ?_) (expect_comm _ _ _)
  exact (expect_permsOfFinset_mul (inv_mem_permsOfFinset hσ) hσ _).symm.trans
    (expect_congr rfl fun τ _ => congrArg f (move σ τ H).symm)

theorem laplacian_average (c c' : Fin ℓ) (f : Layers ℓ X → ℝ) :
    laplacian U c (average (twist c') U f) = average (twist c') U (laplacian U c f) := by
  rw [laplacian_eq, laplacian_eq, map_sub, average_comm]

theorem laplacian_average_self (c : Fin ℓ) (f : Layers ℓ X → ℝ) : laplacian U c (average (twist c) U f) = 0 := by
  rw [laplacian_eq, sub_eq_zero]
  exact funext fun H => (average_of_fixed fun σ hσ => (isAction_twist c).average_act hσ f H).symm

theorem laplacian_comm (c c' : Fin ℓ) (f : Layers ℓ X → ℝ) :
    laplacian U c (laplacian U c' f) = laplacian U c' (laplacian U c f) := by
  simp only [laplacian_eq, map_sub]
  rw [average_comm c c', sub_sub_sub_comm]

@[simp] theorem laplacians_empty (f : Layers ℓ X → ℝ) : laplacians U ∅ f = f := by rw [laplacians, toList_empty]; rfl

theorem laplacians_insert {A : Finset (Fin ℓ)} {c : Fin ℓ} (new : c ∉ A) (f : Layers ℓ X → ℝ) :
    laplacians U (insert c A) f = laplacian U c (laplacians U A f) := by
  rw [laplacians, (toList_insert new).foldr_eq' (f := laplacian U) (fun a _ b _ g => laplacian_comm b a g) f,
    List.foldr_cons, laplacians]

theorem laplacians_average (A : Finset (Fin ℓ)) (c : Fin ℓ) (f : Layers ℓ X → ℝ) :
    laplacians U A (average (twist c) U f) = average (twist c) U (laplacians U A f) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert c' A new ih => rw [laplacians_insert new, laplacians_insert new, ih, laplacian_average]

theorem laplacians_laplacian (A : Finset (Fin ℓ)) (c : Fin ℓ) (f : Layers ℓ X → ℝ) :
    laplacians U A (laplacian U c f) = laplacian U c (laplacians U A f) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert c' A new ih => rw [laplacians_insert new, laplacians_insert new, ih, laplacian_comm]

theorem laplacians_mul {u : Layers ℓ X → ℝ} (fixed : ∀ c, ∀ σ ∈ permsOfFinset U, ∀ H, u (twist c σ H) = u H)
    (A : Finset (Fin ℓ)) (f : Layers ℓ X → ℝ) :
    laplacians U A (fun H => u H * f H) = fun H => u H * laplacians U A f H := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert c A new ih =>
    funext H
    rw [laplacians_insert new, laplacians_insert new, ih, laplacian_eq, laplacian_eq, Pi.sub_apply, Pi.sub_apply,
      average_mul (fixed c), mul_sub]

/-- Suppose that `Y` kills every function that has seen the paths `U` in fewer than `s` of the rounds `T`. Then it acts
only on the remaining branches, and the iterated Laplacians bound their weight. -/
theorem exists_seen_part [Fintype X] (T : Finset (Fin ℓ)) (s : ℕ) (Y : Operator (Layers ℓ X))
    (kills : ∀ g (seen : Finset (Fin ℓ)), #seen < s → (∀ c ∈ T, c ∉ seen → laplacian U c g = 0) → Y g = 0)
    (g : Layers ℓ X → ℝ) :
    ∃ h, Y g = Y h ∧ 𝔼 H : Layers ℓ X, h H ^ 2 ≤ ∑ A ∈ T.powersetCard s, 𝔼 H : Layers ℓ X, laplacians U A g H ^ 2 := by
  induction T using Finset.induction_on generalizing s Y g with
  | empty =>
    obtain _ | s := s
    · exact ⟨g, rfl, by simp⟩
    exact ⟨0, by rw [kills g ∅ (by simp) (by simp), map_zero], le_trans (b := 0) (by simp) (by positivity)⟩
  | insert c T new ih =>
    obtain _ | s := s
    · exact ⟨g, rfl, by simp⟩
    -- The branch that has not seen round `c`, and the branch that has.
    obtain ⟨h₁, same₁, small₁⟩ := ih (s + 1) (Y * average (twist c) U)
      (fun g seen few unseen => kills (average (twist c) U g) seen few fun c' hc' other => by
        obtain rfl | hc' := mem_insert.1 hc'
        · exact laplacian_average_self c' g
        · rw [laplacian_average, unseen c' hc' other, map_zero]) (average (twist c) U g)
    obtain ⟨h₂, same₂, small₂⟩ := ih s (Y * (1 - average (twist c) U))
      (fun g seen few unseen => kills (laplacian U c g) (insert c seen) ((card_insert_le _ _).trans_lt (by omega))
        fun c' hc' other => by
          rw [mem_insert, not_or] at other
          rw [laplacian_comm, unseen c' ((mem_insert.1 hc').resolve_left other.1) other.2, laplacian_eq, map_zero,
            sub_self]) (laplacian U c g)
    refine ⟨average (twist c) U h₁ + laplacian U c h₂, ?_, ?_⟩
    · have twice : average (twist c) U (average (twist c) U g) = average (twist c) U g :=
        (sub_eq_zero.1 (laplacian_average_self c g)).symm
      change Y (average (twist c) U (average (twist c) U g)) = Y (average (twist c) U h₁) at same₁
      change Y (laplacian U c (laplacian U c g)) = Y (laplacian U c h₂) at same₂
      rw [map_add, ← same₁, ← same₂, ← map_add]
      congr 1
      simp only [laplacian_eq, map_sub, twice, sub_self, sub_zero, add_sub_cancel]
    · rw [sum_powersetCard_insert new]
      refine ((isAction_twist c).pythagoras U h₁ h₂).trans_le (add_le_add
        (((isAction_twist c).expect_average_sq_le U h₁).trans (small₁.trans (sum_le_sum fun A _ => ?_)))
        (((isAction_twist c).expect_deviation_sq_le U h₂).trans (small₂.trans_eq (sum_congr rfl fun A hA => ?_))))
      · rw [laplacians_average]
        exact (isAction_twist c).expect_average_sq_le U _
      · rw [laplacians_laplacian, laplacians_insert fun hc => new ((mem_powersetCard.1 hA).1 hc)]

end QuantumEvenMansour.Majority
