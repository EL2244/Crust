import Garbling.Common.Conversation

/-!
# When nothing is heavy, the views are nearly independent

This is Lemma 6.2(b), the argument of Barak and Mahmoody. Draw the two views independently, and condition on their
holding no common query. If no query is then likely to be held, the condition was almost certain to be met, whatever one
of the views is.
-/

noncomputable section
namespace Garbling.Rejecting
open Classical

variable {V Q : Type} (holds : V → Q → Prop) (α : Party → Law V)

/-- The views hold no common query. -/
def Apart (a b : V) : Prop := Disjoint {q | holds a q} {q | holds b q}

/-- The probability that independent views are apart and that the view of `p` has the property `E`. -/
def jointly (p : Party) (E : V → Prop) : ℝ := (α p).ex fun a => if E a then (α p.other).pr (Apart holds a) else 0

variable {holds α}

theorem apart_comm {a b : V} : Apart holds a b ↔ Apart holds b a := disjoint_comm

theorem jointly_true_other (p : Party) : jointly holds α p.other (fun _ => True) = jointly holds α p fun _ => True := by
  simp only [jointly, ite_true, Party.other_other, Law.pr_eq]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun b => by rw [apart_comm]

theorem jointly_true (p p' : Party) : jointly holds α p' (fun _ => True) = jointly holds α p fun _ => True := by
  rcases p.eq_or_other p' with rfl | rfl
  · rfl
  · exact jointly_true_other p

theorem jointly_le_one (p : Party) (E : V → Prop) : jointly holds α p E ≤ 1 :=
  Law.ex_le_const _ fun a => by split_ifs; exacts [Law.pr_le_one _ _, zero_le_one]

/-- If every view is apart from the other with probability at least `c`, then the condition costs at most a factor
`c`. -/
theorem le_jointly {p : Party} {c : ℝ} (h : ∀ a ∈ (α p).support, c ≤ (α p.other).pr (Apart holds a)) (E : V → Prop) :
    (α p).pr E * c ≤ jointly holds α p E := by
  rw [Law.pr_eq, ← Law.ex_mul_const]
  exact Law.ex_mono_support _ fun a ha => by split_ifs <;> simp [h a ha]

theorem jointly_true_le (p : Party) (E : V → Prop) :
    jointly holds α p (fun _ => True) ≤ (α p).pr E + jointly holds α p (¬E ·) := by
  rw [Law.pr_eq, jointly, jointly, ← Law.ex_add]
  exact Law.ex_mono _ fun a => by by_cases h : E a <;> simp [h, Law.pr_le_one]

theorem jointly_le_sum (p : Party) {E : V → Prop} {s : Finset Q} (h : ∀ a, E a → ∃ q ∈ s, holds a q) :
    jointly holds α p E ≤ ∑ q ∈ s, jointly holds α p (holds · q) := by
  unfold jointly
  rw [← Law.ex_sum]
  refine Law.ex_mono _ fun a => ?_
  have nonneg : ∀ q ∈ s, 0 ≤ if holds a q then (α p.other).pr (Apart holds a) else 0 := fun q _ => by
    split_ifs; exacts [Law.pr_nonneg _ _, le_rfl]
  by_cases hE : E a
  · obtain ⟨q, hq, held⟩ := h a hE
    exact le_trans (by simp [hE, held]) (Finset.single_le_sum nonneg hq)
  · rw [ite_eq_right hE]; exact Finset.sum_nonneg nonneg

/-- Suppose that a view holds at most `n` queries, and that given that the views are apart, each query is held with
probability at most `η`. Then every view is apart from the other party's with probability at least `1 - 2nη`. -/
theorem nearly_independent {n : ℕ} {η : ℝ} (nonneg : 0 ≤ η) (small : n * η ≤ 1 / 2)
    (few : ∀ p, ∀ a ∈ (α p).support, ∃ s : Finset Q, s.card ≤ n ∧ ∀ q, holds a q → q ∈ s)
    (pos : ∀ p, 0 < jointly holds α p fun _ => True)
    (light : ∀ p q, jointly holds α p (holds · q) ≤ η * jointly holds α p fun _ => True) :
    ∀ p, ∀ a ∈ (α p).support, 1 - 2 * (n * η) ≤ (α p.other).pr (Apart holds a) := by
  intro p a ha
  -- Take the view `a₀`, of either party, that is least likely to be apart from the other.
  obtain ⟨⟨p₀, a₀⟩, mem, least⟩ := Finset.exists_min_image (Finset.univ.sigma fun p => (α p).support)
    (fun w => (α w.1.other).pr (Apart holds w.2)) ⟨⟨p, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, ha⟩⟩
  replace least (p a) (ha : a ∈ (α p).support) : (α p₀.other).pr (Apart holds a₀) ≤ (α p.other).pr (Apart holds a) :=
    least ⟨p, a⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, ha⟩)
  refine le_trans ?_ (least p a ha)
  obtain ⟨s, card, covers⟩ := few p₀ a₀ (Finset.mem_sigma.1 mem).2
  -- The views that meet `a₀` hold one of its queries, so they are rare among the pairs that are apart.
  have upper : jointly holds α p₀.other (¬Apart holds a₀ ·) ≤ n * η * jointly holds α p₀.other fun _ => True := by
    refine (jointly_le_sum (s := s) _ fun b hb => ?_).trans ((Finset.sum_le_sum fun q _ => light _ q).trans ?_)
    · exact (Set.not_disjoint_iff.1 hb).imp fun q both => both.imp_left (covers q)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mul_nonneg nonneg (pos _).le)
  -- But each of them is at least as likely as `a₀` to be apart from the other view.
  have lower := le_jointly (least p₀.other) (¬Apart holds a₀ ·)
  rw [Law.pr_not] at lower
  have total := jointly_true_le (holds := holds) (α := α) p₀.other (Apart holds a₀)
  have pos := pos p₀.other
  have nη : 0 ≤ n * η := mul_nonneg n.cast_nonneg nonneg
  generalize (α p₀.other).pr (Apart holds a₀) = c at *
  generalize (jointly holds α p₀.other fun _ => True) = Z at *
  have half : Z ≤ 2 * c := by nlinarith [mul_le_mul_of_nonneg_right small pos.le]
  have : (1 - c) * c ≤ 2 * (n * η) * c := by nlinarith [mul_le_mul_of_nonneg_left half nη]
  linarith [le_of_mul_le_mul_right this (by linarith)]

end Garbling.Rejecting
