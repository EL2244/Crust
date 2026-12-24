import Bisection.Rule.Branch

/-! # Bounds on the messages (Section 7.4)

A vertex that hears more in favor of a color never says less in favor of it. So if all messages start as unfavorable to
the color `c` as possible, they stay less favorable than the true ones. This gives the paper's `L` for red and the
`-U` of Appendix A for blue, and it takes the place of the paper's parameter `η`. -/

namespace Bisection

/-- A lower bound for how much a branch favors the color `c`, from the labels in its first `k` levels. -/
def favor (c : Bool) : ℕ → Branch → ℤ
  | 0, _ => -5
  | k + 1, t => Ψ ((t []).seenBy c) (favor c k (t.child false)) (favor c k (t.child true))

/-- A vertex that hears more in favor of red never says less in favor of red. -/
theorem Ψ_mono (l : Label) {a a' b b' : ℤ} (ha : a ≤ a') (hb : b ≤ b') : Ψ l a b ≤ Ψ l a' b' := by
  cases l <;> simp only [Ψ] <;> omega

/-- A red vertex stays red if it hears more in favor of red. -/
theorem colorOf_mono (l : Label) {a a' b b' m m' : ℤ} (ha : a ≤ a') (hb : b ≤ b') (hm : m ≤ m') :
    colorOf l a b m = true → colorOf l a' b' m' = true := by
  have edges : [a + Ψ l b m, b + Ψ l a m, m + Ψ l a b].countP (0 < ·) ≤
      [a' + Ψ l b' m', b' + Ψ l a' m', m' + Ψ l a' b'].countP (0 < ·) := by
    have red {s s' : ℤ} (h : s ≤ s') : (if 0 < s then 1 else 0 : ℕ) ≤ if 0 < s' then 1 else 0 := by
      split <;> split <;> omega
    simp only [List.countP_cons, decide_eq_true_eq]
    exact add_le_add (add_le_add (add_le_add le_rfl (red (add_le_add hm (Ψ_mono l ha hb))))
      (red (add_le_add hb (Ψ_mono l ha hm)))) (red (add_le_add ha (Ψ_mono l hb hm)))
  cases l with
  | pinnedBlue | pinnedRed => exact id
  | blue | red => exact fun h => decide_eq_true ((of_decide_eq_true h).trans edges)

theorem Ψ_range (l : Label) (a b : ℤ) : -5 ≤ Ψ l a b ∧ Ψ l a b ≤ 5 := by
  cases l <;> simp only [Ψ] <;> omega

theorem message_range (ℓ : Vertex → Label) (k : ℕ) (u : Vertex) (i : Fin 3) :
    -5 ≤ message ℓ k u i ∧ message ℓ k u i ≤ 5 := by
  cases k
  · simp [message]
  · exact Ψ_range ..

theorem Ψ_seenBy (c : Bool) (l : Label) (a b : ℤ) :
    Ψ (l.seenBy c) (seenBy c a) (seenBy c b) = seenBy c (Ψ l a b) := by
  cases c <;> cases l <;> simp [Ψ, Label.seenBy, seenBy]

theorem favor_range (c : Bool) (k : ℕ) (t : Branch) : -5 ≤ favor c k t ∧ favor c k t ≤ 5 := by
  cases k
  · simp [favor]
  · exact Ψ_range ..

/-- The bound improves with every round. -/
theorem favor_mono (c : Bool) {k j : ℕ} (h : k ≤ j) (t : Branch) : favor c k t ≤ favor c j t := by
  induction k generalizing j t with
  | zero => exact (favor_range c j t).1
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact Ψ_mono _ (ih (by omega) _) (ih (by omega) _)

/-- From round `k` on, the true message favors `c` by at least `favor c k`. -/
theorem favor_le_message (c : Bool) (ℓ : Vertex → Label) {k j : ℕ} (h : k ≤ j) (u : Vertex) (i : Fin 3) :
    favor c k (branch ℓ u i) ≤ seenBy c (message ℓ j u i) := by
  induction k generalizing j u i with
  | zero =>
    have := message_range ℓ j u i
    simp only [favor, seenBy]
    split <;> omega
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [message, ← Ψ_seenBy]
    exact Ψ_mono _ (ih (by omega) _ _) (ih (by omega) _ _)

@[fun_prop] theorem measurable_favor (c : Bool) (k : ℕ) : Measurable (favor c k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have top : Measurable fun t : Branch => t [] := measurable_pi_apply _
    exact (Measurable.of_discrete (f := fun q : Label × ℤ × ℤ => Ψ (q.1.seenBy c) q.2.1 q.2.2)).fun_comp
      (top.prodMk ((ih.comp (Branch.measurable_child false)).prodMk (ih.comp (Branch.measurable_child true))))

end Bisection
