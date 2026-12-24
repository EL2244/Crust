import Proof.GameShares
/-! Step from its parts. -/
namespace ReadStatement
variable {V : Validator}
theorem step_of (w : World) (i : InStep V) (f : FoldStep) (o : OutStep V) (a : AccModel V) : Step V := fun P Q => by
  rcases le_total Q (2 ^ 120) with q | q
  · refine ((((w.2.1.or i).or f).or o).mono (u' := 1 / 2 ^ 120) (v' := 1 / 2 ^ 240) (B' := fun fl κ E C => ¬ (C.InjOn (cmp (E ·) · |>.1) ∧ ∀ y z, Acc V (cmp (E ·)) C κ fl y z → Gives V (cmp (E ·)) C fl y z))
      (fun fl κ E C n => by_contra fun g => n ?_) (by norm_num) (by norm_num) P Q q).trans_eq (by ring)
    simp only [not_or, not_not] at g; obtain ⟨⟨⟨j, i⟩, f⟩, o⟩ := g
    refine ⟨j, fun y z c => by_contra fun g => ?_⟩
    by_cases h : y.headD 0 < 3; swap; exact i ⟨j, y, z, h, c, g⟩
    obtain ⟨k, _, m, ⟨n, rfl, -, t, s⟩ | ⟨d, ks, _, p, q, r, s⟩⟩ := a _ _ _ _ _ _ h c
    · refine o ⟨j, k, n, z, m, t, fun ⟨v, x, u⟩ => g ⟨v, x, ?_⟩⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, rfl, -⟩ := t; exact s v u
    · exact f ⟨k, fun l => g ⟨[], by rw [d]; rfl, s (l.2 _ m _ _ p q r)⟩⟩
  · have : (2 ^ 120 : ℝ) ≤ Q := by exact_mod_cast q
    exact (Nat.cast_le.2 (Finite.card_subtype_le _)).trans (le_mul_of_one_le_left (by positivity) (le_add_of_le_of_nonneg ((one_le_div (by positivity)).2 this) (by positivity)))
end ReadStatement
