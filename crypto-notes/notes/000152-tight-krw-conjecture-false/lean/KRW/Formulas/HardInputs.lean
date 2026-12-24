import KRW.Formulas.Amplification
import KRW.Formulas.Indistinguishable
import Shared.Probability.Duality.Minimax

/-! # Every costly function is hard on average (Lemma 13.1) -/

noncomputable section

namespace KRW

open Complexity

/-- **Lemma 13.1.** By the minimax theorem, either some law makes all cheap formulas err often, or a random cheap formula is
usually right on every input. In the second case the function itself would be cheap. -/
theorem exists_hard_inputs : ∃ C : ℕ, ∀ (M : Measure) (ι : Type) [Finite ι] (F : BoolFn ι) (k d : ℝ), 1 ≤ k →
    lg (Nat.card ι) ≤ k → d + C * k ≤ M.of F →
    ∃ μ : Law (ι → Bool), ∀ q, M.Decides d q → (μ.pr fun x => q x ↔ F x = true) ≤ 9 / 16 := by
  classical
  obtain ⟨C, amplify⟩ := amplification
  refine ⟨5 * C + 1, fun M ι _ F k d hk hι costly => ?_⟩
  have := Fintype.ofFinite ι
  rcases minimax_on (Finset.univ : Finset (ι → Bool)) Finset.univ_nonempty (M.Decides d)
    (fun x q => if (q x ↔ F x = true) then 1 else 0) (9 / 16) with ⟨μ, -, hard⟩ | ⟨H, cheap, usually⟩
  · exact ⟨μ, fun q hq => (μ.pr_eq _).trans_le (hard q hq)⟩
  have bias : 1 / ((Nat.card ι + 2 ^ 4 : ℕ) : ℝ) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 16 _)
  have decides := amplify M _ _ id (F · = true) H (Nat.card ι + 2 ^ 4) d (by omega)
    (by simpa using Nat.pow_le_pow_right two_pos (Nat.le_add_right (Fintype.card ι) 16)) cheap fun x => by
      have := (usually x (Finset.mem_univ x)).trans_eq (H.pr_eq _).symm
      simp only [id, forall_eq]
      linarith
  have size : lg (Nat.card ι + 2 ^ 4) ≤ 5 * k :=
    (lg_add_le (d := 4 * k) (by linarith) (by rw [lg_two_pow]; push_cast; linarith)).trans (by linarith)
  push_cast at costly
  linarith [Measure.of_le_iff.2 decides, mul_le_mul_of_nonneg_left size C.cast_nonneg]

/-- If no cheap formula predicts `p`, then none can tell the inputs that satisfy `p` from the others. -/
theorem hardOnAverage_of_unpredictable {α : Type} [Bits α] {M : Measure} {d : ℝ} {p : α → Prop} {μ : Law α} (hd : 0 ≤ d)
    (hard : ∀ q, M.Decides d q → (μ.pr fun x => q x ↔ p x) ≤ 9 / 16) : M.HardOnAverage d (1 / 4) (fun _ => True) p := by
  have yes : μ.pr p ≤ 9 / 16 := by simpa using hard _ (.const hd True)
  have no : (μ.pr fun x => ¬ p x) ≤ 9 / 16 := by simpa using hard _ (.const hd False)
  have total := μ.pr_not p
  refine ⟨fun b => if b then μ.cond p else μ.cond fun x => ¬ p x, ?_, fun q hq => ?_⟩
  · rintro (_ | _) x hx <;> simpa using ((Law.mem_support_cond (by linarith)).1 hx).2
  have wrong := μ.pr_le_add (E := fun x => ¬ (q x ↔ p x)) (F := fun x => p x ∧ ¬ q x) (G := fun x => ¬ p x ∧ q x) (by tauto)
  rw [μ.pr_not, ← μ.pr_mul_pr_cond, ← μ.pr_mul_pr_cond] at wrong
  change (μ.cond p).pr q - (μ.cond fun x => ¬ p x).pr q ≤ _
  linarith [hard q hq, (μ.cond p).pr_not q, mul_le_mul_of_nonneg_right yes ((μ.cond p).pr_nonneg fun x => ¬ q x),
    mul_le_mul_of_nonneg_right no ((μ.cond fun x => ¬ p x).pr_nonneg q)]

end KRW
