import TowerProofs.IdealCipher
/-! Two stages on an ideal primitive: a program, a uniform key, a second program. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs.Ideal
variable {Qy Ent α β W : Type} (I : Ideal Qy Ent)
theorem same {ω ω'} (A : OP Qy Ent α) : ∀ D, ω' ∈ I.con (I.log ω A D) → A.run (I.ans ω') = A.run (I.ans ω) ∧ I.log ω' A D = I.log ω A D := by
  induction A with
  | ret => exact fun _ _ => ⟨rfl, rfl⟩
  | ask q k ih => intro D m; simp only [OP.run, log, I.ans_gr _ _ _ (I.mem_con.1 m _ (I.sub_log ω (k _) (insert _ D) (mem_insert_self ..)))]; exact ih _ _ m
theorem log_card (ω) (A : OP Qy Ent α) : ∀ D, #(I.log ω A D) ≤ #D + (A.calls (I.ans ω)).length := by
  induction A with
  | ret => exact fun _ => le_rfl
  | ask q k ih => intro D; have := ih (I.ans ω q) (insert (I.ans ω q) D); have := card_insert_le (I.ans ω q) D; simp only [log, OP.calls, List.length_cons]; omega
theorem con_log (ω) (A : OP Qy Ent α) : ω ∈ I.con (I.log ω A ∅) := I.mem_con.2 (I.log_gr ω A ∅ nofun)
/-- a bound given each log that A can leave is a bound -/
theorem fib (f : I.Ω → Finset Ent) (c : ∀ ω, ω ∈ I.con (f ω)) (s : ∀ ω, ∀ ω' ∈ I.con (f ω), f ω' = f ω) {E : I.Ω → Prop} [DecidablePred E] {b : ℝ} (h : ∀ ω, (#{x ∈ I.con (f ω) | E x} : ℝ) ≤ b * #(I.con (f ω))) :
    (#{ω | E ω} : ℝ) ≤ b * Fintype.card I.Ω := by
  have e : ∀ ω, ({x | f x = f ω} : Finset _) = I.con (f ω) := fun ω => ext fun x => by simpa using ⟨fun y => y ▸ c x, s ω x⟩
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ.image f) fun _ _ => mem_image_of_mem _ (mem_univ _),
    card_eq_sum_card_fiberwise (s := univ) (f := f) (t := univ.image f) fun _ _ => mem_image_of_mem _ (mem_univ _), Nat.cast_sum, Nat.cast_sum, mul_sum]
  exact sum_le_sum (forall_mem_image.2 fun ω _ => by rw [filter_comm, e]; exact h ω)
theorem two [Fintype W] [Nonempty I.Ω] {R0 : Finset Ent → Prop} {R : α → W → Finset Ent → Prop} {M Q c : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (r0 : ¬ R0 ∅) (s0 : I.Step R0 M u v) (s : ∀ a κ, I.Step (R a κ) M u v)
    (k : ∀ D a, ¬ R0 D → ∃ S : Finset W, #S ≤ c * #D ∧ ∀ κ ∉ S, ¬ R a κ D) (q : Q + Q ≤ M) (A : OP Qy Ent α) (B : α → W → OP Qy Ent β) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q)
    (b : ∀ x κ ω, ((B x κ).calls (I.ans ω)).length ≤ Q) : ∑ κ, (#{ω | R (A.run (I.ans ω)) κ (I.log ω (B (A.run (I.ans ω)) κ) (I.log ω A ∅))} : ℝ) ≤
      ((Q * (2 * u) + Q ^ 2 * (2 * v)) * Fintype.card W + c * Q) * Fintype.card I.Ω := by
  have l : ∀ ω, #(I.log ω A ∅) ≤ Q := fun ω => (I.log_card ω A ∅).trans (by simpa using a ω)
  have h1 := I.bound hu hv s0 r0 (show _ ≤ M by simp; omega) A a
  rw [PrC_empty, Pr, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h1
  have h2 : ∑ κ, (#{ω | ¬ R0 (I.log ω A ∅) ∧ R (A.run (I.ans ω)) κ (I.log ω A ∅)} : ℝ) ≤ c * Q * Fintype.card I.Ω := by
    simp only [card_filter, Nat.cast_sum]; rw [sum_comm, mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun ω _ => ?_
    rw [← Nat.cast_sum, ← card_filter, ← Nat.cast_mul, Nat.cast_le]
    by_cases r : R0 (I.log ω A ∅); · simp [r]
    obtain ⟨S, p, n⟩ := k _ (A.run (I.ans ω)) r
    exact (card_le_card fun κ m => by_contra fun y => n κ y (mem_filter.1 m).2.2).trans (p.trans (Nat.mul_le_mul_left _ (l ω)))
  have h3 : ∀ κ, (#{ω | ¬ R (A.run (I.ans ω)) κ (I.log ω A ∅) ∧ R (A.run (I.ans ω)) κ (I.log ω (B (A.run (I.ans ω)) κ) (I.log ω A ∅))} : ℝ) ≤ (Q * (u + v * Q) + v * (Q ^ 2 / 2)) * Fintype.card I.Ω := fun κ =>
    I.fib _ (I.con_log · A) (fun ω _ m => (I.same A _ m).2) fun ω => by
      by_cases r : R (A.run (I.ans ω)) κ (I.log ω A ∅); · rw [filter_false_of_mem fun x m y => y.1 (by rwa [(I.same A _ m).1, (I.same A _ m).2]), card_empty, Nat.cast_zero]; positivity
      have := I.bound hu hv (s _ κ) r (show _ + Q ≤ M by have := l ω; omega) _ (b (A.run (I.ans ω)) κ)
      rw [PrC, div_le_iff₀ (by exact_mod_cast card_pos.2 ⟨_, I.con_log ω A⟩)] at this
      refine le_trans (Nat.cast_le.2 (card_le_card fun x m => ?_)) (this.trans ?_)
      · obtain ⟨m, -, y⟩ := mem_filter.1 m; exact mem_filter.2 ⟨m, by rwa [(I.same A _ m).1, (I.same A _ m).2] at y⟩
      have : (#(I.log ω A ∅) : ℝ) ≤ Q := by exact_mod_cast l ω
      gcongr
  refine (sum_le_sum (g := fun κ => (Q * (2 * u) + Q ^ 2 * (2 * v)) * Fintype.card I.Ω + (#{ω | ¬ R0 (I.log ω A ∅) ∧ R (A.run (I.ans ω)) κ (I.log ω A ∅)} : ℝ)) fun κ _ => ?_).trans ?_
  · refine le_trans ?_ (add_le_add (le_trans (add_le_add h1 (h3 κ)) (le_of_eq (by rw [card_empty]; push_cast; ring))) le_rfl)
    rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun ω m => ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_union, mem_filter, mem_univ, true_and] at m ⊢; tauto
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith
end TowerProofs.Ideal
