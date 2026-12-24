import ShortCollisions.MerkleDamgard.Sharing
import ShortCollisions.MerkleDamgard.ShortBlocks

/-!
# From the advantage to one online run

We guess the advice, shorten the blocks and fix the offline salts. The offline transcript is then light and helpful with probability
above `N ^ (-3 S)`, so it may also be assumed to have any typical property.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype

variable {N M S T B : ℕ} [NeZero N] [NeZero M]

/-- **Trading the advice for earlier runs.** To bound the advantage, bound the chance of a run without advice after offline runs
whose graph is typical. The runs have `3 T` queries, since they check their output, and a block is a pair of vertices. -/
theorem advantage_le_online (adm : Admissible N S T B) (sparse : S * (3 * T) ≤ N) {L b : ℝ} (hL : 4 * log N ≤ L) (hb : (N : ℝ)⁻¹ ≤ b)
    {P : (Fin N × (Fin N × Fin N) → Fin N) → (Fin N × (Fin N × Fin N) → Prop) → Prop}
    (graph : ∀ H H' G, (∀ x, G x → H' x = H x) → P H G → P H' G) (typical : Typically (Fin N) (Fin N × Fin N) S (3 * T) P)
    (online : ∀ (finder : Finder (Fin N × (Fin N × Fin N)) (Fin N) (Fin N) (3 * T) B)
      (off : Offline (randomFunction (Fin N × (Fin N × Fin N)) (Fin N)) S (3 * T) L),
      (∀ H, off.Lucky H → P H (off.runs.Reveals H)) → off.law.ex (finder.chance (construction _ _)) ≤ b) :
    (mdGame N M B).advantage S T ≤ 8 * b := by
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have x0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have x1 : (N : ℝ)⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) N16
  have hS := adm.advice_pos
  refine Game.advantage_le _ (by linarith) fun A => ?_
  obtain ⟨ε, success⟩ : ∃ ε, (mdGame N M B).success A = 4 * ε := ⟨(mdGame N M B).success A / 4, by ring⟩
  rcases le_total ε (N : ℝ)⁻¹ with small | large
  · linarith
  have ε0 : 0 < ε := x0.trans_le large
  -- Guess the advice and shorten the blocks. Each step costs a factor of two.
  obtain ⟨long, guessed⟩ := exists_finder_of_advice (fun H => H) (construction (Fin N) (Fin M)) adm.blocks_le A
    (by positivity : 0 ≤ 4 * ε) success.ge
  obtain ⟨finder, shortened⟩ := exists_short_blocks (S := S) (Short := Fin N × Fin N)
    (by simpa [sq] using Nat.mul_le_mul sparse sparse) long
  have moment : ε ^ S ≤ (unif _).ex fun H => finder.chance (construction _ _) H ^ S := by
    have : 2 * ε ^ S ≤ 2 ^ S * ε ^ S := by gcongr; exact le_self_pow₀ one_le_two (by omega)
    rw [← mul_pow] at this
    rw [show 4 * ε / 2 = 2 * ε by ring] at guessed
    linarith
  -- Fix offline salts for which the transcript is often light and helpful.
  obtain ⟨salts, often⟩ := exists_helpful_salts (randomFunction (Fin N × (Fin N × Fin N)) (Fin N)) finder.run
    (finder.Wins (construction _ _)) ε0 hS (fun _ _ _ => finder.wins_of_view_eq _) moment
    (fun H a => Light (fun ρ => finder.run (a ρ)) (3 * T) H) fun H => pr_all_and_le hS _ fun μ =>
      (pr_not_light_le (by simpa using adm.sixteen_le)
        (by simpa using (Nat.le_mul_of_pos_right S (by have := adm.blocks_pos.trans adm.blocks_le; omega)).trans sparse)
        (by simp [sq]) μ finder.run H).trans (by rw [card_fin]; linarith)
  -- Condition on the transcript being helpful and having the property `P`. That is still not too unlikely.
  let runs := offlineQueries (fun ρ => finder.run (salts ρ)) (3 * T)
  let Lucky (H) : Prop := P H (runs.Reveals H) ∧ ε / 2 ≤ (runs.given H).ex (finder.chance (construction _ _))
  have transfer {H H'} (same : runs.Same H H') (h : Lucky H) : Lucky H' := by
    refine ⟨?_, by rw [runs.determines_given H H' same]; exact h.2⟩
    rw [show runs.Reveals H' = runs.Reveals H from funext fun q => propext (same.reveals_iff q)]
    exact graph H H' _ (fun _ => same.of_reveals) h.1
  have likely : exp (-(S * L)) ≤ (unif _).pr Lucky := by
    have split := often.trans ((Law.pr_le_add _ (F := Lucky) fun H h => (em (P H (runs.Reveals H))).imp (⟨·, h.2⟩)
      fun bad => ⟨h.1, by rwa [← reveals_eq_edges]⟩).trans (add_le_add le_rfl (typical _ fun ρ => finder.run (salts ρ))))
    have rare : (N : ℝ)⁻¹ ^ (4 * S) ≤ ε ^ (S + 1) * 16⁻¹ :=
      (pow_le_pow_of_le_one x0.le (by linarith) (by omega : S + 1 + 1 ≤ 4 * S)).trans (by rw [pow_succ _ (S + 1)]; gcongr)
    have : exp (-(S * L)) ≤ (N : ℝ)⁻¹ ^ (4 * S) := by
      rw [← exp_log (pow_pos x0 _), exp_le_exp, log_pow, log_inv]
      push_cast
      nlinarith [(S.cast_nonneg : (0 : ℝ) ≤ S)]
    rw [card_fin] at split
    linarith [pow_pos ε0 (S + 1)]
  let off : Offline _ S (3 * T) L :=
    ⟨runs, Lucky, fun _ _ same => propext ⟨transfer (runs.same_equivalence.symm same), transfer same⟩, likely⟩
  have helpful : ε / 2 ≤ off.law.ex (finder.chance (construction _ _)) :=
    (off.law.const_le_ex_support fun H hH => (off.lucky_of_mem hH).2).trans (off.ex_given _).le
  linarith [online finder off fun _ h => h.1]

end ShortCollisions.MD
