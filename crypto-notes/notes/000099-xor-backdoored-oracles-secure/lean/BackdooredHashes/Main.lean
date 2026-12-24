import BackdooredHashes.Statements
import BackdooredHashes.Analysis.Comparison
import BackdooredHashes.OneBit.Reduction

/-!
# The main theorem

The simulator is in `Simulator`, and `simulator_fools` says that it works when all answers have one bit. What is left is
to choose the parameters and to allow longer answers.
-/

namespace BackdooredHashes

/-- With `n = q + ⌈log₂ (1 / ε)⌉`, we have `2 ^ (q - n) ≤ ε`. -/
theorem two_pow_le_mul_two_pow (q : ℕ) {ε : ℝ} (pos : 0 < ε) : 2 ^ q ≤ ε * 2 ^ (q + ⌈Real.logb 2 (1 / ε)⌉₊) := by
  rw [pow_add, mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀' pos).1 (Real.le_pow_natCeil_logb one_lt_two _))

/-- An advantage is never more than `1`, so for a large error any simulator will do. -/
theorem exists_fools_of_one_le (I : Type) [Finite I] (q : ℕ) {ε : ℝ} (large : 1 ≤ ε) :
    ∃ S : BitSimulator I Unit, S.budget () = 0 ∧ S.Fools () q ε := by
  let S : BitSimulator I Unit := ⟨fun _ _ => Law.pure (.ret (0, ())), fun _ => 0, by simp⟩
  have le_one (z d) : S.accepts z d () ≤ 1 := (S.accepts_mem z d ()).2
  exact ⟨S, rfl, fun d _ => (Law.ex_le_const _ (le_one · d)).trans
    (le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) large)⟩

/-- **Theorem 1.1.** -/
theorem xor_is_indifferentiable : XorIsIndifferentiable := by
  intro N m q ε pos lt_one
  have nonneg : 0 ≤ queryBound q ε := by unfold queryBound; positivity
  suffices ∃ (State : Type) (S : BitSimulator (Fin N × Fin m) State) (s : State),
      S.budget s ≤ queryBound q ε ∧ S.Fools s q (30 * ε) by
    obtain ⟨State, S, s, budget, fools⟩ := this
    obtain ⟨S', h⟩ := fools.exists_simulator
    exact ⟨S', fun D => ⟨fun d hd RO coins hc => ((h D).1 d hd RO coins hc).trans budget, (h D).2⟩⟩
  rcases le_or_gt ε (1 / 30) with small | large
  · have n_pos : 0 < ⌈Real.logb 2 (1 / ε)⌉₊ :=
      Nat.ceil_pos.2 (Real.logb_pos one_lt_two ((one_lt_div pos).2 lt_one))
    let P : Parameters := ⟨q + ⌈Real.logb 2 (1 / ε)⌉₊, ε, by omega, pos, small⟩
    exact ⟨_, simulator P, initial P, Nat.floor_le nonneg,
      simulator_fools P (Nat.le_add_right _ _) (two_pow_le_mul_two_pow q pos)⟩
  · obtain ⟨S, free, fools⟩ := exists_fools_of_one_le (Fin N × Fin m) q (ε := 30 * ε) (by linarith)
    exact ⟨_, S, (), by simpa [free] using nonneg, fools⟩

end BackdooredHashes
