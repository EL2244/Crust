import RamSpace.LowerBound
import RamSpace.Programs.Operations

/-!
# Section 7.3: the lower bound for other machines

With long words, one step of a word RAM can run a Turing machine. So the diagonal language also needs almost linear space, and
every machine that is simulated in space `O(t^(2/3) · log² t)` needs time about `n^(3/2)` for it.
-/

namespace RamSpace

open Complexity Context Filter Shared

open Classical in
/-- Space `S` fits in one step, if a word has more than `S` bits. -/
theorem exists_ram_of_mem_DSPACE {K : Lang} {S : ℕ → ℕ} (h : K ∈ DSPACE S) :
    ∃ R : RAM, (∀ n, R.w n = S n + Nat.log 2 n + 2) ∧ R.Decides K fun _ => 1 := by
  obtain ⟨T, c, run⟩ := h
  have addresses (n) : n ≤ 2 ^ (S n + Nat.log 2 n + 2) :=
    (Nat.lt_pow_succ_log_self one_lt_two n).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  let M (x : List Bool) : Machine (S x.length + Nat.log 2 x.length + 2) :=
    .ofAnswers fun _ _ _ => .ofNat _ (2 * (decide (x ∈ K)).toNat + 1)
  refine ⟨⟨_, fun _ => Nat.le_add_left .., addresses, M, uniform_of_computes (fun _ => Nat.succ_pos _) addresses M ?_⟩,
    fun _ => rfl, fun x => ⟨0, one_pos, ?_, nofun, ?_⟩⟩
  · intro α Γ x u v k hx hw fits _ _
    have printed : Γ.Computes fun a => [decide (x a ∈ K)] := .of_machine (fun a => run (x a)) hx
      (((fits.of_le fun _ => by omega).const_mul c).add (.const c)) (.const 1)
    have answer : Γ.Computes fun a => decide (x a ∈ K) := printed.head?.getD (.const false)
    simp only [M, Machine.answer_ofAnswers]
    exact hw.wordOfNat fits ((Computes.const 2).mul answer.boolToNat).succ
  all_goals
    simp only [Machine.state_succ, M, Machine.ofAnswers, BitVec.getLsbD_ofNat]
    cases decide (x ∈ K) <;> simp <;> decide

/-- The diagonal language is not in space `n^θ` for any `θ < 1`. -/
theorem diagonal_notMem_DSPACE {S : ℕ → ℕ} {θ : ℝ} (nonneg : 0 ≤ θ) (lt : θ < 1) (small : ExponentAtMost S θ) :
    diagonal ∉ DSPACE S := fun mem => by
  obtain ⟨R, words, decides⟩ := exists_ram_of_mem_DSPACE mem
  obtain ⟨c, large⟩ := diagonal_hard decides
  have word : ExponentAtMost R.w θ := funext words ▸ (small.add (ExponentAtMost.id.log.mono nonneg)).add_const nonneg 2
  obtain ⟨n, le⟩ := (((exponent_spaceBound (.const 1) le_rfl word).const_mul c).eventually_le (β := 1) (by linarith)).exists
  rw [Real.rpow_one, Nat.cast_le] at le
  exact (large n).not_ge le

/-- **The corollary of Theorem 7.1**, for a machine that decides the language `K` in time `t` if `Decides K t`. -/
theorem not_decides_diagonal {Decides : Lang → (ℕ → ℕ) → Prop} (mono : ∀ K t t', Decides K t → (∀ n, t n ≤ t' n) → Decides K t')
    (simulation : ∀ K t, (∀ n, n ≤ t n) → Decides K t → K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊)
    {t : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (fast : (fun n => (t n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (3 / 2 - ε)) :
    ¬ Decides diagonal t := fun decides => by
  obtain ⟨θ, one, below, time⟩ := exists_exponent hε fast
  replace time := time.add (ExponentAtMost.id.mono one)
  refine diagonal_notMem_DSPACE (θ := 2 / 3 * θ + 0) (by linarith) (by linarith) ?_
    (simulation _ (fun n => t n + n) (fun _ => Nat.le_add_left ..) (mono _ _ _ decides fun _ => Nat.le_add_right ..))
  exact (exponent_spaceBound time (by linarith) (time.log.add_const le_rfl 1)).of_le fun _ => le_spaceBound_log _

end RamSpace
