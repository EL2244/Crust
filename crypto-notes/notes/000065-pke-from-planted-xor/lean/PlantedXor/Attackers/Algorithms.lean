import PlantedXor.Hybrids.Reduction
import Shared.Cryptography.UniformAdvice

/-! # A sequence of hybrids fools algorithms (proof of Corollary 10.5)

All reductions run in polynomial time, so an algorithm only has to be told which of them to use. That is advice of
logarithmic length, which the library's `SampledAndHard.logIndistinguishable` removes by sampling. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

variable {D : ℕ} {α : Type} [Setting D α] {Y : α → Type} [∀ a, Coded (Y a)]

/-- Along the parameters `a n`, planted XOR at the length `q ^ w` is hard for algorithms with logarithmic advice. -/
def HardAlong (a : ℕ → α) (w : ℕ) : Prop :=
  LogIndistinguishable (fun n => planted (q (a n) ^ w) (strings w (a n)) (summands w (a n))) fun _ => unif _

theorem Reduction.eventually_fails (R : Reduction Y) {a : ℕ → α} (ha : LogAdvice fun n => code (a n))
    (hard : HardAlong a R.w) {e : ℕ → Tree} (he : LogAdvice e) {A : ∀ n, Y (a n) → Law F2}
    (hA : PApprox (ext e fun n => Y (a n)) fun p => A p.1 p.2) (j : ℕ) :
    ∀ᶠ n in atTop, R.Fails (a n) (fun y => (A n y).pr (· = 1)) (1 / (n : ℝ) ^ j) := by
  -- The advice is the number of a map after which the algorithm succeeds, if there is one.
  have worst (n : ℕ) : ∃ i ≤ R.count (a n), (∀ lt : i < R.count (a n),
      |gap R.w (a n) fun H => ((R.run (a n) ⟨i, lt⟩ H).bind (A n)).pr (· = 1)| ≤ 1 / (n : ℝ) ^ j) →
      R.Fails (a n) (fun y => (A n y).pr (· = 1)) (1 / (n : ℝ) ^ j) := by
    by_cases fails : R.Fails (a n) (fun y => (A n y).pr (· = 1)) (1 / (n : ℝ) ^ j)
    · exact ⟨0, Nat.zero_le _, fun _ => fails⟩
    · obtain ⟨i, succeeds⟩ := not_forall.1 fails
      exact ⟨i, i.2.le, fun h => absurd (h i.2) succeeds⟩
  choose i le worst using worst
  obtain ⟨e', short, knows_e, knows_a, knows_i⟩ :
      ∃ e', LogAdvice e' ∧ PTree e' e ∧ (PTree e' fun n => code (a n)) ∧ PTime e' i :=
    ⟨_, he.node (ha.node (.nat ((ha.polyBounded (R.ptime_count.pbound.pull a .self)).mono le))),
      PTree.self.fst, PTree.self.snd.fst, PTree.self.snd.snd⟩
  have count : PTime e' fun n => R.count (a n) := R.ptime_count.pull a knows_a
  have run : PApprox (ext e' fun n => Fin (R.count (a n)) × Instance (q (a n) ^ R.w) (strings R.w (a n)))
      fun p => R.run (a p.1) p.2.1 p.2.2 := PApprox.pull R.sampled _ (knows_a.ext_map _)
  have test : PApprox (ext e' fun n => Y (a n)) fun p => A p.1 p.2 :=
    hA.pull _ (PTree.ext_map (e := e) (φ := fun n => n) knows_e _)
  have small := hard e' short (fun n H => (Law.pi fun k => (R.run (a n) k H).bind fun y => A n y).map
    fun v => if lt : i n < R.count (a n) then v ⟨i n, lt⟩ else 0) (by ptime)
  refine (small.abs_le_inv_pow j).mono fun n small => worst n fun lt => ?_
  simp only [dite_eq_left lt, Law.pi_map_apply, advantage, abs_abs] at small
  exact small

/-- **The two ends of a sequence of hybrids are indistinguishable for algorithms,** if planted XOR is hard for them at
the admissible lengths. -/
theorem Hybrid.logIndistinguishable {μ ν : ∀ a, Law (Y a)} (h : μ ≈ₕ ν) (a : ℕ → α) (ha : LogAdvice fun n => code (a n))
    (floor : Negligible fun n => 1 / 2 ^ q (a n)) (hard : ∀ w, Admissible α w → HardAlong a w) :
    LogIndistinguishable (fun n => μ (a n)) fun n => ν (a n) := by
  obtain ⟨Rs, N, hN, bound⟩ := Hybrid.exists_reductions h
  refine fun e he A hA => negligible_def.2 fun j => ?_
  obtain ⟨c, loss⟩ := polyBounded_iff_eventually.1 (ha.polyBounded (hN.pull a .self))
  classical
  have fails := (eventually_all_finset Rs.toFinset).2 fun R _ =>
    R.eventually_fails ha (hard R.w R.admissible) he hA (c + j)
  filter_upwards [fails, loss, floor.abs_le_inv_pow (c + j), eventually_gt_atTop 0] with n fails loss floor pos
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  calc |advantage (A n) (μ (a n)) (ν (a n))| ≤ N (a n) * (1 / (n : ℝ) ^ (c + j)) :=
        (abs_abs _).trans_le (bound (a n) (fun y => (A n y).pr (· = 1)) _ (fun _ => Law.pr_nonneg _ _)
          (fun _ => Law.pr_le_one _ _) ((le_abs_self _).trans floor) fun R mem => fails R (List.mem_toFinset.2 mem))
    _ ≤ (n : ℝ) ^ c * (1 / (n : ℝ) ^ (c + j)) := by gcongr; exact_mod_cast loss
    _ = 1 / (n : ℝ) ^ j := by rw [pow_add]; field_simp

end PlantedXor
