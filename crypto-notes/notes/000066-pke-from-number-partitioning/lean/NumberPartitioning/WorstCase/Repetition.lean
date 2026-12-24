import NumberPartitioning.WorstCase.Basic
import NumberPartitioning.Solver.Basic
import NumberPartitioning.Background.Retry

/-!
# Relations can be verified, so failure can be made rare

This is used twice. The solver is called on several lists for each combined element, and the algorithm makes many runs.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset Complexity

variable {κ ι β : Type} [Fintype κ] [Fintype ι] {q T : ℕ}

/-! ## A more reliable solver -/

/-- Keeps the first of the answers that is a relation. If there is none, all signs are positive, so the result is never
zero. -/
def keepRelation (a : Fin T × κ → ZMod q) (x : Fin T → κ → Coeff 1) : Fin T × κ → Coeff 1 :=
  (firstWith fun t => IsRelation (fun i => a (t, i)) (x t)).elim (fun _ => sign false) fun t p =>
    if p.1 = t then x t p.2 else 0

/-- Runs the solver on `T` separate lists. -/
def repeated (T : ℕ) (S : Solver q κ 1) : Solver q (Fin T × κ) 1 := withCalls S (fun a t i => a (t, i)) keepRelation

theorem isRelation_keepRelation {a : Fin T × κ → ZMod q} {x : Fin T → κ → Coeff 1}
    (h : ∃ t, IsRelation (fun i => a (t, i)) (x t)) : IsRelation a (keepRelation a x) := by
  obtain ⟨t, first, ⟨i, hi⟩, vanishes⟩ := exists_firstWith h
  rw [keepRelation, first]
  refine ⟨⟨(t, i), by simpa using hi⟩, ?_⟩
  rw [combination, Fintype.sum_prod_type, sum_eq_single t (fun t' _ ne => by simp [ne]) (by simp)]
  simpa [combination] using vanishes

theorem failureRate_repeated [NeZero q] (S : Solver q κ 1) : failureRate (repeated T S) ≤ failureRate S ^ T := by
  calc _ ≤ (unif (Fin T → κ → ZMod q)).ex fun a => ∏ t, (S (a t)).pr fun x => ¬IsRelation (a t) x := by
        rw [← ex_unif_equiv (Equiv.curry (Fin T) κ (ZMod q))]
        refine Law.ex_mono _ fun a => ?_
        rw [← Law.pr_pi_forall, repeated, withCalls, Law.pr_map]
        exact Law.pr_mono _ fun x fails t relation => fails (isRelation_keepRelation ⟨t, relation⟩)
    _ = _ := (ex_unif_prod fun (_ : Fin T) a => (S a).pr fun x => ¬IsRelation a x).trans (Fin.prod_const _ _)

/-- On `T` lists, a solver with success rate 0.95 rarely fails, and its answer is never zero. -/
theorem repeated_is_reliable [NeZero q] {S : Solver q κ 1} (often : 0.95 ≤ successRate S) (pos : 0 < T) :
    failureRate (repeated T S) ≤ 1 / (4 * T) ∧ ∀ a, ∀ x ∈ (repeated T S a).support, ∃ i, (x i).val ≠ 0 := by
  constructor
  · have power : 4 * T ≤ 10 ^ T * 2 ^ T :=
      Nat.mul_le_mul ((by norm_num : 4 ≤ 10 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) pos)) Nat.lt_two_pow_self.le
    rw [← mul_pow] at power
    have once : failureRate S ≤ 1 / 20 := by rw [failureRate_eq]; linarith
    calc _ ≤ (1 / 20 : ℝ) ^ T :=
          (failureRate_repeated S).trans (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) once T)
      _ ≤ _ := by rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast power)
  · obtain ⟨a₀, best⟩ := (unif (κ → ZMod q)).exists_ex_le fun a => (S a).pr (IsRelation a)
    obtain ⟨-, ⟨i, -⟩, -⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le (by norm_num) (often.trans best))
    intro a _ answer
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 answer
    by_cases found : ∃ t, IsRelation (fun i => a (t, i)) (x t)
    · exact (isRelation_keepRelation found).1
    · exact ⟨(⟨0, pos⟩, i), by rw [keepRelation, firstWith_eq_none found]; exact val_sign_ne_zero _⟩

/-! ## Many runs -/

variable [Coded β] [Fintype β]

/-- The first of the results that is a relation. -/
def firstRelation (A : ι → ZMod q) (x : β → ι → Coeff 1) : ι → Coeff 1 :=
  (firstWith fun k => IsRelation A (x k)).elim (fun _ => 0) x

/-- Every guess `g` is tried `m T` times. It is enough that one of them succeeds with probability `1 / T`. -/
theorem le_pr_firstRelation {A : ι → ZMod q} {run : β → Law (ι → Coeff 1)} {g : β} (m : ℕ) (pos : 0 < T)
    (good : 1 / T ≤ (run g).pr (IsRelation A)) :
    1 - 1 / 2 ^ m ≤ ((Law.pi fun k : β × Fin (m * T) => run k.1).map (firstRelation A)).pr (IsRelation A) := by
  have tries := Law.pi_map_comp (fun k : β × Fin (m * T) => run k.1) (e := fun t : Fin (m * T) => (g, t))
    fun _ _ h => (Prod.mk.inj h).2
  rw [sub_le_comm, ← Law.pr_not, Law.pr_map]
  calc _ ≤ ((run g).iid (Fin (m * T))).pr fun x => ∀ t, ¬IsRelation A (x t) := by
        rw [Law.iid, ← tries, Law.pr_map]
        refine Law.pr_mono _ fun x fails t relation => fails ?_
        obtain ⟨k, first, relation⟩ := exists_firstWith (p := fun k => IsRelation A (x k)) ⟨(g, t), relation⟩
        rwa [firstRelation, first]
    _ ≤ 1 / 2 ^ m := pr_all_fail_le _ _ <| by
        rw [Nat.cast_mul, mul_assoc]
        exact le_mul_of_one_le_right m.cast_nonneg ((div_le_iff₀' (Nat.cast_pos.2 pos)).1 good)

end NumberPartitioning.WorstCase
