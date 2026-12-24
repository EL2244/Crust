import NumberPartitioning.Background.Arithmetic
import Shared.Probability.Basic

/-! # Repeating a trial whose success can be checked -/

noncomputable section
namespace NumberPartitioning
open Complexity Real
variable {X Y : Type}

open Classical in
/-- The first of the results `y` that passes the check, or a default value if none does. -/
def firstSuccess [Inhabited Y] (ok : Y → Prop) {T : ℕ} (y : Fin T → Y) : Y := ((List.ofFn y).find? (ok ·)).getD default

theorem firstSuccess_spec [Inhabited Y] {ok : Y → Prop} {T : ℕ} {y : Fin T → Y} (t : Fin T) (h : ok (y t)) :
    ok (firstSuccess ok y) := by
  classical
  rw [firstSuccess]
  cases found : (List.ofFn y).find? (ok ·) with
  | none => exact (List.find?_eq_none.1 found (y t) (List.mem_ofFn.2 ⟨t, rfl⟩) (decide_eq_true h)).elim
  | some z => simpa using List.find?_some found

theorem hasCirc_firstSuccess [Bits X] [Bits Y] [Inhabited Y] {ok : X → Y → Prop} {T s u : ℕ} {y : X → Fin T → Y}
    (check : ∀ t, HasTest (fun x => ok x (y x t)) u) (results : ∀ t, HasCirc (fun x => y x t) s) :
    HasCirc (fun x => firstSuccess (ok x) (y x)) (T * (u + s + 3 * len Y)) := by
  classical
  induction T with
  | zero => exact (IsProj.const default).hasCirc.congr fun x => by simp [firstSuccess]
  | succ T ih =>
    have later := ih (y := fun x t => y x t.succ) (fun t => check t.succ) fun t => results t.succ
    refine (((check 0).ite (results 0) later).mono (le_of_eq (by ring))).congr fun x => ?_
    by_cases first : ok x (y x 0) <;> simp [firstSuccess, first]

/-- If each of `T` independent trials succeeds with probability at least `n / T`, they all fail with probability at most
`2 ^ (-n)`. -/
theorem pr_all_fail_le (μ : Law X) (ok : X → Prop) {T n : ℕ} (enough : n ≤ T * μ.pr ok) :
    ((μ.iid (Fin T)).pr fun x => ∀ t, ¬ok (x t)) ≤ 1 / 2 ^ n := by
  rw [Law.pr_iid_forall μ fun x => ¬ok x, Law.pr_not, Fintype.card_fin]
  calc (1 - μ.pr ok) ^ T ≤ exp (-μ.pr ok) ^ T := pow_le_pow_left₀ (sub_nonneg.2 (μ.pr_le_one ok)) (one_sub_le_exp_neg _) T
    _ ≤ exp (-1) ^ n := by rw [← exp_nat_mul, ← exp_nat_mul]; exact exp_le_exp.2 (by linarith)
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_half.le n
    _ = 1 / 2 ^ n := one_div_pow 2 n

end NumberPartitioning
