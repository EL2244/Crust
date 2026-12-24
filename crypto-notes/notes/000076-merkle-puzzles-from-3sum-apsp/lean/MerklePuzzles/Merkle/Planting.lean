import Shared.Probability.Basic

/-!
# Planting a challenge among independent samples

An attacker on `m` independent samples gives an attacker on one: put the challenge at a random position, and simulate
the rest. This is done twice in the proof of Theorem 9.4, for a distinguisher (Step 1) and for a search (Step 3).
-/

noncomputable section
namespace MerklePuzzles.Merkle
open Finset Function

variable {C Z K : Type} [Finite C] [Nonempty C] {m : ℕ} [NeZero m]

/-- A fresh sample at a random position leaves the samples independent and uniform. -/
theorem sum_ex_eq_planted (φ : Fin m → (Fin m → C) → ℝ) :
    ∑ t, (unif (Fin m → C)).ex (φ t) =
      m * (unif C).ex fun c => (unif (Fin m × (Fin m → C))).ex fun p => φ p.1 (update p.2 p.1 c) := by
  rw [sum_eq_card_mul_ex_unif, Fintype.card_fin, Law.ex_comm (unif C), ex_unif_pair]
  congr 1
  refine Law.ex_congr _ fun t => ?_
  rw [unif_fun]
  exact Law.ex_pi_update _ t _

/-! ## Distinguishing -/

/-- The probability that the test `D` accepts `f c`, for uniform `c`. -/
def accepts (D : Z → Law Bool) (f : C → Z) : ℝ := (unif C).ex fun c => (D (f c)).pr (· = true)

/-- Put samples of `g` before the challenge and samples of `f` after it. -/
def hybridTest (f g : C → Z) (D : (Fin m → Z) → Law Bool) (z : Z) : Law Bool :=
  (unif (Fin m × (Fin m → C))).bind fun p =>
    D fun t => if t = p.1 then z else if t.val < p.1 then g (p.2 t) else f (p.2 t)

/-- **The hybrid argument.** -/
theorem hybrid (f g : C → Z) (D : (Fin m → Z) → Law Bool) :
    accepts D (fun (c : Fin m → C) t => g (c t)) - accepts D (fun (c : Fin m → C) t => f (c t)) =
      m * (accepts (hybridTest f g D) g - accepts (hybridTest f g D) f) := by
  -- In the hybrid `k`, the first `k` samples come from `g`.
  let H (k : ℕ) : ℝ := accepts D fun (c : Fin m → C) t => if t.val < k then g (c t) else f (c t)
  -- A sample of `f` at the position `t` gives the hybrid `t`,
  have before : ∑ t : Fin m, H t = m * accepts (hybridTest f g D) f := by
    simp only [H, accepts, hybridTest, Law.pr_bind]
    rw [sum_ex_eq_planted]
    refine congrArg _ (Law.ex_congr _ fun c => Law.ex_congr _ fun p => ?_)
    congr 2
    funext t
    by_cases h : t = p.1 <;> simp [h]
  -- and a sample of `g` gives the next one.
  have after : ∑ t : Fin m, H (t + 1) = m * accepts (hybridTest f g D) g := by
    simp only [H, accepts, hybridTest, Law.pr_bind]
    rw [sum_ex_eq_planted]
    refine congrArg _ (Law.ex_congr _ fun c => Law.ex_congr _ fun p => ?_)
    congr 2
    funext t
    by_cases h : t = p.1
    · simp [h]
    · have : t.val < p.1 + 1 ↔ t.val < p.1 := by have := Fin.val_ne_of_ne h; omega
      simp only [this, update_of_ne h, ite_eq_right h]
  -- The differences telescope.
  rw [mul_sub, ← before, ← after, ← sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => H (k + 1) - H k),
    sum_range_sub]
  simp [H]

/-! ## Searching -/

/-- Hide the challenge among simulated samples, and keep the attacker's answer for it. -/
def oneOfMany (view : C → Z) (attacker : (Fin m → Z) → Law (Fin m → K)) (z : Z) : Law K :=
  (unif (Fin m × (Fin m → C))).bind fun p => (attacker fun t => if t = p.1 then z else view (p.2 t)).map (· p.1)

/-- An attacker who is right about all the samples is right about a `hard` one, unless none of them is hard. -/
theorem le_oneOfMany (view : C → Z) (attacker : (Fin m → Z) → Law (Fin m → K)) (hard : C → Prop)
    (right : C → K → Prop) :
    ((unif (Fin m → C)).ex fun c => (attacker fun t => view (c t)).pr fun k => ∀ t, right (c t) (k t)) ≤
      (unif C).pr (¬ hard ·) ^ m +
        m * (unif C).ex fun c => (oneOfMany view attacker (view c)).pr fun k => hard c ∧ right c k := by
  classical
  -- The probability that the sample `t` is hard and that the attacker is right about it.
  let φ (t : Fin m) (c : Fin m → C) : ℝ := (attacker fun t => view (c t)).pr fun k => hard (c t) ∧ right (c t) (k t)
  have nonneg (c : Fin m → C) : ∀ t ∈ univ, 0 ≤ φ t c := fun _ _ => Law.pr_nonneg ..
  calc _ ≤ (unif (Fin m → C)).ex fun c => (if ∀ t, ¬ hard (c t) then 1 else 0) + ∑ t, φ t c := by
        refine Law.ex_mono _ fun c => ?_
        split_ifs with easy
        · exact le_add_of_le_of_nonneg (Law.pr_le_one ..) (sum_nonneg (nonneg c))
        · obtain ⟨t, ht⟩ := not_forall_not.1 easy
          rw [zero_add]
          exact le_trans (Law.pr_mono _ fun k hk => ⟨ht, hk t⟩) (single_le_sum (nonneg c) (mem_univ t))
    _ = _ := by
        rw [Law.ex_add, ← Law.pr_eq, pr_unif_forall (¬ hard ·), Fintype.card_fin, Law.ex_sum, sum_ex_eq_planted]
        simp only [φ, oneOfMany, Law.pr_bind, Law.pr_map, update_apply, ite_true, apply_ite view]

end MerklePuzzles.Merkle
