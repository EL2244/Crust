import ShortCollisions.ShortMessages.Predictions
import ShortCollisions.ShortMessages.Parlays

/-!
# One random order of the runs suits many predictions

A prediction is an honest bet only if its runs are executed in its order, and before any other run that queries a predicted edge.
Give each run a random colour from `0` to `W - 1`, and execute the old runs and then the others by colour. If few runs share each
recent edge, this order suits a given prediction with probability at least `1 / (2 Wᵏ)`.
-/

noncomputable section
namespace ShortCollisions.MD.Short.Stage
open Fintype

variable {V Block α ι : Type} [Fintype V] {r T k W : ℕ} (st : Stage V Block α r T) (c : Fin r → Fin W)

/-- When a run is executed: the old runs first, then the others by colour, and ties by number. -/
def turn (ρ : Fin r) : ℕ := (if ρ < st.r' then 0 else (c ρ).val + 1) * r + ρ.val

omit [Fintype V] in
theorem turn_injective : (st.turn c).Injective := fun ρ ρ' e =>
  Fin.ext (by simpa only [turn, Nat.mul_add_mod_of_lt (Fin.is_lt _)] using congrArg (· % r) e)

/-- The offline queries in that order. -/
abbrev coloured [Nonempty V] [Finite Block] : Exploration (randomFunction (V × Block) V) (Fin r × Fin T) :=
  .inOrder _ st.runs T (st.turn c) (st.turn_injective c)

namespace Prediction
variable {st c} (P : st.Prediction k ι) (H : V × Block → V)

/-- The run queries a predicted edge. -/
def Concerns (ρ : Fin r) : Prop := ∃ i, (st.runs ρ).Asks H T (P.edge H i)

/-- The colour `n` for the run `ρ` suits the prediction: its `j`-th run has a colour of at most `j`, and no other run that queries a
predicted edge has the colour `j`. -/
def Suits (ρ : Fin r) (n : ℕ) : Prop := (∀ j, P.seq j = ρ → n ≤ j) ∧ (P.Concerns H ρ → ∀ j : Fin k, n = j → P.seq j = ρ)

variable {P H}

theorem asks_edge (i : ι) : (st.runs (P.seq (P.pos i).1)).Asks H T (P.edge H i) := ⟨_, (P.pos i).2.2, rfl⟩

/-- No earlier run of a correct prediction queries a predicted edge. -/
theorem Correct.first (correct : P.Correct H) {i : ι} {j : Fin k} (asks : (st.runs (P.seq j)).Asks H T (P.edge H i)) :
    (P.pos i).1 ≤ j := not_lt.1 fun lt => correct.new i (.inr (.inl ⟨j, lt, asks⟩))

/-- In an order that suits it, a correct prediction is a parlay that has been won. -/
theorem Correct.foresees [Nonempty V] [Finite Block] (correct : P.Correct H) (suits : ∀ ρ, P.Suits H ρ (c ρ)) (i : ι) :
    (st.coloured c).Foresees (P.seq (P.pos i).1, (P.pos i).2) (P.target i) H := by
  have recent {ρ} (asks : (st.runs ρ).Asks H T (P.edge H i)) : ¬ρ < st.r' := fun old => correct.new i (.inl ⟨ρ, old, asks⟩)
  -- Of the runs that query the predicted edge, the prediction's own run has the smallest colour, and no other has that colour.
  have only {ρ} (asks : (st.runs ρ).Asks H T (P.edge H i)) (early : (c ρ : ℕ) ≤ (P.pos i).1) :
      (c ρ : ℕ) = (P.pos i).1 ∧ ρ = P.seq (P.pos i).1 := by
    have e := (suits ρ).2 ⟨i, asks⟩ ⟨c ρ, early.trans_lt (P.pos i).1.2⟩ rfl
    have colour : (c ρ : ℕ) = (P.pos i).1 := early.antisymm (correct.first (e.symm ▸ asks))
    exact ⟨colour, ((suits ρ).2 ⟨i, asks⟩ _ colour).symm⟩
  have own := (only (asks_edge i) ((suits _).1 _ rfl)).1
  refine ⟨fun F F' same => P.fair i F F' fun x seen => ?_, fun ⟨ρ, t⟩ lt same => ?_, correct.hit i⟩
  · -- The target is known in time, because the old runs and the prediction's earlier runs have been executed.
    obtain ⟨earlier, view⟩ := Exploration.inOrder_sameBefore.1 same
    simp only [turn, Exploration.position_lt_iff, ite_eq_right (recent (asks_edge i)), own] at earlier
    rcases seen with ⟨ρ, old, asks⟩ | ⟨j, lt, asks⟩ | asks
    · exact Strategy.view_eq_iff_asks.1 (earlier ρ (.inl (by simp [old]))) x asks
    · have := (suits _).1 j rfl
      exact Strategy.view_eq_iff_asks.1 (earlier _ (.inl (by rw [Fin.lt_def] at lt; split_ifs <;> omega))) x asks
    · exact Strategy.view_eq_iff_asks.1 view x asks
  · -- The query is new.
    have e : (st.runs ρ).query H t = P.edge H i := ((Model.sameEdge_function _ _ _).1 same).symm
    have asks : (st.runs ρ).Asks H T (P.edge H i) := ⟨t, t.2, e⟩
    rcases Exploration.inOrder_lt.1 lt with lt | ⟨same, lt⟩
    · refine lt.ne (congrArg _ (only asks ?_).2)
      simp only [turn, Exploration.position_lt_iff, ite_eq_right (recent (asks_edge i)), ite_eq_right (recent asks), own] at lt
      omega
    · obtain rfl : ρ = P.seq (P.pos i).1 := same
      exact correct.new i (.inr (.inr ⟨t, lt, e⟩))

/-- **Colour-coding.** A random colouring suits a correct prediction with probability at least `1 / (2 Wᵏ)`. -/
theorem Correct.pr_suits [Fintype ι] [NeZero W] (correct : P.Correct H) {ν : ℝ} (shared : st.SharedBy H ν) (enough : k ≤ W)
    (many : 2 * k * (card ι * ν) ≤ W) : 1 / (2 * W ^ k) ≤ (unif (Fin r → Fin W)).pr fun c => ∀ ρ, P.Suits H ρ (c ρ) := by
  classical
  have one : (1 : ℝ) ≤ W := Nat.one_le_cast.2 (NeZero.pos W)
  have pos : (0 : ℝ) < W := by linarith
  let clash (ρ : Fin r) : ℝ := ind (P.Concerns H ρ) * (k / W)
  have clash_nonneg (ρ) : 0 ≤ clash ρ := mul_nonneg (ind_nonneg _) (by positivity)
  have clash_le (ρ) : clash ρ ≤ 1 := (ind_mul_le _ (by positivity)).trans ((div_le_one pos).2 (Nat.cast_le.2 enough))
  -- Each of the prediction's runs has a colour that suits. For any other run, every colour from `k` on does.
  have each (ρ : Fin r) : (if ρ ∈ Finset.univ.image P.seq then 1 / (W : ℝ) else 1) * (1 - clash ρ) ≤
      (unif (Fin W)).pr fun n => P.Suits H ρ n := by
    split_ifs with used
    · obtain ⟨j, hj, first⟩ := Finset.exists_min_image (Finset.univ.filter (P.seq · = ρ)) Fin.val
        (by simpa [Finset.Nonempty] using used)
      refine (mul_le_of_le_one_right (by positivity) (by linarith [clash_nonneg ρ])).trans (le_trans (by simp [mass_unif])
        (Law.mass_le_pr _ (a := Fin.castLE enough j) ⟨fun j' e => first j' (by simpa using e), fun _ j' e => ?_⟩))
      rw [← Fin.ext (show (j : ℕ) = j' from e)]
      simpa using hj
    · have unused (j) : P.seq j ≠ ρ := fun e => used (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)
      have low : ((unif (Fin W)).pr fun n => P.Concerns H ρ ∧ (n : ℕ) < k) ≤ clash ρ := by
        simp only [← ex_ind, ind_and, Law.ex_const_mul]
        refine ind_mul_le_ind_mul fun _ => ?_
        rw [ex_ind, pr_unif_eq_count, card_fin]
        exact div_le_div_of_nonneg_right
          ((count_le_card_of_surj (Fin.castLE enough) fun (n : Fin W) lt => ⟨⟨n, lt⟩, rfl⟩).trans (by simp)) pos.le
      refine le_trans ?_ (Law.pr_mono _ (E := fun n : Fin W => ¬(P.Concerns H ρ ∧ (n : ℕ) < k))
        fun n h => ⟨fun j e => (unused j e).elim, fun concerns j e => (h ⟨concerns, e ▸ j.2⟩).elim⟩)
      rw [Law.pr_not]
      linarith
  -- Few runs query a predicted edge, so half of the time none of the others has a colour below `k`.
  have total : ∑ ρ, clash ρ ≤ 1 / 2 := by
    have : count (P.Concerns H) ≤ card ι * ν := (count_le_sum fun _ h => h).trans
      ((Finset.sum_le_sum fun i _ => shared (P.edge H i) fun old => correct.new i (.inl old)).trans (by simp))
    rw [← Finset.sum_mul, ← count, ← mul_div_assoc, div_le_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg k)]
  rw [unif_fun, Law.pr_pi_forall (fun _ : Fin r => unif (Fin W)) fun ρ n => P.Suits H ρ n]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun ρ _ => mul_nonneg (by split_ifs <;> positivity) (sub_nonneg.2 (clash_le ρ)))
    fun ρ _ => each ρ)
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const]
  calc 1 / (2 * (W : ℝ) ^ k) = (1 / W) ^ k * (1 / 2) := by rw [div_pow, one_pow]; field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by positivity) ((div_le_one pos).2 one) (Finset.card_image_le.trans (by simp)))
        (by linarith [Real.one_sub_sum_le_prod_one_sub Finset.univ (fun ρ _ => clash_nonneg ρ) fun ρ _ => clash_le ρ])
        (by norm_num) (by positivity)

end Prediction
end ShortCollisions.MD.Short.Stage
