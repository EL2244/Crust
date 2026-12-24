import EKEX.DirectProduct.Bounds

/-! # Replacing the hidden runs, when Eve has many gates

Making one run ideal costs `t ρ + κ √ρ`, where `ρ` is the chance that the test accepts and `κ` is proportional to its size. For eKEX it is enough
to bound the square root by one tangent. A simulated machine is much larger, so here we let the tangent move: after `i` replacements, `√ρ` is
about `κ i / 2`. -/

noncomputable section
namespace EkexMemory
open EKEX Finset
set_option exponentiation.threshold 3000
variable {P : Protocol} {R : RunModel P} {O : Observers} {T₀ τ σ U V t κ Γ : ℝ} {slack : ℕ} {K : P.Messages × P.String → Law Bool}

/-- The paper's recursion: `i` runs are still to be replaced, `j` are ideal, and the polynomials have room for `n` more fixed views. -/
def recursion (t κ Γ : ℝ) : (i j n : ℕ) → ℝ
  | i + 1, j, n + 1 => recursion t κ Γ i (j + 1) (n + 1) + (t * recursion t κ Γ i j n + κ * √(recursion t κ Γ i j n))
  | 0, j, _ | _ + 1, j, 0 => min 1 (Γ * (1 / 2) ^ j)

/-- The slope `c n` of `√ρ` falls towards `κ / 2` as the room `n` grows. The tangent for step `i` touches at `c n * (i + i₀)`. -/
structure Slopes (t κ J i₀ : ℝ) (c : ℕ → ℝ) : Prop where
  start : 1 ≤ c 0 ^ 2 * (1 + i₀)
  above : ∀ n, κ / 2 ≤ c n
  step : ∀ n, κ * c n / 2 + t * (J * (J + i₀) / (2 * J + i₀)) * c n ^ 2 ≤ c (n + 1) ^ 2

theorem recursion_le {J i₀ : ℝ} {c : ℕ → ℝ} (slopes : Slopes t κ J i₀ c) (t0 : 0 ≤ t) (κ0 : 0 < κ) (Γ0 : 0 ≤ Γ) (one : 1 ≤ i₀) (i : ℕ)
    (le : i ≤ J) (j n : ℕ) : recursion t κ Γ i j n ≤ Γ * (1 / 2) ^ j * (1 / 2 + t) ^ i * ((i + i₀) / i₀) ^ 2 + c n ^ 2 * (i * (i + i₀)) := by
  have pos : 0 < i₀ := by linarith
  induction i generalizing j n with
  | zero => simp [recursion, pos.ne']
  | succ i ih =>
    have i0 := Nat.cast_nonneg (α := ℝ) i
    push_cast at le ⊢
    rcases n with _ | n <;> rw [recursion]
    · exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity)
        (slopes.start.trans (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg i0 i0, mul_nonneg i0 pos.le]) (sq_nonneg _))))
    have replaced := ih (by linarith) (j + 1) (n + 1)
    have fixed := ih (by linarith) j n
    have c0 : 0 < c n := by linarith [slopes.above n]
    obtain ⟨A, A0, hA⟩ : ∃ A, 0 ≤ A ∧ A = Γ * (1 / 2) ^ j * (1 / 2 + t) ^ i / i₀ ^ 2 := ⟨_, by positivity, rfl⟩
    rw [show Γ * (1 / 2) ^ (j + 1) * (1 / 2 + t) ^ i * ((i + i₀) / i₀) ^ 2 = A * (i + i₀) ^ 2 / 2 by rw [hA]; ring] at replaced
    rw [show Γ * (1 / 2) ^ j * (1 / 2 + t) ^ i * ((i + i₀) / i₀) ^ 2 = A * (i + i₀) ^ 2 by rw [hA]; ring] at fixed
    rw [show Γ * (1 / 2) ^ j * (1 / 2 + t) ^ (i + 1) * ((i + 1 + i₀) / i₀) ^ 2 = A * (1 / 2 + t) * (i + 1 + i₀) ^ 2 by rw [hA]; ring]
    -- The root of the product of `c (i + i₀)` and `c i + A (i + i₀) / c` is at most their mean.
    have root : √(recursion t κ Γ i j n) ≤ (c n * (2 * i + i₀) + A / c n * (i + i₀)) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, fixed.trans ?_⟩
      nth_rw 1 [← div_mul_cancel₀ A c0.ne']
      linarith only [sq_nonneg (c n * i₀ - A / c n * (i + i₀))]
    have small : κ * (A / c n * (i + i₀)) ≤ 2 * (A * (i + i₀)) :=
      (mul_le_mul_of_nonneg_right (by linarith [slopes.above n] : κ ≤ 2 * c n) (by positivity)).trans_eq (by field_simp)
    have early : i * (i + i₀) ≤ J * (J + i₀) / (2 * J + i₀) * (2 * i + i₀) := by
      have J0 : 0 ≤ J := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith only [mul_nonneg (by linarith : 0 ≤ J - i) (by positivity : 0 ≤ 2 * J * i + (J + i) * i₀ + i₀ ^ 2)]
    have step := mul_le_mul_of_nonneg_right (slopes.step n) (by positivity : 0 ≤ 2 * i + i₀)
    generalize J * (J + i₀) / (2 * J + i₀) = θ at early step
    linarith only [replaced, mul_le_mul_of_nonneg_left fixed t0, mul_le_mul_of_nonneg_left root κ0.le, small, step, A0, sq_nonneg (c (n + 1)),
      mul_le_mul_of_nonneg_left early (by positivity : 0 ≤ t * c n ^ 2), (by positivity : 0 ≤ A * t * (2 * (i + i₀) + 1))]

/-- The cost of one replacement, with the best tangent for each `ρ`. -/
theorem acceptance_sqrt (h : R.Hides O T₀ τ σ U V slack) (A : O.AmplifiesTest K U V slack) (π : Pattern R)
    (leaks : leak τ σ U V / 2 + 0.00007 ≤ t) (κ0 : 0 < κ) (size : 1.16 * (σ * U) ^ 2 ≤ κ ^ 2) :
    π.Acceptance (fun y => (K y).pr (· = true)) fun ρ => t * ρ + κ * √ρ := by
  intro ideal F J views a o ρ given rare
  have nonneg z : 0 ≤ given z := Law.ex_nonneg _ _ fun _ => by
    unfold Pattern.value; split_ifs; exacts [Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _, le_rfl]
  obtain ⟨z⟩ := R.realRun.nonempty
  rcases ((nonneg z).trans (rare z)).eq_or_lt with rfl | pos
  · simpa using (R.realRun.ex_le_const rare).trans (R.idealRun.ex_nonneg _ nonneg)
  have root := Real.sqrt_pos.2 pos
  refine (h.acceptance A π (ε := κ / (2 * √ρ)) (by positivity) (add_le_add leaks le_rfl) ideal F J views a o ρ rare).trans (add_le_add le_rfl ?_)
  calc _ ≤ (t + κ / (2 * √ρ)) * √ρ ^ 2 + κ ^ 2 / 4 / (κ / (2 * √ρ)) :=
        add_le_add (by rw [Real.sq_sqrt pos.le]) (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ = t * √ρ ^ 2 + κ * √ρ := by field_simp; ring
    _ = _ := by rw [Real.sq_sqrt pos.le]

/-- **Any test,** with up to `J` of the hidden runs replaced. -/
theorem pattern_le (h : R.Hides O T₀ τ σ U V slack) (A : O.AmplifiesTest K U V slack) (leaks : leak τ σ U V / 2 + 0.00007 ≤ t) (κ0 : 0 < κ)
    (size : 1.16 * (σ * U) ^ 2 ≤ κ ^ 2) (Γ0 : 0 ≤ Γ) (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) {J n : ℕ} {most i₀ : ℝ} {c : ℕ → ℝ}
    (slopes : Slopes t κ most i₀ c) (one : 1 ≤ i₀) (few : J ≤ most) (first : n ≤ R.firstDegree) (later : R.most + n ≤ R.degree) (π : Pattern R) (views) :
    (unif P.String).ex (π.value ∅ ∅ views fun y => (K y).pr (· = true)) ≤
      Γ * ((J + i₀) / i₀) ^ 2 * (1 / 2 + t) ^ min #π.hidden J + c n ^ 2 * (J * (J + i₀)) := by
  have t0 : 0 ≤ t := by linarith [h.leak_nonneg]
  have pos : 0 < i₀ := by linarith
  obtain ⟨S, hidden, card⟩ := exists_subset_card_eq (min_le_left #π.hidden J)
  have le : (#S : ℝ) ≤ J := by exact_mod_cast card.trans_le (min_le_right _ _)
  have := Pattern.ex_value_le (π := π) (p := fun y => (K y).pr (· = true)) (views := views) (J := S) (G := recursion t κ Γ #S 0 n) (fun a => ?_)
    (fun _ => True) fun _ _ => Iff.rfl
  · simp only [ite_true, Law.pr_true, one_mul] at this
    refine this.trans ((recursion_le slopes t0 κ0 Γ0 one _ (le.trans few) 0 n).trans ?_)
    rw [← card, pow_zero, mul_one, mul_right_comm Γ]
    gcongr
  have := Pattern.mean_le (views := views) (a := a) (ideal := ∅) (F := ∅) (γ := fun j => min 1 (Γ * (1 / 2) ^ j)) (G := recursion t κ Γ) hidden
    (fun _ => Law.pr_nonneg _ _) (acceptance_sqrt h A π leaks κ0 size) (fun I _ m x => le_min (Law.ex_le_const _ fun _ => Law.pr_le_one _ _) ?_)
    (fun _ _ => by rw [recursion]) (fun i _ => by cases i <;> rw [recursion]) (fun _ _ _ => by rw [recursion]) S n (by simp) (by simp)
    (by simpa using first) (by simpa using later)
  · simpa using this
  rw [← ex_law (fun (b : P.String) i => if i ∈ I then b i else x i) fun y => (K (m, y)).pr (· = true), Law.ex_eq_sum_mass]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total m) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun y _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
    (pr_guess_le I y (E := fun b => (fun i => if i ∈ I then b i else x i) = y) fun b eq i hi => eq ▸ (ite_eq_left hi).symm) (Law.pr_nonneg _ _))

end EkexMemory
