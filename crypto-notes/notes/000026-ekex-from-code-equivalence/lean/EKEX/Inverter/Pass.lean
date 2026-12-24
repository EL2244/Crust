import EKEX.Inverter.Rounds

/-! # A pass over the coordinates

Once the first `u` coordinates have been guessed, a pass finds the others in turn. It scans for the first few, and then searches.
A search succeeds three times in five, so with `t` searches to go we expect about `3 t / 5` coordinates to be left, and need not look
among more. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Complexity
variable {p N : ℕ} [Modulus p] {G : GateSet} {T a : ℝ} {coin : LongHash → State p N × Fin (N + 1) → Law Bool}
  (u : ℕ) (Bad : Code p (Fin (N + 1)) → ℕ → Fin (N + 1) → Prop)

/-- The number of coins that `t` searches toss, times the amplitude. -/
def searchCost (t : ℕ) : ℝ := 2.201 * (10 / 9 * √(0.6 * t + 2) ^ 3 + 16 * (min t 425 : ℕ)) + 14.1 * t

theorem searchCost_succ (t : ℕ) : 2.201 * √(max 256 (3 * (t + 1) / 5 + 1) : ℕ) + 14.1 + searchCost t ≤ searchCost (t + 1) := by
  have s0 := Real.sqrt_nonneg (0.6 * t + 2)
  have s1 := Real.sq_sqrt (show 0 ≤ 0.6 * (t : ℝ) + 2 by positivity)
  have r0 := Real.sqrt_nonneg (0.6 * (t + 1) + 2)
  have r1 := Real.sq_sqrt (show 0 ≤ 0.6 * ((t : ℝ) + 1) + 2 by positivity)
  have root : √(max 256 (3 * (t + 1) / 5 + 1) : ℕ) + 16 * (min t 425 : ℕ) ≤ √(0.6 * t + 2) + 16 * (min (t + 1) 425 : ℕ) := by
    rcases lt_or_ge t 425 with early | late
    · rw [max_eq_left (by omega), min_eq_left early.le, min_eq_left (show t + 1 ≤ 425 from early), Nat.cast_succ t]
      linarith only [s0, (Real.sqrt_le_left (y := 16) (x := (256 : ℕ)) (by norm_num)).2 (by norm_num)]
    · rw [max_eq_right (by omega), min_eq_right late, min_eq_right (by omega)]
      have : (5 : ℝ) * (3 * (t + 1) / 5 + 1 : ℕ) ≤ 3 * t + 10 := by exact_mod_cast (by omega : 5 * (3 * (t + 1) / 5 + 1) ≤ 3 * t + 10)
      exact add_le_add (Real.sqrt_le_sqrt (by linarith only [this])) le_rfl
  rw [searchCost, searchCost, Nat.cast_succ t]
  generalize √(0.6 * (t : ℝ) + 2) = s at *
  generalize √(0.6 * ((t : ℝ) + 1) + 2) = r at *
  linarith only [root, mul_nonneg (sq_nonneg (r - s)) (add_nonneg (add_nonneg r0 r0) s0), congrArg (s * ·) s1, congrArg (s * ·) r1]

/-- The chance that `t` searches do not suffice for the coordinates from `k` on. -/
def shortfall (N k t : ℕ) : ℝ := if k = N then 0 else 1.05 ^ (N - k) * 0.97144 ^ t

/-- If no later coordinate has a bad candidate, enough searches find all the remaining images. -/
theorem exists_searches (runs : Quantum G coin T) (sizes : Sizes N T a) (pos : 0 < u) (t : ℕ) (few : t ≤ 20000) :
    ∃ finish : LongHash → State p N → Law (State p N), Quantum G finish ((searchCost t / a + 9 * t + 1) * T) ∧
      ∀ H, Works (coin H) a u Bad → ∀ Y π k s, u ≤ k → At Y π k s → (∀ k' ≥ k, ∀ i, ¬Bad Y k' i) →
        1 - shortfall N k t - t / 2 ^ 21 ≤ (finish H s).pr (At Y π N) := by
  classical
  have T0 : 0 ≤ T := runs.nonneg
  have a0 := sizes.pos
  induction t with
  | zero =>
    have stay := (smallCircuits (p := p) sizes.short).stay
    refine ⟨_, (stay.samples.quantum stay.short).mono ?_, fun H _ Y π k s _ h _ => ?_⟩
    · have : 0 ≤ searchCost 0 / a * T := by unfold searchCost; positivity
      simp only [preparation]; push_cast; linarith only [this, sizes.large]
    · unfold shortfall
      split_ifs with done
      · subst done; rw [Law.pr_pure, ite_eq_left h]; simp
      · exact le_trans (by simpa using one_le_pow₀ (show (1 : ℝ) ≤ 1.05 by norm_num)) (Law.pr_nonneg _ _)
  | succ t ih =>
    obtain ⟨finish, cost, wins⟩ := ih (by omega)
    obtain ⟨round, cost', moves⟩ := exists_round u Bad runs sizes (m := max 256 (3 * (t + 1) / 5 + 1)) (le_max_left _ _) (by omega) pos
    refine ⟨_, (cost'.andThen cost).mono ?_, fun H works Y π k s late h good => ?_⟩
    · rw [← add_mul, Nat.cast_succ t]
      refine mul_le_mul_of_nonneg_right ?_ T0
      have := div_le_div_of_nonneg_right (searchCost_succ t) a0.le
      rw [add_div] at this
      linarith only [this]
    have inside : k ≤ N := h.count ▸ s.2.2.is_le
    have t0 : (0 : ℝ) ≤ t / 2 ^ 21 := by positivity
    rw [Nat.cast_succ]
    by_cases reach : N < k + max 256 (3 * (t + 1) / 5 + 1)
    swap
    · -- too many coordinates are left, and the bound is trivial
      have : (1 : ℝ) ≤ 1.05 ^ (N - k) * 0.97144 ^ (t + 1) := by
        refine (one_le_pow_iff_of_nonneg (by positivity) (n := 5) (by omega)).1 ?_
        calc (1 : ℝ) ≤ (1.05 ^ 3 * 0.97144 ^ 5) ^ (t + 1) := one_le_pow₀ (by norm_num)
          _ ≤ _ := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 5]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      rw [shortfall, ite_eq_right (by omega)]
      exact le_trans (by linarith only [this, t0]) (Law.pr_nonneg _ _)
    obtain ⟨forward, safe⟩ := moves H works Y π k s late h reach (good k le_rfl)
    have potential : 0 ≤ shortfall N (min (k + 1) N) t ∧ 1.05 * shortfall N (min (k + 1) N) t ≤ shortfall N k t ∧
        shortfall N k (t + 1) = 0.97144 * shortfall N k t := by
      unfold shortfall
      refine ⟨by positivity, ?_, by split_ifs <;> ring⟩
      split_ifs
      · simp
      · rw [mul_zero]; positivity
      · omega
      · rw [show N - k = N - min (k + 1) N + 1 by omega]; exact le_of_eq (by ring)
    have mean : ((round H s).ex fun s => (if At Y π (min (k + 1) N) s ∨ At Y π k s then 1 else 0) - (shortfall N k t + t / 2 ^ 21) +
        shortfall N k t / 21 * if At Y π (min (k + 1) N) s then 1 else 0) ≤ ((round H s).bind (finish H)).pr (At Y π N) := by
      refine Law.ex_mono _ fun s' => show _ ≤ (finish H s').pr (At Y π N) from ?_
      by_cases next : At Y π (min (k + 1) N) s'
      · rw [ite_eq_left (.inl next), ite_eq_left next]
        linarith only [wins H works Y π _ s' (by omega) next fun k' le => good k' (by omega), potential.2.1]
      by_cases same : At Y π k s'
      · rw [ite_eq_left (.inr same), ite_eq_right next]
        linarith only [wins H works Y π k s' late same good]
      · rw [ite_eq_right (not_or.2 ⟨next, same⟩), ite_eq_right next]
        linarith only [(finish H s').pr_nonneg (At Y π N), potential.1, potential.2.1, t0]
    rw [Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq] at mean
    have nonneg : 0 ≤ shortfall N k t := by linarith only [potential.1, potential.2.1]
    linarith only [mean, safe, potential.2.2, nonneg, mul_le_mul_of_nonneg_left forward nonneg]

/-- **A pass**, with `b` scans and `27 * t` searches. Each bad candidate of the first coordinates lowers its chance, and the later
coordinates must have none. -/
theorem exists_pass (runs : Quantum G coin T) (sizes : Sizes N T a) (pos : 0 < u) {t : ℕ} (few : 27 * t ≤ 10000)
    (enough : N + 128 ≤ u + 16 * t) (b : ℕ) :
    ∃ pass : LongHash → State p N → Law (State p N),
      Quantum G pass ((b * ((N + 1) * (8.08 / a + 4.1)) + (searchCost (27 * t) / a + 9 * (27 * t : ℕ) + 1)) * T) ∧
      ∀ H, Works (coin H) a u Bad → ∀ Y π k s, u ≤ k → k + b ≤ N → At Y π k s → (∀ k' ≥ k + b, ∀ i, ¬Bad Y k' i) →
        (∏ i ∈ Finset.range b, (1 - (N + 1) / 2 ^ 21) / (1 + num (Bad Y (k + i)))) * 0.993 ≤ (pass H s).pr (At Y π N) := by
  classical
  induction b with
  | zero =>
    obtain ⟨finish, cost, wins⟩ := exists_searches u Bad runs sizes pos (27 * t) (by omega)
    refine ⟨finish, cost.mono (by simp), fun H works Y π k s late _ h good => le_trans ?_ (wins H works Y π k s late h good)⟩
    have rare : shortfall N k (27 * t) ≤ 0.002 := by
      unfold shortfall
      split_ifs
      · norm_num
      refine le_of_mul_le_mul_left (a := (1.05 : ℝ) ^ 128) ?_ (by positivity)
      calc _ ≤ (1.05 : ℝ) ^ (16 * t) * 0.97144 ^ (27 * t) := by
            rw [← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ ≤ 1 := by rw [pow_mul, pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
        _ ≤ _ := by norm_num
    have : ((27 * t : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast few
    rw [Finset.prod_range_zero]
    linarith only [rare, this]
  | succ b ih =>
    obtain ⟨pass, cost, wins⟩ := ih
    obtain ⟨scan, cost', moves⟩ := exists_scan u Bad runs sizes
    refine ⟨_, (cost'.andThen cost).mono (le_of_eq (by push_cast; ring)), fun H works Y π k s late room h good => ?_⟩
    have forward := moves H works Y π k s late h
    rw [min_eq_left (by omega)] at forward
    have short : (N : ℝ) + 1 ≤ 2 ^ 14 := by exact_mod_cast sizes.short
    rw [Finset.prod_range_succ', mul_right_comm]
    refine (mul_le_mul_of_nonneg_left forward (mul_nonneg (Finset.prod_nonneg fun i _ =>
      div_nonneg (by linarith only [short]) (add_nonneg zero_le_one (num_nonneg _))) (by norm_num))).trans ?_
    rw [Law.pr_eq, ← Law.ex_const_mul, Law.pr_bind]
    refine Law.ex_mono _ fun s' => ?_
    split_ifs with next
    · simpa only [mul_one, add_assoc, add_comm (1 : ℕ)] using wins H works Y π (k + 1) s' (by omega) (by omega) next fun k' le => good k' (by omega)
    · rw [mul_zero]; exact Law.pr_nonneg _ _

end EKEX.Inverter
