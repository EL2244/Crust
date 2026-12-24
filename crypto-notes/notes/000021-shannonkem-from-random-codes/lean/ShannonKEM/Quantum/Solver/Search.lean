import ShannonKEM.Quantum.Solver.Tails
/-!
# Guessing until a walk survives

Put a price on each run. The *profit* of a walk is its chance of surviving, less the price of its runs.
The *score* of a selection is the profit of all its walks, where a survivor counts against the selection
if it is useless. The score levels off for large profits, since only the first survivor counts.

If the mean score pays for the runs that are thrown away when a selection is dropped, then useful
selections turn up at a rate of at least that price. The proof bounds the probability of a miss from every
phase, by a number that falls exponentially with the runs that are left.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver.Plan
open Finset Real Classical
variable {Sel : Type} (T : Plan) {price ρ p : ℝ}

/-- The profit of a walk whose runs accept with probability `p`. -/
def profit (price p : ℝ) : ℝ := T.walk.alive p T.length - price * T.walk.duration p T.length

/-- The score of a selection that gets about `1 + ρ` walks. -/
def score (price ρ p : ℝ) (useful : Prop) : ℝ :=
  (T.profit price p - if useful then 0 else 41 / 20 * T.walk.alive p T.length) /
    (1 + ρ * T.profit price p)

/-- The bound on a miss for a walk at level `x`, if it is `A` for a walk that gives up at once, and
`bad` for one that survives. -/
def risk (price p A bad : ℝ) (x left : ℕ) : ℝ :=
  A * (1 - T.walk.survives p left x + price * ∑ i ∈ range left, T.walk.survives p i x) +
    bad * T.walk.survives p left x

theorem risk_zero (A bad : ℝ) (x : ℕ) : T.risk price p A bad x 0 = bad := by
  simp [risk, Walk.survives]

theorem risk_succ (A bad : ℝ) (x left : ℕ) : T.risk price p A bad x (left + 1) =
    A * price + p * T.risk price p A bad (x + T.walk.up) left + (1 - p) *
      if T.walk.up + T.walk.down ≤ x then T.risk price p A bad (x - T.walk.down) left else A := by
  rw [risk, sum_range_succ']
  split_ifs with h
  · simp only [risk, Walk.survives, ite_eq_left h, sum_add_distrib, ← mul_sum]
    ring
  · simp only [risk, Walk.survives, ite_eq_right h, mul_zero, add_zero, ← mul_sum]
    ring

theorem mean_risk (A bad : ℝ) :
    (1 - T.walk.balance) * (unif (Fin T.walk.up)).ex (fun u => T.risk price p A bad u T.length) =
      A * (1 - T.walk.balance - T.profit price p) + bad * T.walk.alive p T.length := by
  have up : (0 : ℝ) < T.walk.up := Nat.cast_pos.2 T.walk.up_pos
  have unit := T.walk.unit_pos
  have mean (i : ℕ) : (unif (Fin T.walk.up)).ex (fun u => T.walk.survives p i u) =
      T.walk.unit / T.walk.up * T.walk.alive p i := by
    rw [ex_unif, Fin.sum_univ_eq_sum_range (T.walk.survives p i), Fintype.card_fin, Walk.alive]
    field_simp
  simp only [risk, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_sum, mean, ← mul_sum,
    profit, Walk.duration, ← Walk.up_div]
  field_simp
  ring

section
variable (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

theorem survives_mem (n x : ℕ) : 0 ≤ T.walk.survives p n x ∧ T.walk.survives p n x ≤ 1 := by
  refine ⟨T.walk.survives_nonneg h0 h1 n x, ?_⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (T.walk.survives_succ_le h0 h1 n x).trans ih

theorem le_risk (price0 : 0 ≤ price) {A bad c : ℝ} (c0 : 0 ≤ c) (hA : c ≤ A) (hbad : c ≤ bad)
    (x left : ℕ) : c ≤ T.risk price p A bad x left := by
  obtain ⟨s0, s1⟩ := T.survives_mem h0 h1 left x
  have time := sum_nonneg fun i (_ : i ∈ range left) => (T.survives_mem h0 h1 i x).1
  rw [risk]
  linarith [mul_nonneg (c0.trans hA) (mul_nonneg price0 time), mul_le_mul_of_nonneg_right hbad s0,
    mul_le_mul_of_nonneg_right hA (sub_nonneg.2 s1)]

/-- **One batch.** Each run that is left lowers the bound by a factor `1 - z`. At the end of the batch,
the bound is `d` for a new selection, and `d h` for a new walk on the present one. -/
theorem after_ge {z L d A bad h : ℝ} {f : Phase → ℝ} (quit : 0 ≤ T.quit ∧ T.quit ≤ 1)
    (price0 : 0 ≤ price) (hz : 0 ≤ z ∧ z ≤ 1)
    (slower : ∀ k ≤ max T.length T.batch, z * (1 + price * k) ≤ price)
    (L0 : 0 ≤ L) (d0 : 0 ≤ d) (A0 : 0 ≤ A)
    (hA : T.quit * (1 + price * (T.batch - 1)) + (1 - T.quit) * h ≤ A)
    (restart : ∀ k ≤ T.batch, (unif (Fin T.walk.up)).ex
      (fun u => T.risk price p (d * (1 - z) ^ k * A) bad u T.length) ≤ d * (1 - z) ^ k * h)
    (waiting : L * (1 - d) ≤ f .waiting)
    (walking : ∀ x, ∀ left ≤ T.length, L * (1 - T.risk price p (d * A) bad x left) ≤ f (.walking x left))
    {k : ℕ} (hk : k ≤ T.batch) (x : ℕ) {left : ℕ} (hleft : left ≤ T.length) :
    L * (1 - T.risk price p (d * (1 - z) ^ k * A) bad x left) ≤ T.after p f k (.walking x left) := by
  have idle (k : ℕ) : T.after p f k .waiting = f .waiting := by
    induction k with
    | zero => rfl
    | succ k ih => simp [after, Walk.move, ih, ← add_mul, Law.ex_const]
  have decay (k : ℕ) : 0 ≤ d * (1 - z) ^ k := mul_nonneg d0 (pow_nonneg (sub_nonneg.2 hz.2) k)
  have wasted (k : ℕ) (hk : k ≤ T.batch) : d ≤ d * (1 - z) ^ k * (1 + price * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := mul_le_mul_of_nonneg_left (slower (k + 1) (le_max_of_le_right hk)) (decay k)
      rw [pow_succ]
      push_cast at this ⊢
      linarith [ih (by omega)]
  induction k generalizing x left with
  | zero => simpa only [pow_zero, mul_one, after] using walking x left hleft
  | succ k ih =>
    replace ih x left (h : left ≤ T.length) := ih (by omega) x h
    rcases left with _ | left
    · simpa [after, Walk.move, risk_zero, ← add_mul, Law.ex_const] using ih x 0 hleft
    have anew : L * (1 - d * (1 - z) ^ k * A) ≤ T.anew.ex (T.after p f k) := by
      have again : L * (1 - d * (1 - z) ^ k * h) ≤ T.start.ex (T.after p f k) := by
        refine le_trans ?_ (Law.ex_mono (unif (Fin T.walk.up)) fun u => ih u _ le_rfl)
        rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const]
        exact mul_le_mul_of_nonneg_left (by linarith [restart k (by omega)]) L0
      have rest : (k : ℝ) + 1 ≤ T.batch := by exact_mod_cast hk
      have drop : L * (1 - d * (1 - z) ^ k * (1 + price * (T.batch - 1))) ≤ f .waiting := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ L0) waiting
        linarith [wasted k (by omega), mul_le_mul_of_nonneg_left rest (mul_nonneg (decay k) price0)]
      rw [anew, Law.ex_bind, ex_coin quit.1 quit.2, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, Law.ex_pure,
        idle]
      linarith [mul_le_mul_of_nonneg_left drop quit.1,
        mul_le_mul_of_nonneg_left again (sub_nonneg.2 quit.2),
        mul_le_mul_of_nonneg_left hA (mul_nonneg L0 (decay k))]
    -- The price of this run pays for one more factor `1 - z`.
    have pays : T.risk price p (d * (1 - z) ^ k * A) bad x (left + 1) - d * (1 - z) ^ k * A * price ≤
        T.risk price p (d * (1 - z) ^ (k + 1) * A) bad x (left + 1) := by
      have time := sum_le_sum fun i (_ : i ∈ range (left + 1)) => (T.survives_mem h0 h1 i x).2
      rw [sum_const, card_range, nsmul_eq_mul] at time
      have : z * (1 - T.walk.survives p (left + 1) x +
          price * ∑ i ∈ range (left + 1), T.walk.survives p i x) ≤ price := by
        linarith [slower _ (le_max_of_le_left hleft),
          mul_nonneg hz.1 (T.survives_mem h0 h1 (left + 1) x).1,
          mul_le_mul_of_nonneg_left time (mul_nonneg hz.1 price0)]
      rw [risk, risk, pow_succ]
      linarith [mul_le_mul_of_nonneg_left this (mul_nonneg (decay k) A0)]
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left pays 1) L0) ?_
    have accept := mul_le_mul_of_nonneg_left (ih (x + T.walk.up) left (by omega)) h0
    rw [risk_succ, after]
    simp only [Walk.move, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [Law.ex_const]
      linarith [mul_le_mul_of_nonneg_left (ih (x - T.walk.down) left (by omega)) (sub_nonneg.2 h1)]
    · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
      linarith [mul_le_mul_of_nonneg_left anew (sub_nonneg.2 h1)]

/-- The bounds `A` and `h` of a selection, for a walk that has just given up and for a new one. They
solve the two equations that lead from each to the other. -/
theorem exists_bounds (useful : Prop) {w : ℝ} (price0 : 0 ≤ price) (ρ0 : 0 ≤ ρ) (w0 : 0 ≤ w)
    (quit : T.quit = 1 / (1 + ρ * (1 - T.walk.balance))) (pos : 0 < 1 + ρ * T.profit price p) :
    let h := (1 + w) * (1 - (ρ + 1 / (1 - T.walk.balance)) * T.score price ρ p useful)
    let bad : ℝ := if useful then 0 else 1
    ∃ A, bad ≤ A ∧ T.quit * (1 + w) + (1 - T.quit) * h ≤ A ∧ ∀ d : ℝ, 49 / 100 ≤ d →
      (unif (Fin T.walk.up)).ex (fun u => T.risk price p (d * A) bad u T.length) ≤ d * h := by
  intro h bad
  have b0 : 0 < 1 - T.walk.balance :=
    T.walk.up_div ▸ div_pos (Nat.cast_pos.2 T.walk.up_pos) T.walk.unit_pos
  have alive := T.walk.alive_nonneg h0 h1 T.length
  have solves : T.score price ρ p useful * (1 + ρ * T.profit price p) =
      T.profit price p - 41 / 20 * (bad * T.walk.alive p T.length) := by
    rw [score, div_mul_cancel₀ _ pos.ne']
    by_cases u : useful <;> simp [bad, u]
  refine ⟨(1 + w) * (1 - ρ * T.score price ρ p useful), ?_, le_of_eq ?_, fun d hd => ?_⟩
  · by_cases u : useful <;> simp only [bad, u, ite_true, ite_false] at solves ⊢
    · exact mul_nonneg (by linarith) (le_of_mul_le_mul_right
        (by linarith [congrArg (ρ * ·) solves]) pos)
    · have time := mul_nonneg price0 (show 0 ≤ T.walk.duration p T.length from
        sum_nonneg fun i _ => T.walk.alive_nonneg h0 h1 i)
      have : T.score price ρ p False ≤ 0 :=
        le_of_mul_le_mul_right (by rw [solves, profit]; linarith) pos
      linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (1 + w) * ρ by positivity)]
  · have : 0 < 1 + ρ * (1 - T.walk.balance) := by positivity
    simp only [h, quit]
    generalize 1 - T.walk.balance = b at b0 this
    field_simp
    ring
  · have bad0 : 0 ≤ bad * T.walk.alive p T.length :=
      mul_nonneg (by simp only [bad]; split_ifs <;> norm_num) alive
    have more : 49 / 100 ≤ d * (1 + w) := by linarith [mul_nonneg (show 0 ≤ d by linarith) w0]
    refine le_of_mul_le_mul_left ?_ b0
    rw [mean_risk, show (1 - T.walk.balance) * (d * h) = d * (1 + w) *
      ((1 - T.walk.balance) * (1 - ρ * T.score price ρ p useful) - T.score price ρ p useful) by
        simp only [h]; field_simp; ring]
    linarith [congrArg (d * (1 + w) * ·) solves, mul_le_mul_of_nonneg_right more bad0]

end

theorem search_nonneg {μ : Law Sel} {rate payoff : Sel → ℝ} (hrate : ∀ σ, 0 ≤ rate σ ∧ rate σ ≤ 1)
    (payoff0 : ∀ σ, 0 ≤ payoff σ) (n : ℕ) (σ : Sel) (φ : Phase) : 0 ≤ T.search μ rate payoff n σ φ := by
  induction n generalizing σ φ with
  | zero => exact payoff0 σ
  | succ n ih =>
    have batch (σ k φ) : 0 ≤ T.after (rate σ) (T.search μ rate payoff n σ) k φ := by
      induction k generalizing φ with
      | zero => exact ih σ φ
      | succ k ih =>
        exact Law.ex_nonneg _ _ fun _ =>
          add_nonneg (mul_nonneg (hrate σ).1 (ih _)) (mul_nonneg (sub_nonneg.2 (hrate σ).2) (ih _))
    cases φ <;> rw [search]
    exacts [μ.ex_nonneg _ fun σ => Law.ex_nonneg _ _ (batch σ _), batch ..]

/-- **The search succeeds** after about `ln 2 / price` runs. -/
theorem search_succeeds {μ : Law Sel} {rate payoff : Sel → ℝ} {useful : Sel → Prop} {L waste : ℝ}
    (hrate : ∀ σ, 0 ≤ rate σ ∧ rate σ ≤ 1) (L0 : 0 ≤ L) (payoff0 : ∀ σ, 0 ≤ payoff σ)
    (hL : ∀ σ, useful σ → L ≤ payoff σ) (price0 : 0 ≤ price) (ρ0 : 0 ≤ ρ) (batch0 : 0 < T.batch)
    (quit : T.quit = 1 / (1 + ρ * (1 - T.walk.balance)))
    (short : price * T.length ≤ 1 / 2500 ∧ price * T.batch ≤ 1 / 2500)
    (pos : ∀ σ, 0 < 1 + ρ * T.profit price (rate σ)) (waste0 : 0 ≤ waste)
    (trade : T.batch - 1 ≤ ρ * waste)
    (worth : price * waste ≤ μ.ex fun σ => T.score price ρ (rate σ) (useful σ)) {n : ℕ}
    (enough : 6982 / 10000 ≤ price * (n * T.batch : ℕ)) (σ : Sel) :
    502 / 1000 * L ≤ T.search μ rate payoff n σ .waiting := by
  have one : (1 : ℝ) ≤ T.batch := by exact_mod_cast batch0
  have w0 := mul_nonneg price0 (sub_nonneg.2 one)
  have b0 : 0 < 1 - T.walk.balance :=
    T.walk.up_div ▸ div_pos (Nat.cast_pos.2 T.walk.up_pos) T.walk.unit_pos
  have chance : 0 ≤ T.quit ∧ T.quit ≤ 1 := by
    rw [quit]
    exact ⟨by positivity, div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨z, hz⟩ : ∃ z, price = 2501 / 2500 * z := ⟨2500 / 2501 * price, by ring⟩
  have z0 : 0 ≤ z := by linarith
  have z1 : 0 < 1 - z := by linarith [short.2]
  have slower (k : ℕ) (hk : k ≤ max T.length T.batch) : z * (1 + price * k) ≤ price := by
    suffices price * k ≤ 1 / 2500 by linarith [mul_le_mul_of_nonneg_left this z0]
    rcases le_max_iff.1 hk with h | h <;>
      linarith [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 h) price0, short.1, short.2]
  choose A bad_le hA restart using fun σ =>
    T.exists_bounds (hrate σ).1 (hrate σ).2 (useful σ) price0 ρ0 w0 quit (pos σ)
  have bad0 σ : (0 : ℝ) ≤ if useful σ then 0 else 1 := by split_ifs <;> norm_num
  have A0 σ := (bad0 σ).trans (bad_le σ)
  -- On average, a new selection is no worse than waiting.
  have mean : μ.ex (fun σ => (1 + price * (T.batch - 1)) *
      (1 - (ρ + 1 / (1 - T.walk.balance)) * T.score price ρ (rate σ) (useful σ))) ≤ 1 := by
    rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    generalize (μ.ex fun σ => T.score price ρ (rate σ) (useful σ)) = S at worth
    have : price * (T.batch - 1) ≤ (ρ + 1 / (1 - T.walk.balance)) * S := by
      linarith [mul_le_mul_of_nonneg_left trade price0, mul_le_mul_of_nonneg_left worth ρ0,
        mul_nonneg (one_div_pos.2 b0).le ((mul_nonneg price0 waste0).trans worth)]
    linarith [mul_nonneg w0 (w0.trans this)]
  suffices ∀ (n : ℕ) (d : ℝ), 49 / 100 ≤ d → (1 - z) ^ (n * T.batch) ≤ d → ∀ σ,
      L * (1 - d) ≤ T.search μ rate payoff n σ .waiting ∧ ∀ x, ∀ left ≤ T.length,
        L * (1 - T.risk price (rate σ) (d * A σ) (if useful σ then 0 else 1) x left) ≤
          T.search μ rate payoff n σ (.walking x left) by
    refine le_trans (by linarith) (this n (498 / 1000) (by norm_num) ?_ σ).1
    generalize n * T.batch = m at enough
    have two := add_one_le_exp (m * z - log 2)
    rw [exp_sub, exp_log two_pos] at two
    refine (pow_le_pow_left₀ z1.le (show _ ≤ exp (-z) by linarith [add_one_le_exp (-z)]) m).trans ?_
    rw [← exp_nat_mul, mul_neg, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    rw [hz] at enough
    linarith only [Real.log_two_lt_d9, two, enough]
  intro n
  induction n with
  | zero =>
    intro d _ d1 σ
    rw [Nat.zero_mul, pow_zero] at d1
    refine ⟨le_trans (by linarith [mul_le_mul_of_nonneg_left d1 L0]) (payoff0 σ), fun x left _ => ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (T.le_risk (hrate σ).1 (hrate σ).2 price0
      (bad0 σ) ((bad_le σ).trans (le_mul_of_one_le_left (A0 σ) d1)) le_rfl x left) 1) L0) ?_
    rw [search]
    split_ifs with h
    exacts [by linarith [hL σ h], by linarith [payoff0 σ]]
  | succ n ih =>
    intro d floor decay
    obtain ⟨d, rfl⟩ : ∃ d', d = d' * (1 - z) ^ T.batch := ⟨_, (div_mul_cancel₀ d (pow_pos z1 _).ne').symm⟩
    have d0 : 0 ≤ d := le_of_mul_le_mul_right (by linarith only [floor]) (pow_pos z1 T.batch)
    have above (k : ℕ) (hk : k ≤ T.batch) : 49 / 100 ≤ d * (1 - z) ^ k :=
      floor.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z1.le (by linarith only [z0]) hk) d0)
    rw [Nat.succ_mul, pow_add] at decay
    replace ih := ih d (by simpa using above 0 (Nat.zero_le _))
      (le_of_mul_le_mul_right decay (pow_pos z1 _))
    have walking σ x left (hleft : left ≤ T.length) := T.after_ge (hrate σ).1 (hrate σ).2
      chance price0 ⟨z0, by linarith only [z1]⟩ slower L0 d0 (A0 σ) (hA σ)
      (fun k hk => restart σ _ (above k hk)) (ih σ).1 (ih σ).2 le_rfl x hleft
    refine fun σ => ⟨?_, fun x left hleft => by rw [search]; exact walking σ x left hleft⟩
    rw [search]
    refine le_trans ?_ (μ.ex_mono fun σ =>
      Law.ex_mono (unif (Fin T.walk.up)) fun u => walking σ u _ le_rfl)
    simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_const]
    refine mul_le_mul_of_nonneg_left
      (sub_le_sub_left ((μ.ex_mono fun σ => restart σ _ floor).trans ?_) 1) L0
    rw [Law.ex_const_mul]
    exact mul_le_of_le_one_right (by linarith only [floor]) mean

end ShannonKEM.KEM.Solver.Plan
