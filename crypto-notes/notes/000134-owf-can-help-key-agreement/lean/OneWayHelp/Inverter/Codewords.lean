import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Uniform

/-!
# A random codeword cannot be predicted at random positions

A function `φ` bets on the bits of a word at random positions. It can do well for a few words. But two random words
almost never agree in more than three quarters of their bits, so their graphs are nearly orthogonal, and the same bets
can do well for only a minute fraction of all words. This takes the place of Lemma 12.4 of the paper.
-/

noncomputable section
namespace OneWayHelp

variable {W O B : Type} [Fintype B]

/-- What the bets `φ` win if the result on the outcome `o` is `h o`. -/
def winnings (ν : Law O) (φ : O → B → ℝ) (h : O → B) : ℝ := ν.ex fun o => φ o (h o)

/-- The squared norm of the bets. -/
def stake (ν : Law O) (φ : O → B → ℝ) : ℝ := ν.ex fun o => ∑ b, φ o b ^ 2

theorem winnings_sq_le (ν : Law O) (φ : O → B → ℝ) (h : O → B) : winnings ν φ h ^ 2 ≤ stake ν φ :=
  (ν.ex_sq_le _).trans <| ν.ex_mono fun o =>
    Finset.single_le_sum (f := fun b => φ o b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (h o))

theorem stake_nonneg (ν : Law O) (φ : O → B → ℝ) : 0 ≤ stake ν φ :=
  ν.ex_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cauchy–Schwarz, against a combination of graphs with the coefficients `g`. -/
theorem two_mul_ex_winnings_le (μ : Law W) (ν : Law O) (φ : O → B → ℝ) (h : W → O → B) (g : W → ℝ) (t : ℝ) :
    2 * t * (μ.ex fun w => g w * winnings ν φ (h w)) ≤
      t ^ 2 * stake ν φ + μ.ex fun w => μ.ex fun w' => g w * g w' * ν.pr fun o => h w o = h w' o := by
  classical
  let G (o : O) (b : B) : ℝ := μ.ex fun w => g w * if b = h w o then 1 else 0
  have pair (o : O) (f : B → ℝ) : ∑ b, f b * G o b = μ.ex fun w => g w * f (h w o) := by
    simp only [G, ← Law.ex_const_mul, ← Law.ex_sum]
    exact μ.ex_congr fun w => by simp [mul_comm]
  have left : (μ.ex fun w => g w * winnings ν φ (h w)) = ν.ex fun o => ∑ b, φ o b * G o b := by
    simp only [pair, winnings, ← Law.ex_const_mul]
    exact Law.ex_comm ..
  have right : (μ.ex fun w => μ.ex fun w' => g w * g w' * ν.pr fun o => h w o = h w' o) =
      ν.ex fun o => ∑ b, G o b * G o b := by
    simp only [pair]
    rw [ν.ex_comm]
    refine μ.ex_congr fun w => ?_
    simp only [G, Law.pr_eq, ← Law.ex_const_mul, mul_assoc]
    exact Law.ex_comm ..
  rw [left, right, stake]
  simp only [← Law.ex_const_mul, ← Law.ex_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact ν.ex_mono fun o => Finset.sum_le_sum fun b _ => by nlinarith [sq_nonneg (t * φ o b - G o b)]

/-- If two independent words rarely collide with probability above `γ`, then the bets rarely win more than `√(2γ)` times
their norm. -/
theorem pr_wins_le (μ : Law W) (ν : Law O) {φ : O → B → ℝ} (hφ : ∀ o b, 0 ≤ φ o b) (h : W → O → B) {γ p : ℝ}
    (hγ : 0 < γ) (hp : 0 ≤ p) (far : ∀ w, (μ.pr fun w' => γ < ν.pr fun o => h w o = h w' o) ≤ γ * p ^ 2) :
    (μ.pr fun w => 2 * γ * stake ν φ < winnings ν φ (h w) ^ 2) ≤ p := by
  classical
  rcases (stake_nonneg ν φ).eq_or_lt with zero | pos
  · rwa [μ.pr_eq_zero fun w => not_lt.2 ((winnings_sq_le ν φ (h w)).trans (by rw [← zero, mul_zero]))]
  let g (w : W) : ℝ := if 2 * γ * stake ν φ < winnings ν φ (h w) ^ 2 then 1 else 0
  rw [Law.pr_eq]
  change μ.ex g ≤ p
  have a0 : 0 ≤ μ.ex g := μ.ex_nonneg _ fun w => by simp only [g]; split_ifs <;> norm_num
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ^ 2 = 2 * γ * stake ν φ :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have left : μ.ex g * θ ≤ μ.ex fun w => g w * winnings ν φ (h w) := by
    rw [← Law.ex_mul_const]
    refine μ.ex_mono fun w => ?_
    simp only [g]
    split_ifs with wins
    · simpa using le_of_sq_le_sq (hθ.trans_le wins.le) (ν.ex_nonneg _ fun _ => hφ ..)
    · simp
  have right : (μ.ex fun w => μ.ex fun w' => g w * g w' * ν.pr fun o => h w o = h w' o) ≤
      μ.ex fun w => g w * μ.ex g * γ + γ * p ^ 2 := μ.ex_mono fun w => by
    refine le_trans ?_ (add_le_add le_rfl (far w))
    rw [μ.pr_eq, ← Law.ex_const_mul, ← Law.ex_mul_const, ← Law.ex_add]
    refine μ.ex_mono fun w' => ?_
    have := ν.pr_le_one fun o => h w o = h w' o
    simp only [g]
    split_ifs <;> linarith
  rw [Law.ex_add, Law.ex_const, Law.ex_mul_const, Law.ex_mul_const] at right
  have key := ((mul_le_mul_of_nonneg_left left (by positivity)).trans
    (two_mul_ex_winnings_le μ ν φ h g (μ.ex g * θ / stake ν φ))).trans (add_le_add le_rfl right)
  have e₁ : 2 * (μ.ex g * θ / stake ν φ) * (μ.ex g * θ) = 2 * μ.ex g ^ 2 * (θ ^ 2 / stake ν φ) := by ring
  have e₂ : (μ.ex g * θ / stake ν φ) ^ 2 * stake ν φ = μ.ex g ^ 2 * (θ ^ 2 / stake ν φ) := by field_simp
  rw [e₁, e₂, hθ, mul_div_cancel_right₀ _ pos.ne'] at key
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith) hγ) hp

/-- A random word agrees with a fixed one in more than three quarters of its `h` bits with probability at most
`2^(-h/8)`. -/
theorem pr_agree_le {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (w : I → J → ZMod 2) :
    ((unif (I → J → ZMod 2)).pr fun w' => 3 / 4 < (unif (I × J)).pr fun i => w i.1 i.2 = w' i.1 i.2) ≤
      2 ^ (-(Fintype.card (I × J) / 8 : ℝ)) := by
  have tail := Law.hoeffding_count_upper (fun _ : I × J => unif (ZMod 2)) Finset.univ (fun i x => x = w i.1 i.2)
    (p := 1 / 2) (ε := 1 / 4) (fun i _ => by rw [pr_unif_eq]; simp) (by norm_num)
  rw [← pr_unif_equiv (Equiv.curry I J (ZMod 2)), unif_pi]
  refine ((Law.pr_mono _ fun x hx => ?_).trans tail).trans ?_
  · rw [pr_unif, lt_div_iff₀ (by exact_mod_cast Fintype.card_pos)] at hx
    refine le_trans (le_of_eq (by rw [Finset.card_univ]; ring)) (hx.le.trans_eq ?_)
    exact congrArg (fun s : Finset (I × J) => (s.card : ℝ)) (Finset.filter_congr fun i _ => eq_comm)
  · rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp, Finset.card_univ]
    nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Fintype.card (I × J))]

end OneWayHelp
