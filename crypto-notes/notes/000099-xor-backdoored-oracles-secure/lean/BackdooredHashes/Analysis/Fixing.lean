import BackdooredHashes.Simulator

/-!
# Fixing one position

The simulator's bookkeeping can also be run in the real world, by fixing each position to its true bits after random
erasures. This file describes one such step and compares it with the simulator's `choice`. There are two cases,
according to whether the distinguisher has already read the position.
-/

noncomputable section
namespace BackdooredHashes.State

variable {I : Type} (P : Parameters) (σ : State I) (j : I)

/-- The law of `xⱼ ⊕ yⱼ` for a random pair of candidates. -/
def xorAt : Law Bit := σ.pairs.map fun t => t.1 j + t.2 j

/-- Its bias `aⱼ bⱼ`, the product of the biases of the two bits. -/
def xorBias : ℝ := bias σ.X j * bias σ.Y j

/-- The mean of `φ` when the position is fixed to `(x̂ⱼ, ŷⱼ)`, for a random pair of candidates. -/
def meanUnread (φ : Symbols → ℝ) : ℝ := (symbol P.η σ.X j).ex fun u => (symbol P.η σ.Y j).ex fun w => φ (u, w)

/-- The part of that mean that is relevant when the distinguisher has read `b` at this position: nothing is erased, and
the two bits have the XOR `b`. It is doubled, because the reading had probability `1 / 2`. -/
def meanRead (b : Bit) (φ : Symbols → ℝ) : ℝ :=
  (1 - P.η) ^ 2 * σ.pairs.ex fun t => (if t.1 j + t.2 j = b then 2 else 0) * φ (some (t.1 j), some (t.2 j))

/-- The part in which something is erased. It is the same in both worlds. -/
def erasedPart (φ : Symbols → ℝ) : ℝ :=
  P.η * (1 - P.η) * ((σ.X.ex fun x => φ (some (x j), none)) + σ.Y.ex fun y => φ (none, some (y j))) +
    P.η ^ 2 * φ (none, none)

theorem abs_xorBias_le : |σ.xorBias j| ≤ |bias σ.Y j| := by
  rw [xorBias, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_bias_le_one _ _)

theorem ex_xorAt (φ : Bit → ℝ) : (σ.xorAt j).ex φ = (1 + σ.xorBias j) / 2 * φ 0 + (1 - σ.xorBias j) / 2 * φ 1 := by
  have inner (u : Bit) := ex_bit σ.Y j fun w => φ (u + w)
  refine (ex_bit σ.X j fun u => σ.Y.ex fun y => φ (u + y j)).trans ?_
  simp only [inner]
  simp only [sum_bit, chance_eq, xorBias, bitSign_zero, bitSign_one, add_zero, zero_add, CharTwo.add_self_eq_zero]
  ring

theorem meanUnread_eq (φ : Symbols → ℝ) : σ.meanUnread P j φ =
    (1 - P.η) ^ 2 * (σ.pairs.ex fun t => φ (some (t.1 j), some (t.2 j))) + σ.erasedPart P j φ := by
  simp only [meanUnread, ex_symbol _ _ P.η_nonneg P.η_le_one, Law.ex_add, Law.ex_const_mul, erasedPart, pairs,
    Law.ex_prod]
  ring

theorem ex_choice (b : Bit) (φ : Symbols → ℝ) : (σ.choice P j b).ex φ =
    (1 - P.η) ^ 2 * ((σ.pairs.cond fun t => t.1 j + t.2 j = b).ex fun t => φ (some (t.1 j), some (t.2 j))) +
      σ.erasedPart P j φ := by
  simp [choice, ex_coin P.η_nonneg P.η_le_one, erasedPart, pairs, Law.ex_prod]
  ring

theorem ex_xorAt_choice (φ : Bit → Symbols → ℝ) : ((σ.xorAt j).ex fun b => (σ.choice P j b).ex (φ b)) =
    (1 - P.η) ^ 2 * (σ.pairs.ex fun t => φ (t.1 j + t.2 j) (some (t.1 j), some (t.2 j))) +
      (σ.xorAt j).ex fun b => σ.erasedPart P j (φ b) := by
  simp only [ex_choice, Law.ex_add, Law.ex_const_mul]
  rw [xorAt, σ.pairs.ex_ex_cond (fun t => t.1 j + t.2 j) fun b t => φ b (some (t.1 j), some (t.2 j))]

/-- If the oracle's bit had the law of `xⱼ ⊕ yⱼ`, the simulator's choice would be perfect. -/
theorem choice_perfect (φ : Symbols → ℝ) : ((σ.xorAt j).ex fun b => (σ.choice P j b).ex φ) = σ.meanUnread P j φ := by
  rw [ex_xorAt_choice P σ j fun _ => φ, meanUnread_eq, Law.ex_const]

/-! ## A position that has been read -/

variable (b : Bit) {φ ψ : Symbols → ℝ}

theorem meanRead_add : (σ.meanRead P j b fun s => φ s + ψ s) = σ.meanRead P j b φ + σ.meanRead P j b ψ := by
  simp only [meanRead, mul_add, Law.ex_add]

theorem meanRead_const_mul (c : ℝ) : (σ.meanRead P j b fun s => c * φ s) = c * σ.meanRead P j b φ := by
  simp only [meanRead, ← Law.ex_const_mul]
  exact Law.ex_congr _ fun _ => by ring

theorem meanRead_nonneg (h : ∀ s, 0 ≤ φ s) : 0 ≤ σ.meanRead P j b φ :=
  mul_nonneg (sq_nonneg _) (Law.ex_nonneg _ _ fun _ => mul_nonneg (by split_ifs <;> norm_num) (h _))

theorem meanRead_le (h : ∀ s, 0 ≤ φ s) :
    σ.meanRead P j b φ ≤ σ.pairs.ex fun t => (if t.1 j + t.2 j = b then 2 else 0) * φ (some (t.1 j), some (t.2 j)) :=
  mul_le_of_le_one_left (Law.ex_nonneg _ _ fun _ => mul_nonneg (by split_ifs <;> norm_num) (h _))
    (pow_le_one₀ (sub_nonneg.2 P.η_le_one) (sub_le_self _ P.η_nonneg))

theorem erasedPart_mono (h : ∀ s, φ s ≤ ψ s) : σ.erasedPart P j φ ≤ σ.erasedPart P j ψ := by
  have := sub_nonneg.2 P.η_le_one
  unfold erasedPart
  gcongr <;> exact h _

theorem erasedPart_const (c : ℝ) : (σ.erasedPart P j fun _ => c) = (1 - (1 - P.η) ^ 2) * c := by
  simp only [erasedPart, Law.ex_const]
  ring

/-- A guess of the bit that was read is right half the time. This is inequality (7.1), for one position. -/
theorem meanRead_le_two_mul (h : ∀ s, 0 ≤ φ s) : σ.meanRead P j b φ ≤ 2 * σ.meanUnread P j φ := by
  have erased := σ.erasedPart_mono P j h
  have kept : σ.meanRead P j b φ ≤ (1 - P.η) ^ 2 * σ.pairs.ex fun t => 2 * φ (some (t.1 j), some (t.2 j)) :=
    mul_le_mul_of_nonneg_left
      (Law.ex_mono _ fun t => mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (h _)) (sq_nonneg _)
  rw [erasedPart_const] at erased
  rw [Law.ex_const_mul] at kept
  rw [meanUnread_eq]
  linarith

/-- At a position that has been read, the simulator's choice is within `2 η + |aⱼ bⱼ|` of the real one. -/
theorem ex_choice_le {k : ℝ} (hk : 0 ≤ k) (hψ : ∀ s, 0 ≤ ψ s) (le_one : ∀ s, φ s ≤ 1) (le : ∀ s, φ s ≤ ψ s + k) :
    (σ.choice P j b).ex φ ≤ 2 * P.η + |σ.xorBias j| + σ.meanRead P j b ψ + k := by
  rw [ex_choice]
  set μ := σ.pairs.cond fun t => t.1 j + t.2 j = b
  have likely : 1 - |σ.xorBias j| ≤ 2 * σ.pairs.pr fun t => t.1 j + t.2 j = b := by
    change _ ≤ 2 * (σ.xorAt j).pr (· = b)
    rw [Law.pr_eq, ex_xorAt]
    rcases bit_cases b with rfl | rfl <;> simp <;> linarith [le_abs_self (σ.xorBias j), neg_abs_le (σ.xorBias j)]
  have read : σ.meanRead P j b ψ = (1 - P.η) ^ 2 *
      (2 * ((σ.pairs.pr fun t => t.1 j + t.2 j = b) * μ.ex fun t => ψ (some (t.1 j), some (t.2 j)))) := by
    rw [Law.pr_mul_ex_cond, ← Law.ex_const_mul _ 2, meanRead]
    exact congrArg _ (Law.ex_congr _ fun t => by split_ifs <;> simp)
  have one : (μ.ex fun t => φ (some (t.1 j), some (t.2 j))) ≤ 1 := μ.ex_le_const fun _ => le_one _
  have below : (μ.ex fun t => φ (some (t.1 j), some (t.2 j))) ≤ (μ.ex fun t => ψ (some (t.1 j), some (t.2 j))) + k :=
    (μ.ex_mono fun _ => le _).trans_eq (by rw [Law.ex_add, Law.ex_const])
  have nonneg := μ.ex_nonneg (fun t => ψ (some (t.1 j), some (t.2 j))) fun _ => hψ _
  have erased := (σ.erasedPart_mono P j le_one).trans_eq (σ.erasedPart_const P j 1)
  have small : 0 ≤ 1 - |σ.xorBias j| := sub_nonneg.2 ((σ.abs_xorBias_le j).trans (abs_bias_le_one _ _))
  -- Mix the two bounds on `φ`, with the weights `|aⱼ bⱼ|` and `1 - |aⱼ bⱼ|`.
  have mixed := add_le_add (add_le_add (mul_le_mul_of_nonneg_left one (abs_nonneg (σ.xorBias j)))
    (mul_le_mul_of_nonneg_left below small)) (mul_le_mul_of_nonneg_right likely nonneg)
  have kept : (1 - P.η) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.2 P.η_le_one) (sub_le_self _ P.η_nonneg)
  linarith [mul_le_mul_of_nonneg_right kept (add_nonneg (abs_nonneg (σ.xorBias j)) (mul_nonneg small hk)),
    mul_le_mul_of_nonneg_left mixed (sq_nonneg (1 - P.η)), mul_nonneg (abs_nonneg (σ.xorBias j)) hk, sq_nonneg P.η]

/-- **Reprogramming.** Up to the bias of `yⱼ`, we may draw `xⱼ` freely and overwrite `yⱼ` to suit the reading. -/
theorem meanRead_le_reprogrammed (h0 : ∀ s, 0 ≤ φ s) (h1 : ∀ s, φ s ≤ 1) :
    σ.meanRead P j b φ ≤ |bias σ.Y j| + σ.X.ex fun x => φ (some (x j), some (x j + b)) := by
  have each (u : Bit) : (σ.Y.ex fun y => (if u + y j = b then 2 else 0) * φ (some u, some (y j))) ≤
      |bias σ.Y j| + φ (some u, some (u + b)) := by
    have solve (u w b : Bit) : u + w = b ↔ w = u + b := by grind
    rw [ex_bit σ.Y j fun w => (if u + w = b then 2 else 0) * φ (some u, some w),
      Finset.sum_eq_single (u + b) (fun w _ hw => by simp [solve u w b, hw]) (by simp), ite_eq_left ((solve _ _ _).2 rfl)]
    linarith [mul_le_mul_of_nonneg_right (chance_le σ.Y j (u + b)) (h0 (some u, some (u + b))),
      mul_le_mul_of_nonneg_left (h1 (some u, some (u + b))) (abs_nonneg (bias σ.Y j))]
  refine (σ.meanRead_le P j b h0).trans ((σ.X.ex_mono fun x => each (x j)).trans_eq ?_)
  rw [Law.ex_add, Law.ex_const]

/-! ## Fixing does not change the tables on average -/

variable [DecidableEq I]

theorem ex_pairs_fix (F : Bit → (I → Bit) × (I → Bit) → ℝ) :
    (σ.pairs.ex fun t => (σ.fix j (some (t.1 j), some (t.2 j))).pairs.ex (F (t.1 j + t.2 j))) =
      σ.pairs.ex fun t => F (t.1 j + t.2 j) t := by
  simp only [pairs, fix, Law.ex_prod]
  refine (σ.X.ex_congr fun x => ?_).trans (ex_restrict_some σ.X j fun u x => σ.Y.ex fun y => F (u + y j) (x, y))
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun x' => ex_restrict_some σ.Y j fun w y => F (x j + w) (x', y)

theorem erasedPart_pairs_fix (F : (I → Bit) × (I → Bit) → ℝ) :
    (σ.erasedPart P j fun s => (σ.fix j s).pairs.ex F) = (1 - (1 - P.η) ^ 2) * σ.pairs.ex F := by
  have left : (σ.X.ex fun x => (σ.fix j (some (x j), none)).pairs.ex F) = σ.pairs.ex F :=
    ex_restrict_some σ.X j fun _ x => σ.Y.ex fun y => F (x, y)
  have right : (σ.Y.ex fun y => (σ.fix j (none, some (y j))).pairs.ex F) = σ.pairs.ex F := by
    simp only [pairs, Law.ex_prod']
    exact ex_restrict_some σ.Y j fun _ y => σ.X.ex fun x => F (x, y)
  rw [erasedPart, left, right, show (σ.fix j (none, none)).pairs = σ.pairs from rfl]
  ring

end BackdooredHashes.State
