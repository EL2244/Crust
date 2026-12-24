import ShortCollisions.Deletion.Budget
import Shared.LinearAlgebra.Logb

/-!
# Deleting few edges removes all funnels

It remains to say which runs are old. If they are a fraction `1 / k` of all runs, then there are about `S κ / k` accidents at their
vertices, and each other vertex is shared by about `k` runs, which costs `S k` deletions. The best choice is `k = √κ`.
-/

noncomputable section
namespace ShortCollisions.MD
open Real Fintype Deletion

variable {V Block α : Type} [Fintype V] {S T h : ℕ}

/-- If a fraction `1 / k` of the runs is old, then a vertex that is not old is shared by at most about `k lg N` runs. -/
theorem Light.sparse {runs : Fin S → Strategy (V × Block) V α} {H : V × Block → V} (light : Light runs T H) {k : ℝ} (pos : 0 < k)
    (j : ℕ) : Setting.Sparse (T := T) ⟨runs, ⌊S / k⌋₊, j⟩ H (20 * lg (card V) * k) := fun v recent => by
  have shared := light.2 v ⌊S / k⌋₊ S le_rfl fun ρ old visits => recent ⟨ρ, old, visits⟩
  simp only [Fin.is_lt, true_and] at shared
  have many : S ≤ (⌊S / k⌋₊ + 1) * k := (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le
  refine le_of_mul_le_mul_left (shared.trans ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left many (show 0 ≤ lg (card V) from logb_two_natCast_nonneg _)]

/-- With the error `z = 6 S lg N`, all uses of the betting lemma together fail with probability at most `N ^ (-5 S)`. -/
theorem exceptions_le {N : ℕ} (hN : 16 ≤ N) (hS : 1 ≤ S) : (2 ^ S + 5) * exp (-(6 * S * lg N)) ≤ (N : ℝ)⁻¹ ^ (5 * S) := by
  have large : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0 : ℝ) < N := by linarith
  have few : (2 : ℝ) ^ S + 5 ≤ N ^ S :=
    calc (2 : ℝ) ^ S + 5 ≤ 2 ^ S * 8 ^ S := by
          nlinarith [one_le_pow₀ (n := S) (by norm_num : (1 : ℝ) ≤ 2), le_self_pow₀ (n := S) (by norm_num : (1 : ℝ) ≤ 8) (by omega)]
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith) S
  have rare : exp (-(6 * S * lg N)) ≤ (N : ℝ)⁻¹ ^ (S + 5 * S) :=
    calc exp (-(6 * S * lg N)) = exp (-lg N) ^ (S + 5 * S) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ exp (-log N) ^ (S + 5 * S) :=
          pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (neg_le_neg (log_le_logb_two (by linarith)))) _
      _ = _ := by rw [exp_neg, exp_log pos]
  refine (mul_le_mul few rare (exp_pos _).le (by positivity)).trans (le_of_eq ?_)
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul]

/-- **Stateless runs build no funnels.** With `κ = S T² / N` and `χ ≈ S T j / N`, deleting about `S √κ + S T χ ^ h` edges leaves at
most `h` merges within `j` steps above any vertex. This is the paper's proposition on deleting few edges. -/
theorem few_deletions {V Block : Type} [Fintype V] [Nonempty V] [Fintype Block] {S T h : ℕ}
    (hN : 16 ≤ card V) (hS : 1 ≤ S) (hT : 1 ≤ T) (hh : 1 ≤ h) (birthday : T ^ 2 ≤ card V) (j : ℕ) :
    Overwhelmingly V Block S T fun H G => ∃ X : V × Block → Prop, Narrow H (fun x => G x ∧ ¬X x) j h ∧
      count X ≤ 2 ^ 17 * h ^ 3 *
        (lg (card V) ^ 2 * S * (1 + √(S * T ^ 2 / card V)) + S * T * (2 ^ 14 * h ^ 2 * (j + 1) * (S * T) / card V) ^ h) := by
  intro α runs
  have oneL : 1 ≤ lg (card V) := one_le_logb one_lt_two (by exact_mod_cast (by omega : 2 ≤ card V))
  have oneH : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have posS : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have root := sqrt_nonneg (S * T ^ 2 / card V)
  have square := sq_sqrt (show (0 : ℝ) ≤ S * T ^ 2 / card V by positivity)
  generalize hk : 1 + √(S * T ^ 2 / card V) = k
  have oneK : 1 ≤ k := by linarith
  have posK : 0 < k := by linarith
  -- The first `S / k` runs are old.
  have usually := Setting.usually_narrow (T := T) ⟨runs, ⌊S / k⌋₊, j⟩ hS hT hh birthday (ν := 20 * lg (card V) * k)
    (z := 6 * S * lg (card V)) (by nlinarith) (by nlinarith) rfl rfl
  refine ((Law.pr_mono _ ?_).trans usually).trans (exceptions_le hN hS)
  refine fun H ⟨light, fails⟩ narrow => fails ((narrow (light.sparse posK j)).imp fun X hX => ⟨hX.1, hX.2.trans ?_⟩)
  -- The accidents at their vertices cost no more than the sharing of the other vertices does.
  have old : (⌊S / k⌋₊ : ℝ) * (S * T ^ 2 / card V) ≤ S * k :=
    calc _ ≤ S / k * k ^ 2 := mul_le_mul (Nat.floor_le (by positivity)) (by rw [← hk]; nlinarith) (by positivity) (by positivity)
      _ = _ := by field_simp
  have tail : (0 : ℝ) ≤ S * T * (2 ^ 14 * h ^ 2 * (j + 1) * (S * T) / card V) ^ h := by positivity
  dsimp only
  generalize (S : ℝ) * T * (2 ^ 14 * h ^ 2 * (j + 1) * (S * T) / card V) ^ h = t at tail ⊢
  generalize lg (card V) = ℓ at oneL ⊢
  have posL : 0 < ℓ := by linarith
  have h₁ : (1 : ℝ) ^ 3 * 1 ^ 2 * S * k ≤ h ^ 3 * ℓ ^ 2 * S * k := by gcongr
  have h₂ : (1 : ℝ) ^ 3 * 1 * ℓ * S * 1 ≤ h ^ 3 * ℓ * ℓ * S * k := by gcongr
  have h₃ : 0 ≤ h ^ 2 * t := by positivity
  linarith [mul_le_mul_of_nonneg_right oneH h₃, mul_pos posS posK]

end ShortCollisions.MD
