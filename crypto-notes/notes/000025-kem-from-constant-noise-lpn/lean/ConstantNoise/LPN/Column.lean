import ConstantNoise.LPN.Coins
import ConstantNoise.LPN.Gap

/-!
# Choosing a column

The columns of the experiment's input are changed from uniform bits to noisy parities one at a time. A column at which
the probability moves enough gives a test that tells a bucket from uniform bits.
-/

noncomputable section
namespace ConstantNoise.LPN
open Function
variable {k R : ℕ} (E : (Fin R → Str k) × (Fin R → Str 64) → Law Bool)

def noisyColumn (M : Fin R → Str k) : Law (Str R) :=
  (unif (Str k)).bind fun s => (noiseBit.iid (Fin R)).map fun e i => M i ⬝ᵥ s + e i

/-- The first `j` columns are noisy parities, and the others are uniform. -/
def columns (j : ℕ) (M : Fin R → Str k) : Law (Fin 64 → Str R) :=
  Law.pi fun r => if r.val < j then noisyColumn M else unif _

/-- The output of the experiment on a uniform matrix with such columns. -/
def hybrid (j : ℕ) : Law Bool := (unif _).bind fun M => (columns j M).bind fun Z => E (M, fun i r => Z r i)

theorem iid_transpose {ι κ α : Type} [Fintype ι] [Fintype κ] (μ : Law α) :
    (μ.iid κ).iid ι = ((μ.iid ι).iid κ).map fun Z i r => Z r i := pi_transpose fun _ => μ

theorem hybrid_zero : hybrid E 0 = (unif _).bind E := by
  have transpose := iid_transpose (ι := Fin R) (κ := Fin 64) (unif F2)
  simp only [← unif_fun] at transpose
  rw [unif_prod, transpose]
  simp only [hybrid, columns, Nat.not_lt_zero, ite_false, ← unif_pi, Law.bind_bind, Law.map_bind]

theorem hybrid_last : hybrid E 64 = (unif _).bind fun M => (unif (Fin 64 → Str k)).bind fun S =>
    ((noiseBit.iid (Fin 64)).iid (Fin R)).bind fun e => E (M, fun i r => M i ⬝ᵥ S r + e i r) := by
  rw [iid_transpose, unif_fun (Fin 64)]
  simp only [hybrid, columns, Fin.is_lt, ite_true, noisyColumn, Law.pi_bind, Law.pi_map, Law.bind_bind, Law.map_bind]

/-- Run the experiment with the vectors of the samples as its matrix, and their labels as column `j`. -/
def inColumn (j : Fin 64) : Test R k := fun x =>
  (columns j fun i => (x i).1).bind fun Z => E (fun i => (x i).1, fun i r => update Z j (fun i => (x i).2) r i)

theorem inColumn_eq_hybrid (j : Fin 64) {j' : ℕ} (labels : (Fin R → Str k) → Law (Str R))
    (here : ∀ M, labels M = if j.val < j' then noisyColumn M else unif _) (near : j' = j ∨ j' = j + 1) :
    ((unif _).bind fun M => (labels M).bind fun y => inColumn E j fun i => (M i, y i)) = hybrid E j' := by
  refine Law.bind_congr _ fun M => ?_
  have change : columns j' M = Law.pi (update (fun r : Fin 64 => if r.val < j then noisyColumn M else unif _) j (labels M)) := by
    refine congrArg Law.pi (funext fun r => ?_)
    by_cases h : r = j
    · rw [h, update_self, here]
    · rw [update_of_ne h]
      exact if_congr (by have := Fin.val_ne_of_ne h; omega) rfl rfl
  rw [change, Law.pi_update]
  exact Law.bind_comm (labels M) (columns j M) _

theorem inColumn_unif (j : Fin 64) : (unif _).bind (inColumn E j) = hybrid E j := by
  rw [← inColumn_eq_hybrid E j (fun _ => unif _) (by simp) (.inl rfl), unif_fun (Fin R) (Equation k), ← unif_prod_unif,
    Law.iid, Law.pi_prod, ← unif_pi, ← unif_pi, Law.map_bind, Law.prod_bind]

/-- The experiment on samples for a uniform secret that are all off by `c`. -/
def onSamples (j : Fin 64) (c : F2) : Law Bool := (unif (Str k)).bind fun s => ((sampleOff s c).iid (Fin R)).bind (inColumn E j)

theorem onSamples_zero (j : Fin 64) : onSamples E j 0 = hybrid E (j + 1) := by
  rw [← inColumn_eq_hybrid E j noisyColumn (by simp) (.inr rfl)]
  simp only [onSamples, sampleOff, noisyColumn, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi, Law.bind_bind, Law.map_bind,
    add_zero]
  exact Law.bind_comm _ _ _

/-- The test makes the secret uniform, adds `χ` to all labels, and keeps a share `r` of the heads. -/
def columnTest (j : Fin 64) (χ : F2) (r : ℝ) : Test R k := fun x =>
  thin r ((unif (Str k)).bind fun s' => inColumn E j fun i => relabel s' χ (x i))

theorem iid_bind_columnTest (j : Fin 64) (χ : F2) (r : ℝ) (μ : Law (Equation k)) :
    (μ.iid (Fin R)).bind (columnTest E j χ r) =
      thin r ((unif (Str k)).bind fun s' => ((μ.map (relabel s' χ)).iid (Fin R)).bind (inColumn E j)) := by
  unfold columnTest
  simp only [thin, Law.iid, Law.pi_map, Law.bind_bind, Law.map_bind]
  exact Law.bind_comm _ _ _

theorem columnTest_unif (j : Fin 64) (χ : F2) (r : ℝ) : (unif _).bind (columnTest E j χ r) = thin r (hybrid E j) := by
  rw [unif_fun, iid_bind_columnTest]
  simp only [unif_relabel, ← unif_fun, inColumn_unif, Law.bind_const]

theorem columnTest_bucket (j : Fin 64) (χ : F2) (r : ℝ) (s : Str k) :
    (bucket R s).bind (columnTest E j χ r) = thin r (noiseBit.bind fun c => onSamples E j (c + χ)) := by
  rw [bucket, Law.bind_bind, thin, Law.bind_bind]
  refine Law.bind_congr _ fun c => ?_
  rw [iid_bind_columnTest, onSamples]
  conv_rhs => rw [← law_add_left s, law_bind]
  simp only [sampleOff_relabel, thin]

/-- Whatever the experiment does on complemented samples, one choice of `χ` keeps 7/8 of the gap. -/
theorem exists_common_bit (p : F2 → ℝ) (u : ℝ) : ∃ χ, 7 / 8 * |p 0 - u| ≤ |(noiseBit.ex fun c => p (c + χ)) - u| := by
  by_contra! h
  have zero := abs_lt.1 (h 0)
  have one := abs_lt.1 (h 1)
  rw [noiseBit, ex_bernoulliBit (by norm_num) (by norm_num)] at zero one
  simp only [add_zero, zero_add, show (1 + 1 : F2) = 0 from rfl] at zero one
  rcases abs_cases (p 0 - u) with e | e <;> linarith [zero.1, zero.2, one.1, one.2, e.1]

/-- A toss of `B` runs has visibly different probabilities on uniform bits and on buckets, whatever their secret is. -/
def Separates (D : Test R k) (B : ℕ) : Prop :=
  ∃ q₀ q₁, Visible q₀ q₁ ∧ (anyOf B ((unif _).bind D)).pr (· = true) = q₀ ∧
    ∀ s, (anyOf B ((bucket R s).bind D)).pr (· = true) = q₁

variable {E} {α c : ℝ} {B : ℕ}

/-- A column at which the square root of the probability moves by √α / 3200 gives a test that separates. -/
theorem separates_of_step (α0 : 0 < α) (many : 1 ≤ 32 * α * B) (c0 : 0.236 ≤ c) (c1 : c ≤ 1.021) (j : Fin 64)
    (low : min ((hybrid E j).pr (· = true)) ((hybrid E (j + 1)).pr (· = true)) ≤ c ^ 2 * α)
    (high : (c + 1 / 3200) ^ 2 * α < max ((hybrid E j).pr (· = true)) ((hybrid E (j + 1)).pr (· = true))) :
    ∃ χ r, Separates (columnTest E j χ r) B := by
  obtain ⟨χ, keeps⟩ := exists_common_bit (fun c => (onSamples E j c).pr (· = true)) ((hybrid E j).pr (· = true))
  rw [onSamples_zero, ← Law.pr_bind] at keeps
  generalize (hybrid E (j + 1)).pr (· = true) = v at *
  have square : 0 < (c + 1 / 3200) ^ 2 := pow_pos (by linarith only [c0]) 2
  have pos := (mul_pos square α0).trans high
  -- Scale the larger probability to (c + 1/3200)² / 32.
  obtain ⟨κ, κ0, scale⟩ : ∃ κ : ℝ, 0 < κ ∧ 32 * κ * max ((hybrid E j).pr (· = true)) v = (c + 1 / 3200) ^ 2 :=
    ⟨_ / 32, div_pos (div_pos square pos) (by norm_num), by rw [mul_div_cancel₀ _ (by norm_num), div_mul_cancel₀ _ pos.ne']⟩
  have unit : 0 ≤ 32 * κ := by positivity
  have small : 32 * κ * α ≤ 1 :=
    le_of_mul_le_mul_left (by linarith only [mul_le_mul_of_nonneg_left high.le unit, scale]) square
  have κB : κ ≤ B := le_of_mul_le_mul_left (by linarith only [small, many]) α0
  have share := pr_thin (r := κ / B) (by positivity) ((div_le_one (κ0.trans_le κB)).2 κB)
  refine ⟨χ, κ / B, _, _, Apart.visible (x := (hybrid E j).pr (· = true))
    (y := (noiseBit.bind fun c => onSamples E j (c + χ)).pr (· = true)) ?_ κ0 κB (Law.pr_le_one _ _) (Law.pr_le_one _ _),
    by rw [pr_anyOf, columnTest_unif, share, amplified], fun s => by rw [pr_anyOf, columnTest_bucket, share, amplified]⟩
  refine apart_of_step (v := 32 * κ * v) c0 c1 (mul_nonneg unit (Law.pr_nonneg _ _)) (mul_nonneg unit (Law.pr_nonneg _ _))
    ?_ (by rw [← mul_max_of_nonneg _ _ unit, scale]) ?_
  · rw [← mul_min_of_nonneg _ _ unit]
    linarith only [mul_le_mul_of_nonneg_left low unit, mul_le_mul_of_nonneg_left small (sq_nonneg c)]
  · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul (32 * κ), mul_left_comm]
    exact mul_le_mul_of_nonneg_left keeps (abs_nonneg _)

/-- **Choosing a column.** If the square root of the probability moves from c √α beyond (c + 0.02) √α, in either
direction, then some column gives a test that separates. -/
theorem exists_separating_test (α0 : 0 < α) (many : 1 ≤ 32 * α * B) (c0 : 0.236 ≤ c) (c1 : c ≤ 1.001) {i i' : ℕ}
    (ends : i = 0 ∧ i' = 64 ∨ i = 64 ∧ i' = 0) (low : (hybrid E i).pr (· = true) ≤ c ^ 2 * α)
    (high : (c + 0.02) ^ 2 * α < (hybrid E i').pr (· = true)) : ∃ j χ r, Separates (columnTest E j χ r) B := by
  have step (order : ℕ → ℕ) (first : order 0 = i) (last : order 64 = i') : ∃ l < 64, ∃ c : ℝ, 0.236 ≤ c ∧ c ≤ 1.021 ∧
      (hybrid E (order l)).pr (· = true) ≤ c ^ 2 * α ∧ (c + 1 / 3200) ^ 2 * α < (hybrid E (order (l + 1))).pr (· = true) := by
    obtain ⟨l, lt, before, after⟩ := exists_step (K := 64) (fun l => (hybrid E (order l)).pr (· = true))
      (fun l => (c + l / 3200) ^ 2 * α) (by simpa [first] using low) (by rw [last]; push_cast; linarith only [high])
    have l0 : (0 : ℝ) ≤ l := l.cast_nonneg
    have l1 : (l : ℝ) ≤ 64 := by exact_mod_cast lt.le
    exact ⟨l, lt, c + l / 3200, by linarith only [c0, l0], by linarith only [c1, l1], before,
      by push_cast at after; linarith only [after]⟩
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨l, lt, c, c0, c1, before, after⟩ := step (fun l => l) rfl rfl
    exact ⟨⟨l, lt⟩, separates_of_step α0 many c0 c1 _ (min_le_of_left_le before) (lt_max_of_lt_right after)⟩
  · obtain ⟨l, lt, c, c0, c1, before, after⟩ := step (fun l => 64 - l) rfl rfl
    rw [show 64 - l = 64 - (l + 1) + 1 by omega] at before
    exact ⟨⟨64 - (l + 1), by omega⟩, separates_of_step α0 many c0 c1 _ (min_le_of_right_le before) (lt_max_of_lt_left after)⟩

end ConstantNoise.LPN
