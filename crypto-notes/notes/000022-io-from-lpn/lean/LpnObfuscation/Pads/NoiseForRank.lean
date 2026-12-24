import LpnObfuscation.Pads.LpnMatrix
import LpnObfuscation.Pads.Walk

/-! # Trading noise for rank (Section 5 and Lemma 9.3 (b))

A uniform matrix is a matrix of fair coins before they are tossed. Let every coin walk, in directions given by the
noiseless parts of `h` fresh LPN matrices, and then toss them. The outcome is still pseudorandom. It rarely differs from
the rounded positions of the coins, and these form a matrix of rank about `D ^ h`. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open Finset hiding Icc
open Set (Icc)

variable {G : GateSet} {n k S D x L L' : ℕ} {μ b ε : ℝ} {F : Law (Table n)}

/-- Tosses a coin for each entry. -/
def toss (p : Row n → Str n → ℝ) : Law (Table n) := entrywise fun r ξ => bernoulliBit (p r ξ)

/-- One step of all the coins is impossible to notice. -/
theorem step_unnoticed (hidden : F.bind (addNoise μ) ≈[G; S, ε] unif _) (hμ : μ ∈ Icc 0 (1 / 2))
    {p : Row n → Str n → ℝ} (hp : ∀ r ξ, p r ξ ∈ Icc 0 1) :
    (F.bind fun M => toss fun r ξ => step (1 - 2 * μ) (p r ξ) (M r ξ)) ≈[G; S, ε] toss p := by
  -- The reduction takes full steps in the directions of its input, and tosses the coins.
  let full (r ξ) (v : F2) := bernoulliBit (step 1 (p r ξ) v)
  have noisy (M : Table n) : ((addNoise μ M).bind fun V => entrywise fun r ξ => full r ξ (V r ξ)) =
      toss fun r ξ => step (1 - 2 * μ) (p r ξ) (M r ξ) := by
    rw [addNoise, entrywise_bind _ full, toss]
    exact congrArg entrywise (funext₂ fun r ξ => noisy_step hμ (hp r ξ) (M r ξ))
  have fair : ((unif (Table n)).bind fun V => entrywise fun r ξ => full r ξ (V r ξ)) = toss p := by
    rw [unif_table, entrywise_bind _ full, toss]
    exact congrArg entrywise (funext₂ fun r ξ => fair_step (hp r ξ))
  have reduction := indist_entrywise hidden full
  rwa [Law.bind_bind, Law.bind_congr F noisy, fair] at reduction

theorem walk_unnoticed (hidden : F.bind (addNoise μ) ≈[G; S, ε] unif _) (hμ : μ ∈ Icc 0 (1 / 2)) (h : ℕ)
    {p : Row n → Str n → ℝ} (hp : ∀ r ξ, p r ξ ∈ Icc 0 1) :
    ((F.iid (Fin h)).bind fun M => toss fun r ξ => walk (1 - 2 * μ) (p r ξ) (M · r ξ)) ≈[G; S, h * ε] toss p := by
  induction h generalizing p with
  | zero => simpa [walk] using IndistWith.refl (toss p)
  | succ h ih =>
    rw [Law.iid, Law.pi_finCons, Law.bind_bind, Nat.cast_succ, add_one_mul]
    exact (IndistWith.bind F fun M => ih fun r ξ =>
      step_mem ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ (hp r ξ) (M r ξ)).trans (step_unnoticed hidden hμ hp)

/-- If each column of `F` is uniform, then the walks within one column are independent. -/
theorem ex_prod_column {ξ : Str n} (uniform : (F.map fun M r => M r ξ) = unif _) {h : ℕ} (φ : Str h → ℝ)
    (Y : Finset (Row n)) : ((F.iid (Fin h)).ex fun M => ∏ r ∈ Y, φ (M · r ξ)) = (unif (Str h)).ex φ ^ #Y := by
  have column : ((F.iid (Fin h)).map fun M t r => M t r ξ) = unif _ := by
    rw [unif_fun, ← uniform, Law.iid, Law.iid, Law.pi_map]
  calc _ = (unif (Fin h → Row n → F2)).ex fun v => ∏ r ∈ Y, φ (v · r) := by rw [← column]; rfl
    _ = (unif (Row n → Str h)).ex fun v => ∏ r ∈ Y, φ (v r) :=
        ex_unif_equiv (Equiv.piComm _) fun v : Row n → Str h => ∏ r ∈ Y, φ (v r)
    _ = _ := by rw [unif_fun (Row n), Law.ex_pi_prod_finset _ Y fun _ => φ, prod_const]

/-- Adding a uniform bit to each row makes the columns uniform, and raises the rank by one. -/
theorem exists_uniform_columns (rank : ∀ M ∈ F.support, M.rank ≤ k) (hidden : F.bind (addNoise μ) ≈[G; S, ε] unif _) :
    ∃ F' : Law (Table n), (∀ M ∈ F'.support, M.rank ≤ k + 1) ∧ F'.bind (addNoise μ) ≈[G; S, ε] unif _ ∧
      ∀ ξ, (F'.map fun M r => M r ξ) = unif _ := by
  let offset (c : Row n → F2) : Table n := .of fun r _ => c r
  refine ⟨(unif _).bind fun c => F.map (· + offset c), fun M hM => ?_, ?_, fun ξ => ?_⟩
  · obtain ⟨c, -, hM⟩ := Law.mem_support_bind.1 hM
    obtain ⟨M, drawn, rfl⟩ := Law.mem_support_map.1 hM
    exact (Matrix.rank_add_le ..).trans <|
      add_le_add (rank M drawn) (Matrix.rank_le_one_iff.2 ⟨c, 1, funext₂ fun _ _ => (mul_one _).symm⟩)
  · have shifted (C M : Table n) : addNoise μ (M + C) = (addNoise μ M).map (· + C) := by
      rw [addNoise, addNoise]
      refine Eq.trans (congrArg entrywise (funext₂ fun r ξ => ?_)) (entrywise_map _ fun r ξ v => v + C r ξ).symm
      rw [Law.map_map]
      exact Law.map_congr _ fun e => add_right_comm (M r ξ) (C r ξ) e
    rw [Law.bind_bind, ← Law.bind_const (unif (Row n → F2)) (unif (Table n))]
    refine IndistWith.bind _ fun c => ?_
    have moved := hidden.map_shift (IsShift.id.add_const (offset c))
    rw [Law.bind_map, unif_map, law_add_right] at moved
    rwa [Law.map_bind, Law.bind_congr F (shifted (offset c))]
  · rw [Law.bind_map, Law.bind_congr _ fun c => Law.map_map F (· + offset c) fun M r => M r ξ, bind_map_comm]
    exact (Law.bind_congr F fun M => (unif_map _).trans (law_add_left fun r => M r ξ)).trans (Law.bind_const ..)

/-- **Trading noise for rank.** In `h` steps the error rate falls exponentially, and the rank grows exponentially. -/
theorem trade_noise_for_rank (rank : ∀ M ∈ F.support, M.rank ≤ k) (hidden : F.bind (addNoise μ) ≈[G; S, ε] unif _)
    (hμ : μ ∈ Icc 0 (1 / 2)) (h : ℕ) : HasPair G n ((k + 2) ^ h) ((1 - (1 - 2 * μ) ^ 2 / 8) ^ h) S (h * ε) := by
  obtain ⟨F, rank, hidden, uniform⟩ := exists_uniform_columns rank hidden
  have hb : 1 - 2 * μ ∈ Icc 0 1 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  have half : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  let position (v : Str h) : ℝ := walk (1 - 2 * μ) (1 / 2) v
  refine .intro (F.iid (Fin h)) (fun M => .of fun r ξ => rounded (position (M · r ξ)))
    (fun M r ξ => bernoulliBit (position (M · r ξ))) (fun M hM => ?_) (fun ξ Y => ?_) ?_
  · exact rank_entrywise_le (fun t => rank _ (Law.mem_support_pi.1 hM t)) fun v => rounded (position v)
  · calc _ = (F.iid (Fin h)).ex fun M => ∏ r ∈ Y, gap (position (M · r ξ)) :=
          Law.ex_congr _ fun M => prod_congr rfl fun r _ => pr_ne_rounded (walk_mem hb half _)
      _ = ((unif (Str h)).ex fun v => gap (position v)) ^ #Y := ex_prod_column (uniform ξ) (fun v => gap (position v)) Y
      _ ≤ _ := pow_le_pow_left₀ (Law.ex_nonneg _ _ fun v => gap_nonneg (walk_mem hb half v)) (gap_walk hb half h) _
  · rw [unif_table, ← bernoulliBit_half]
    exact walk_unnoticed hidden hμ h fun _ _ => half

/-- **Lemma 9.3 (b).** LPN at any rate below 1/2 gives a matrix of low rank plus errors of rate `2 ^ -ζ`. -/
theorem pair_of_walk {h ζ a : ℕ} (hard : LpnHardWith G D (2 ^ n) μ L') (biased : Biased μ k) (hD : D ≤ 2 ^ x)
    (steps : 8 * k * ζ ≤ h) (few : h ≤ 2 ^ a) (level : L + a + 3 * n + x + 2 ≤ L') :
    HasPair G n ((D + 2) ^ h) (1 / 2 ^ ζ) (2 ^ L) (1 / 2 ^ L) := by
  have small : (1 - 2 * μ) ^ 2 ≤ 1 := by nlinarith [biased.nonneg, biased.le_half]
  have hidden := IndistWith.mono (hard.matrix hD level) (two_pow_le (L.le_add_right a)) le_rfl
  exact (trade_noise_for_rank rank_noiseless hidden ⟨biased.nonneg, biased.le_half⟩ h).mono le_rfl
    (pow_nonneg (by linarith) h) (one_sub_pow_le (by linarith) (by push_cast; linarith [biased.bias]) steps)
    (mul_inv_two_pow_le few le_rfl)

end LpnObfuscation
