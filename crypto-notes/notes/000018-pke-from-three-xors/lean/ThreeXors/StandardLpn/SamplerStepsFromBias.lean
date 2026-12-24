import ThreeXors.AnyPredicate.NoisyParities.WordFromNoisyBits
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # How many steps the walk takes

In the sampler `Walk`, a distribution on strings of h' bits starts out uniform and takes one step of a random walk for
each of h bits. Each step can be simulated from a noisy copy of its bit. At the end, a sample is a function of the h
bits, except with probability 2^-z. This file bounds the number of steps by the bias of the noise, which may tend to
zero.

The main theorem does not need this file. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin NoisyParity Classical

/-- If the bias of the noise is at least 1/B, then 16 B² (h' + z) steps are enough for samples of h' bits and error
2^-z. -/
theorem walk_exists_of_bias {a b h h' z B : ℕ} (ab : 2 * a ≤ b) (hB : b + 1 ≤ (b + 1 - 2 * a) * B)
    (hh : 16 * B ^ 2 * (h' + z) ≤ h) : Walk a b h h' z := by
  have B0 : 0 < B := Nat.pos_of_ne_zero fun e => by rw [e] at hB; omega
  -- Take a direction de for the moves, and a sampler dr that is exact for all distributions that will occur.
  obtain ⟨top, de, mv⟩ := wkMove_ex (W := V h')
  have cd : Fintype.card (V h') = 2 ^ h' := by simp
  have : NeZero (2 ^ h' * (b + 1) ^ h) := ⟨by positivity⟩
  obtain ⟨dr, hd⟩ := exists_exact_sampler (W := V h') (2 ^ h' * (b + 1) ^ h)
  have b0 : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  have w0 : (0 : ℝ) < (2 ^ h' : ℕ) := by positivity
  -- The bias g lies between 1/B and 1.
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * (a / (b + 1 : ℕ)) := ⟨_, rfl⟩
  have ab' : 2 * (a : ℝ) ≤ b := by exact_mod_cast ab
  have gB : g * (b + 1 : ℕ) = (b + 1 : ℕ) - 2 * a := by rw [hg]; field_simp
  have hn : g * (b + 1 : ℕ) = ((b + 1 - 2 * a : ℤ) : ℝ) := by rw [gB]; push_cast; rfl
  have gB1 : 1 ≤ g * (b + 1 : ℕ) := by rw [gB]; push_cast; linarith
  have gB2 : 1 ≤ g * B := by
    have c : (((b + 1 - 2 * a : ℕ) : ℝ)) = g * (b + 1 : ℕ) := by rw [gB, Nat.cast_sub (by omega)]; push_cast; rfl
    have d : ((b + 1 : ℕ) : ℝ) ≤ ((b + 1 - 2 * a : ℕ) : ℝ) * B := by exact_mod_cast hB
    rw [c] at d
    exact le_of_mul_le_mul_right (by rw [one_mul, mul_right_comm]; exact d) b0
  have g0 : 0 ≤ g := by by_contra n; have := mul_neg_of_neg_of_pos (not_le.1 n) b0; linarith
  have g1 : g ≤ 1 := by
    have : (0 : ℝ) ≤ a / (b + 1 : ℕ) := by positivity
    linarith
  -- The walk starts at the uniform distribution p, and its probabilities have the denominator 2^h' (b + 1)^h.
  have o : wkIn (2 ^ h') fun _ : V h' => 1 / ((2 ^ h' : ℕ) : ℝ) := ⟨fun _ => by positivity,
    by rw [Finset.sum_const, card_univ, cd, nsmul_eq_mul, mul_one_div_cancel w0.ne'],
    fun _ => ⟨1, by rw [one_div_mul_cancel w0.ne']; simp⟩⟩
  generalize hp : (fun _ : V h' => 1 / ((2 ^ h' : ℕ) : ℝ)) = p at o
  have st (v : V h) (t : ℕ) (le : t ≤ h) : wkIn (2 ^ h' * (b + 1) ^ h) (wkSt de g p v t) := by
    have := (mv.st_in o g0 g1 _ hn v t).mul ((b + 1) ^ (h - t))
    rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' le] at this
  -- So do those after a full move in either direction s.
  have bg (v : V h) (t : Fin h) (s : F2) (c : V h') : ((unif (Fin (2 ^ h' * (b + 1) ^ h))).pr fun θ =>
      dr (fun c => wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c) θ = c) =
          wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c := by
    have := mv.sstep (k := 1) (st v t t.2.le) zero_le_one le_rfl 1 (by simp) s
    rw [Nat.mul_one] at this
    exact hd _ this c
  refine ⟨Fin (2 ^ h' * (b + 1) ^ h), inferInstance, inferInstance, fun t v => dr (wkSt de g p v t),
    fun t v s => dr fun c => wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c, fun v => top (wkSt de g p v h),
    fun v => Law.ext_pr fun c => ?_, fun t v v' e => ?_, fun t v => Law.ext_pr fun c => ?_,
    fun t v => Law.ext_pr fun c => ?_, ?_⟩
  -- At the start a sample is uniform.
  · rw [pr_law, hd _ (st v 0 h.zero_le), pr_unif_eq, cd, ← hp]; rfl
  -- A move depends only on the earlier bits.
  · simp only [walk_depends_on_prefix g p t e]
  -- A full move in a uniform direction changes nothing on average.
  · rw [pr_law, pr_law, hd _ (st v t t.2.le), pr_unif_prod]
    simp only [bg]
    rw [ex_unif_F2, wkSg0, wkSg1]; ring
  -- A full move in the direction of a noisy bit is on average one step of the walk, of length g.
  · rw [pr_law, pr_law, hd _ (st v (t + 1) t.2), pr_unif_prod]
    simp only [bg]
    rw [wkNoise (by omega) fun x => wkSt de g p v t c + wkSg (v t + x) * 1 * de (wkSt de g p v t) c, wkSt_succ,
      wkSg_flip, add_zero]
    have : (a : ℝ) / (b + 1 : ℕ) = (1 - g) / 2 := by linarith
    rw [this]; ring
  -- After h steps, nearly all the probability lies on one string.
  · rw [pr_unif_prod]
    refine le_trans (Law.ex_mono _ fun v => ?_)
      ((mv.pot o g0 g1 _ hn h le_rfl).trans (by rw [cd]; exact wkRate B0 g1 gB2 hh))
    exact ((Law.pr_not _ _).trans (congrArg (1 - ·) (hd _ (st v h le_rfl) _))).trans_le (st v h le_rfl).err

/-- For samples of one bit, it is enough that h times the square of the bias is at least 64 (z + 1). -/
theorem walk_exists_for_one_bit {a b h z : ℕ} (ab : 2 * a ≤ b)
    (hh : 64 * (z + 1) * (b + 1) ^ 2 ≤ h * (b + 1 - 2 * a) ^ 2) : Walk a b h 1 z := by
  have d0 : 0 < b + 1 - 2 * a := by omega
  have lt := Nat.lt_mul_div_succ (b + 1) d0
  have le := Nat.mul_div_le (b + 1) (b + 1 - 2 * a)
  refine walk_exists_of_bias ab lt.le (Nat.le_of_mul_le_mul_right (le_trans ?_ hh) (Nat.pow_pos d0))
  have two : (b + 1 - 2 * a) * ((b + 1) / (b + 1 - 2 * a) + 1) ≤ 2 * (b + 1) := by rw [mul_add]; omega
  generalize (b + 1) / (b + 1 - 2 * a) + 1 = B at *
  generalize b + 1 - 2 * a = d at *
  calc _ = 16 * (z + 1) * (d * B) ^ 2 := by ring
    _ ≤ 16 * (z + 1) * (2 * (b + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two 2)
    _ = _ := by ring

end Pke.GeneralProof
