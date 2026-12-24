import Shared.Probability.Events
import Shared.Probability.Entropy.Definitions
/-!
# One-way communication for the index function

Alice holds `N` bits and sends one message. Bob holds a position and has to guess her bit there. Even with public coins, error `ε`
needs a message of `(1 - h(ε)) N` bits (Ablayev; Kremer, Nisan and Ron).

In place of Fano's inequality, the proof uses the comparison behind it. Flip each of Bob's `N` guesses with probability `ε`. For
each message this is a distribution on strings, so the chances of arriving at Alice's string, summed over all her strings, are at
most the number of messages. But the logarithm of each chance is at least `-h(ε) N` on average.
-/
namespace Communication
open Finset Real
variable {R ι B M : Type*} [Fintype ι] [Fintype B] [Fintype M]

/-- The lower bound for the index function. The public coins are drawn from `μ`, the messages form the type `M`, and `B` is a type
of bits, such as `Bool` or `ZMod 2`. -/
theorem index_lower_bound (bits : Fintype.card B = 2) (μ : Law R) (send : R → (ι → B) → M) (guess : R → M → ι → B) {ε : ℝ}
    (pos : 0 < ε) (half : ε ≤ 1 / 2) (correct : ∀ x i, (μ.pr fun r => guess r (send r x) i ≠ x i) ≤ ε) :
    (1 - binaryEntropy ε) * Fintype.card ι ≤ logb 2 (Fintype.card M) := by
  classical
  have : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty M := μ.nonempty.elim fun r => ⟨send r fun _ => Classical.arbitrary B⟩
  have messages : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  let flip (a b : B) : ℝ := if a ≠ b then ε else 1 - ε
  have flip_pos (a b : B) : 0 < flip a b := by simp only [flip]; split_ifs <;> linarith
  have flip_sum (a : B) : ∑ b, flip a b = 1 := by
    have (b : B) : flip a b = ε + if a = b then 1 - 2 * ε else 0 := by
      by_cases h : a = b <;> simp [flip, h]; ring
    simp [this, sum_add_distrib, bits]
  let chance (r : R) (x : ι → B) : ℝ := ∏ i, flip (guess r (send r x) i) (x i)
  have chance_pos (r x) : 0 < chance r x := prod_pos fun _ _ => flip_pos _ _
  -- The chances add up to at most the number of messages, so some string has a small mean chance.
  have total (r : R) : ∑ x, chance r x ≤ Fintype.card M :=
    calc ∑ x, chance r x ≤ ∑ x : ι → B, ∑ m, ∏ i, flip (guess r m i) (x i) :=
          sum_le_sum fun x _ => single_le_sum (f := fun m => ∏ i, flip (guess r m i) (x i))
            (fun _ _ => prod_nonneg fun _ _ => (flip_pos _ _).le) (mem_univ _)
      _ = ∑ m, ∏ i, ∑ b, flip (guess r m i) b := by rw [sum_comm]; simp only [Fintype.prod_sum]
      _ = Fintype.card M := by simp [flip_sum]
  set c : ℝ := Fintype.card M / 2 ^ Fintype.card ι with hc
  have c_pos : 0 < c := by positivity
  obtain ⟨x, -, small⟩ : ∃ x ∈ univ, (μ.ex fun r => chance r x) ≤ c := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [← μ.ex_sum]
    refine (μ.ex_le_const total).trans_eq ?_
    simp [hc, bits]
    field_simp
  have upper : (μ.ex fun r => log (chance r x)) ≤ log c :=
    calc (μ.ex fun r => log (chance r x)) ≤ μ.ex fun r => log c + (chance r x / c - 1) := μ.ex_mono fun r => by
          linarith [log_le_sub_one_of_pos (div_pos (chance_pos r x) c_pos), log_div (chance_pos r x).ne' c_pos.ne']
      _ ≤ log c := by
          simp only [Law.ex_add, Law.ex_sub, Law.ex_div_const, Law.ex_const]
          linarith [(div_le_one c_pos).2 small]
  -- Each guess is wrong with probability at most `ε`.
  have lower : Fintype.card ι * (ε * log ε + (1 - ε) * log (1 - ε)) ≤ μ.ex fun r => log (chance r x) := by
    have (r : R) : log (chance r x) = ∑ i, if guess r (send r x) i ≠ x i then log ε else log (1 - ε) :=
      (log_prod fun _ _ => (flip_pos _ _).ne').trans (sum_congr rfl fun _ _ => apply_ite log _ _ _)
    simp only [this, Law.ex_sum, Law.ex_ite]
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ => by nlinarith [correct x i, log_le_log pos (by linarith : ε ≤ 1 - ε)]
  have log_two : 0 < log 2 := log_pos one_lt_two
  rw [hc, log_div messages.ne' (by positivity), log_pow] at upper
  rw [logb, le_div_iff₀ log_two]
  calc (1 - binaryEntropy ε) * Fintype.card ι * log 2
      = Fintype.card ι * log 2 + Fintype.card ι * (ε * log ε + (1 - ε) * log (1 - ε)) := by
        simp only [binaryEntropy, logb]; field_simp; ring
    _ ≤ log (Fintype.card M) := by linarith

theorem binaryEntropy_one_sixteenth_lt : binaryEntropy (1 / 16) < 1 / 2 := by
  have log_two : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have rare : logb 2 (1 / 16) = -4 := by
    rw [logb, show (1 / 16 : ℝ) = (2 ^ 4)⁻¹ by norm_num, log_inv, log_pow, div_eq_iff (by linarith)]
    norm_num
  have usual : -(2 / 15) ≤ logb 2 (1 - 1 / 16) := by
    rw [logb, show (1 - 1 / 16 : ℝ) = (16 / 15)⁻¹ by norm_num, log_inv, le_div_iff₀ (by linarith)]
    linarith [log_le_sub_one_of_pos (x := 16 / 15) (by norm_num)]
  rw [binaryEntropy, rare]
  linarith

/-- With error `1/16`, the message has at least `N/2` bits. -/
theorem index_lower_bound_half (bits : Fintype.card B = 2) (μ : Law R) (send : R → (ι → B) → M) (guess : R → M → ι → B)
    (correct : ∀ x i, (μ.pr fun r => guess r (send r x) i ≠ x i) ≤ 1 / 16) :
    (Fintype.card ι : ℝ) / 2 ≤ logb 2 (Fintype.card M) := by
  have := index_lower_bound bits μ send guess (by norm_num) (by norm_num) correct
  nlinarith [binaryEntropy_one_sixteenth_lt, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end Communication
