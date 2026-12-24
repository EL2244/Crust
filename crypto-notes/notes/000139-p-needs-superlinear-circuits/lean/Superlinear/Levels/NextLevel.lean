import Superlinear.Levels.Approximation
import Superlinear.Levels.Transfer
import Superlinear.Oracles

/-! # The next level joins the oracle (Lemma 19.3, Steps 1 and 2)

Permuting the arrays of the next level has a cheap approximate program, by Lemma 18.10. It also has an exact program, by
the tools for longer arrays, which is a fixed power of `L` times as expensive. So by Lemma 19.2 we may treat it as an
exact oracle at the price of the approximation. The paper first builds all levels and then removes them from the top
down. We keep the oracle removable as we go up. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset Cells
set_option synthInstance.maxSize 4096
variable {O : Oracle} {A : Type} [Strings A] {N n t scale : ℕ}

/-! ## The batch and the exact program -/

/-- **The batch.** In a suitable batch of `n` arrays, sparse mail for one item in `rarity L` costs one pass. -/
theorem Sizes.exists_sparse_mail (S : Sizes O) (M : Multiprefix O N S.b S.κ S.W) (batch : 0 < N) :
    ∃ n t, 0 < n ∧ N ∣ n ∧ S.items n ≤ rarity S.L * t ∧
      SendsSparsely O (Fin n) S.B (2 * (2 * t)) (8 * S.W) (S.items n * S.pass) := by
  cases S.increasing
  obtain ⟨κ₀, rate, affordable⟩ := S.exists_mail_rate
  -- Lemma 17.6 divides the cost of the exact tools by `2 ^ k`.
  obtain ⟨k, factor⟩ : ∃ k, exactFactor S.L * S.L ^ 3 = 2 ^ k := by
    rw [exactFactor, ← Nat.pow_add]
    exact (S.large.pow (by omega)).power
  have tool (B : ℕ) (low : S.b ≤ B) (high : B ≤ 2 * S.B) : Multiprefix O N B (2 ^ k * κ₀) S.W :=
    (M.longer_by S.large (by omega) low high (by omega)).2.mono
      (by rw [← factor, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ rate) le_rfl
  have rare : 2 ^ 200 * (2 ^ k) ^ 2 ≤ rarity S.L := factor ▸ S.large.absorbs _
  obtain ⟨s, addresses, short⟩ : ∃ s, S.B = k + (35 + s) ∧ k ≤ S.x := by
    have : k < (2 ^ k) ^ 2 := Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by omega) _)
    have := S.rarity_le
    exact ⟨S.B - k - 35, by omega⟩
  -- It gathers twice, within the arrays and then among them, and each time loses the factor `2 ^ k * sparsity`.
  have sparse := sendsSparsely (U := Fin (2 ^ k * (2 ^ 37 * N))) (t := 2 ^ s) (t' := 4 * N) (v := 8 * S.W)
    (tool (35 + s + 1) (by omega) (by omega)) (tool _ (by omega) (by omega)) (Fintype.card_fin _) (dvd_mul_left N _)
    (four := by omega) (keys := by omega) (large := by omega) (light := (Nat.pow_add 2 35 s).ge)
    (heavy := by unfold sparsity; omega) (wide := by omega)
  rw [← addresses, show 4 * N * 2 ^ s = 2 * (2 * (N * 2 ^ s)) by ring, Fintype.card_fin] at sparse
  refine ⟨_, _, by positivity, (dvd_mul_left N _).mul_left _, ?_, sparse.le ?_⟩
  · calc S.items (2 ^ k * (2 ^ 37 * N)) = 2 ^ 72 * (2 ^ k) ^ 2 * (N * 2 ^ s) := by rw [Sizes.items, addresses]; ring
      _ ≤ rarity S.L * (N * 2 ^ s) := Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_left_comm (2 ^ 30), Nat.mul_left_comm κ₀]
    exact Nat.mul_le_mul_left _ (by omega)

namespace Setting
variable {S : Sizes O} (H : Setting S n t) [Fintype A] (addresses : len A = S.B)
include H addresses

/-- **The exact program** permutes the batch with the tools for longer arrays. -/
theorem exact_program :
    Runs O 1 (permuteBatch (Fin n) A (Word S.W)) (exactFactor S.L * (S.items n * (S.L * S.pass))) := by
  cases S.increasing
  have : Nonempty (Fin n) := ⟨⟨0, H.nonempty⟩⟩
  have P : Permutes O n S.B (exactFactor S.L * S.κ) S.W :=
    (H.multiprefix.longer_by S.large (by omega) (by omega) (Nat.le_mul_of_pos_left S.B two_pos) (by omega)).1
  refine (P.within (N' := 1) (arrays (Fin n) A) (Word S.W) (Fin n) addresses ?_ (by simp) le_rfl (len_word _).le).le ?_
  · rw [S.card_positions n addresses, Fintype.card_fin, Sizes.items]
  · exact le_of_eq (by rw [S.card_positions n addresses, ← S.word_pass]; ring)

/-- A pass over words costs more than the wires of a call and a guessed bit. -/
theorem wires_le_pass :
    3 * (len ((Fin n × A → A) × (Fin n × A → Word S.W)) + len (Fin n × A → Word S.W)) + 2 + O.guessPrice ≤
      S.items n * (S.L * S.pass) := by
  have each : 3 * (S.B + 2 * S.W) + (2 + O.guessPrice) ≤ S.L * S.pass := by cases S.increasing; omega
  simp only [len_prod, len_fun (ι := Fin n × A), S.card_positions n addresses, len_word, addresses]
  linarith only [Nat.mul_le_mul_left (S.items n) each, Nat.le_mul_of_pos_left (2 + O.guessPrice) H.items_pos]

end Setting

/-! ## The new oracle -/

/-- **The next level joins the oracle.** Given the tools and a predictor of one level, a new oracle permutes the arrays
of the next level at a constant factor more for each bit. It still answers the old calls, and removing it is dearer by a
factor `O(log L)`. -/
theorem next_level (S : Sizes O) {l : ℕ} (power : S.L = 2 ^ l) (removable : O.Removable scale) (batch : 0 < N)
    (P : Permutes O N S.b S.κ S.B) (M : Multiprefix O N S.b S.κ S.W)
    (predictor : ∀ m > 0, N ∣ m → HasPredictor O m S.b (4 * S.W) S.pass S.μ) :
    ∃ (O' : Oracle) (n : ℕ), 0 < n ∧ Permutes O' n S.B (2 ^ 19 * S.κ) S.W ∧ Runs O' n O.kernel (2 * O.price) ∧
      O'.guessPrice = O.guessPrice ∧ O'.Removable (2 ^ 40 * (l + 1) * scale) := by
  classical
  -- Choose a batch that suits the tools, the predictor and sparse mail, and is worth a whole number of old calls.
  obtain ⟨n, t, nonempty, multiple, exceptions, sparse⟩ :=
    S.exists_sparse_mail (M.of_dvd (dvd_mul_right N O.price)) (Nat.mul_pos batch (by have := O.short; omega))
  have batched : N ∣ n := dvd_of_mul_right_dvd multiple
  have calls : O.price ∣ S.items n := (dvd_of_mul_left_dvd multiple).mul_right _
  have H : Setting S n t := ⟨nonempty, P.of_dvd batched, M.of_dvd batched,
    predictor _ (Nat.mul_pos nonempty (Nat.two_pow_pos _)) (batched.mul_right _), sparse, exceptions⟩
  -- The batch has a cheap approximate program, and an exact one that is `2 ^ r` times as expensive.
  obtain ⟨A, _, _, R, addresses, approximate, close⟩ := H.approximation
  obtain ⟨r, factor, steps⟩ : ∃ r, exactFactor S.L = 2 ^ r ∧ 30 * (r + 1) ≤ 2 ^ 13 * (l + 1) :=
    ⟨l * 145, by rw [exactFactor, power, Nat.pow_mul], by omega⟩
  have exact : Runs O 1 (permuteBatch (Fin n) A (Word S.W)) (2 ^ r * (2 ^ 17 * (S.items n * (S.L * S.pass)))) :=
    (H.exact_program addresses).le (Nat.mul_le_mul factor.le (by omega))
  -- The approximation is accurate enough for `r` compaction steps, so the batch joins the oracle.
  have accurate : 2 ^ 24 * (2 ^ r * sparsity * (2 ^ 17 * (S.items n * (S.L * S.pass)))) ≤
      O.guessPrice * (S.items n * S.E) := by
    rw [← factor, sparsity]
    linarith only [Nat.mul_le_mul_left (S.items n) S.accuracy_pays, Nat.zero_le (O.guessPrice * (S.items n * S.E))]
  have wires := H.wires_le_pass addresses
  have accepts : ∃ z Y, permuteBatch (Fin n) A (Word S.W) z Y = 1 :=
    ⟨(Prod.snd, 0), 0, ind_pos ⟨Function.bijective_id, fun _ => rfl⟩⟩
  obtain ⟨O', same, removable', oracle, k, pos, includes⟩ := removable.extend normLE_permuteBatch accepts close
    approximate exact ((calls.mul_right _).mul_left _) (by omega) (by omega) accurate
  -- One call of the new oracle permutes `n` arrays.
  have P' : Permutes O' n S.B (2 * (2 ^ 18 * S.κ)) S.W := .of_batch addresses (Nat.zero_lt_of_lt M.wide)
    (oracle.le (le_of_eq (by rw [Sizes.items, ← S.word_pass]; ring)))
  exact ⟨O', k * n, Nat.mul_pos pos nonempty, (P'.of_dvd (dvd_mul_left n k)).mono (by omega) le_rfl,
    includes.mono (dvd_mul_right k n) le_rfl, same,
    removable'.mono (by linarith only [Nat.mul_le_mul_right scale steps])⟩

end Superlinear.Recursion
