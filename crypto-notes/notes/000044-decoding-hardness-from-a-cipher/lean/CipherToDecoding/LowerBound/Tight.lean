import CipherToDecoding.Attacks
import Shared.Probability.Triangular

/-!
# The lower bound is tight

The attack of Proposition 16.2(b) belongs to the class of Corollary 17.3.
-/

noncomputable section
namespace CipherToDecoding
open Attacks Complexity Cryptography Filter Finset Matrix

/-- The model without errors that keeps the given texts. Its features are padded with `n` zeros. -/
theorem exists_exact_model {q : ℕ} {F : Type} [Fintype F] (n : ℕ) (φ : Fin q → F → F2) (kept : Finset (Fin q))
    (enough : 8 * (Fintype.card F + n) ≤ kept.card) :
    ∃ M : LinearModel q, n ≤ M.N ∧ M.η = 0 ∧ ∀ f c, (∀ i ∈ kept, f i = φ i ⬝ᵥ c) → M.Fits f := by
  let place : F ⊕ Fin n ≃ Fin (Fintype.card F + n) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨⟨_, .of fun i j => Sum.elim (φ i) 0 (place.symm j), kept, enough, 0, by norm_num⟩, Nat.le_add_left _ _, rfl,
    fun f c exact => ⟨fun j => Sum.elim c 0 (place.symm j), ?_⟩⟩
  rw [Finset.filter_false_of_mem fun i hi => not_not.2 ?_]
  · simp
  · rw [exact i hi, Matrix.mulVec, dotProduct, dotProduct, ← place.sum_comp]
    simp

/-- If each text is kept with probability at least a half, then often a quarter of them are kept. -/
theorem third_le_pr_kept {X : Type} [Finite X] [Nonempty X] {keep : X → F2} (often : 1 / 2 ≤ (unif X).pr (keep · = 1))
    {q : ℕ} (pos : 0 < q) : 1 / 3 ≤ (unif (Fin q → X)).pr fun C => q ≤ 4 * #{i | keep (C i) = 1} := by
  have mean : (q : ℝ) * (1 / 2) ≤ (unif (Fin q → X)).ex fun C => (#{i | keep (C i) = 1} : ℕ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Law.ex_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine le_trans (by simp) (Finset.card_nsmul_le_sum _ _ (1 / 2) fun i _ => often.trans_eq ?_)
    rw [← pr_unif_comp (law_apply (K := fun _ : Fin q => X) i), Law.pr_eq]
  have markov := (unif (Fin q → X)).ex_sub_le_mul_pr_gt (φ := fun C => (#{i | keep (C i) = 1} : ℕ)) (M := q)
    (fun C => by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)) (q / 4)
  have more : ((unif (Fin q → X)).pr fun C => (q / 4 : ℝ) < (#{i | keep (C i) = 1} : ℕ)) ≤
      (unif (Fin q → X)).pr fun C => q ≤ 4 * #{i | keep (C i) = 1} :=
    Law.pr_mono _ fun C h => by exact_mod_cast (by linarith : (q : ℝ) ≤ 4 * (#{i | keep (C i) = 1} : ℕ))
  have : (0 : ℝ) < q := by exact_mod_cast pos
  nlinarith

/-- The models of Proposition 16.2(b) at one block length: the monomials of the plaintext, and for each guess of the
marked bits the windows of the separated ciphertexts. -/
theorem exists_models_of_guessing {E : Cipher} (b : E.InnerBit) (atEnd : b.atEnd = true) {R₂ g ℓ B q : ℕ}
    (split : b.round + 1 + R₂ = E.rounds) (pos : 0 < g) (fits : 2 * ℓ ≤ E.n) (blocked : 4 * (E.n + 1) ≤ 2 ^ ℓ)
    (monomials : (E.n + 1) ^ 2 ^ (b.round + 1 : ℕ) ≤ B) (windows : (E.n * 2 ^ (g + 2 * ℓ)) ^ 2 ^ R₂ ≤ B)
    (enough : 32 * (B + 1 + E.n) ≤ q) :
    ∃ fromPlain fromCipher : (Fin q → Block E.n) → List (LinearModel q),
      (∀ lists ∈ [fromPlain, fromCipher], ∀ texts,
        (lists texts).length ≤ 2 ^ ((E.n / g + 1) * (2 * ℓ)) ∧ ∀ M ∈ lists texts, E.n ≤ M.N ∧ M.η = 0) ∧
      1 / 3 ≤ b.prFitted fromPlain fromCipher := by
  classical
  have value (ω P) : b.value ω P = b.form ⬝ᵥ E.state ω P (b.round + 1) := by rw [Cipher.InnerBit.value, ite_eq_left atEnd]
  have few := card_monomial_le.trans monomials
  have card := card_windows.trans_le windows
  choose plain long exact plain_fits using fun P : Fin q → Block E.n =>
    exists_exact_model E.n (fun i (o : Option (Monomial E.n (2 ^ (b.round + 1 : ℕ)))) => o.elim 1 (mon _ (P i))) univ
      (by rw [Fintype.card_option, card_univ, Fintype.card_fin]; omega)
  have cipher (C : Fin q → Block E.n) (x : Marked E.n g ℓ → F2) : ∃ M : LinearModel q, E.n ≤ M.N ∧ M.η = 0 ∧
      (q ≤ 4 * #{i | separated x (C i) = 1} → ∀ f c,
        (∀ i, separated x (C i) = 1 → f i = win (g + 2 * ℓ) (2 ^ R₂) (C i) ⬝ᵥ c) → M.Fits f) := by
    by_cases many : q ≤ 4 * #{i | separated x (C i) = 1}
    · obtain ⟨M, long, exact, fits⟩ := exists_exact_model E.n (fun i => win (g + 2 * ℓ) (2 ^ R₂) (C i))
        {i | separated x (C i) = 1} (by omega)
      exact ⟨M, long, exact, fun _ f c h => fits f c fun i hi => h i (mem_filter.1 hi).2⟩
    · exact ⟨plain C, long C, exact C, fun h => absurd h many⟩
  choose cipher long' exact' cipher_fits using cipher
  refine ⟨fun P => [plain P], fun C => Finset.univ.toList.map (cipher C), fun lists mem texts => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    obtain rfl | rfl := mem
    · exact ⟨Nat.one_le_two_pow, fun M hM => List.mem_singleton.1 hM ▸ ⟨long _, exact _⟩⟩
    · refine ⟨by simp [mul_assoc], fun M hM => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hM
      exact ⟨long' _ _, exact' _ _⟩
  rw [Cipher.InnerBit.prFitted, ← unif_prod_unif, Law.pr_prod]
  refine Law.const_le_ex _ fun ω => ?_
  refine (third_le_pr_kept (half_le_pr_separated (g := g) fits blocked (E.finalKey ω.1)) (q := q) (by omega)).trans ?_
  rw [← pr_unif_comp (law_pi_unif fun _ : Fin q => law_bijective (E.encrypt_bijective ω))]
  refine Law.pr_mono _ fun P many => ⟨⟨plain P, List.mem_singleton_self _, ?_⟩,
    cipher _ (markedBits g ℓ (E.finalKey ω.1)), List.mem_map_of_mem (by simp), ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_eq_mon_dotProduct (degLE_dotProduct (E.degLE_state ω (R₁ := b.round + 1) b.round.2) b.form)
    refine plain_fits P _ (fun o => o.elim (b.value ω 0) ψ) fun i _ => ?_
    simp only [dotProduct, Fintype.sum_option, Option.elim, one_mul, Function.comp]
    rw [← dotProduct, hψ, value, value]
    exact (by decide : ∀ u v : F2, u = v + (u + v)) _ _
  · obtain ⟨back, deg, hback⟩ := E.exists_degLE_backwards ω split
    obtain ⟨c, hc⟩ := exists_eq_win_dotProduct pos (degLE_dotProduct deg b.form) ℓ (E.finalKey ω.1)
    exact cipher_fits _ _ many _ c fun i sep => ((value ω _).trans (by rw [hback])).trans (hc _ sep)

theorem fixed_bit_can_be_interpolated : FixedBitCanBeInterpolated := by
  rintro y α β E ⟨α_pos, α_lt⟩ ⟨β_pos, β_lt⟩ many broken
  obtain ⟨α₀, α₀_gt, α₀_lt⟩ := exists_between (by linarith : (1 + y - β) / 2 < α)
  obtain ⟨α₁, α₁_gt, α₁_lt⟩ := exists_between α₀_lt
  obtain ⟨β₁, β₁_gt, β₁_lt⟩ := exists_between (by linarith : 1 + y - 2 * α₀ < β)
  obtain ⟨K, K_pos, splits⟩ := E.exists_split (a := α₀) (b := y - α₀) (by linarith) (by linarith) (by ring)
  obtain ⟨C, C_pos, bounds⟩ := E.exists_degree_bounds
  have parameters := eventually_parameters K_pos (by linarith) (by linarith) α₁_gt (by linarith) β₁_gt
  have large : ∀ᶠ n : ℕ in atTop, 2 * (Nat.log 2 n + 3) ≤ n ∧ ⌊(n : ℝ) ^ β₁⌋₊ ≤ (n : ℝ) ^ β ∧
      Nat.log 2 n + 1 ≤ ⌊(n : ℝ) ^ α₁⌋₊ ∧ ⌊(n : ℝ) ^ α₁⌋₊ + 6 ≤ ⌊(n : ℝ) ^ α⌋₊ ∧
      C * ⌊K * (n : ℝ) ^ (y - α₀)⌋₊ < (n : ℝ) ^ y := by
    have : 0 < α₀ := by linarith
    have : 0 < α₁ := by linarith
    have : 0 < β₁ := by linarith
    have : 0 < y - α₀ := by linarith
    clear parameters splits bounds
    growth
  filter_upwards [E.tendsto_n.eventually parameters, E.tendsto_n.eventually large]
    with i ⟨monomials, windows, marked⟩ ⟨fits, guesses, length, sizes, rounds⟩
  obtain ⟨R₁, R₂, split, h₁, h₂⟩ := splits i
  have degree := (bounds i).2
  generalize E.member i = E at *
  have next : E.n < 2 ^ (Nat.log 2 E.n + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  obtain _ | r := R₁
  · obtain rfl : R₂ = E.rounds := by omega
    have : (2 : ℝ) ^ E.rounds ≤ ⌊K * (E.n : ℝ) ^ (y - α₀)⌋₊ := by exact_mod_cast h₂
    nlinarith
  let b : E.InnerBit := ⟨⟨r, by omega⟩, true, 1, one_ne_zero⟩
  obtain ⟨fromPlain, fromCipher, short, often⟩ := exists_models_of_guessing b rfl (ℓ := Nat.log 2 E.n + 3)
    (B := 2 ^ ⌊(E.n : ℝ) ^ α₁⌋₊) (q := 2 ^ ⌊(E.n : ℝ) ^ α⌋₊) split
    (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos E.n)) (2 * α₀ - y))) fits
    (by rw [pow_add] at next ⊢; omega) (pow_le_two_pow _ ((Nat.mul_le_mul_left _ h₁).trans monomials))
    (by
      refine le_trans ?_ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ h₂).trans windows))
      rw [pow_mul, pow_add 2 (Nat.log 2 E.n + 1)]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ next.le) _)
    (by
      have := Nat.pow_le_pow_right two_pos length
      have := Nat.pow_le_pow_right two_pos sizes
      rw [pow_add] at this
      omega)
  have few (lists) (mem : lists ∈ [fromPlain, fromCipher]) : E.FewModels β lists := fun texts =>
    ⟨(short lists mem texts).1.trans (two_pow_le_subexp
      (le_trans (by exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_add_right _ 3)).trans marked) guesses)),
      fun M hM => let ⟨long, exact⟩ := (short lists mem texts).2 M hM; ⟨long, by rw [exact, zero_mul]; positivity⟩⟩
  exact ⟨b, fromPlain, fromCipher, few _ (by simp), few _ (by simp), often⟩

end CipherToDecoding
