import NearLinearGoldreich.Hint.Encryption
import ThreeXors.AnyPredicate.NoisyParities.DecryptionByMajority

/-! # A hard planted distribution (Lemma 11.1)

`Lock n J T s` of Three XORs is the paper's hard planted distribution. A circuit of size T computes labels from a random
parameter and n hidden bits. No circuit of size s finds the hidden bits with probability above 3/4, from the parameter
and from pairs in which each label stands at the place that its hidden bit selects.

Our parameter is an encryption of uniform labels, and the circuit decrypts it. -/
noncomputable section
namespace NearLinearGoldreich.Labels
open Finset Function Pke Recovery
open AnyPredicate (Lock)

variable {J Ω P : Type} [Fintype J] [Finite Ω] [Nonempty Ω] [Bits P] [Finite P] {n T s : ℕ}

/-- The key c decrypts, and it stays hidden when the message consists of the labels that it selects from fixed pairs. -/
structure IsCircular {ι : Type} [Finite ι] (s : ℕ) (c : Ω → ι → F2) (enc : Ω → (ι → J → F2) → P)
    (dec : P × (ι → F2) → ι → J → F2) : Prop where
  correct : ((unif Ω).pr fun ω => ∃ M, dec (enc ω M, c ω) ≠ M) ≤ 1 / 4
  hidden : ∀ (Y : ι → F2 → J → F2) (A : P → ι → F2), HasCirc A s → ((unif Ω).pr fun ω => A (enc ω fun i => Y i (c ω i)) = c ω) ≤ 1 / 2

/-- If decryption is correct, then the pairs are uniform. So they can be drawn first, and the key selects the message. -/
theorem IsCircular.lock {ι : Type} [Finite ι] {c : Ω → ι → F2} {enc : Ω → (ι → J → F2) → P} {dec : P × (ι → F2) → ι → J → F2}
    (h : IsCircular s c enc dec) (name : Fin n ≃ ι) (short : len P ≤ T) (small : HasCirc dec T) : Lock n J T s := by
  refine ⟨Ω × (Fin n → J → F2), P, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => enc ω.1 fun i => ω.2 (name.symm i), fun ω i => c ω.1 (name i), fun x i => dec (x.1, fun i => x.2 (name.symm i)) (name i), short,
    IsProj.comp_circ (g := fun (M : ι → J → F2) i => M (name i)) (by fun_prop)
      (small.comp_proj (f := fun x : P × V n => (x.1, fun i => x.2 (name.symm i))) (by fun_prop)), fun A hA => ?_⟩
  refine le_trans (NoisyParity.lc_mix (a := 1 / 2) _ (fun ω : Ω × (Fin n → F2 → J → F2) =>
      A (enc ω.1 fun i => ω.2 (name.symm i) (c ω.1 i), ω.2) = fun i => c ω.1 (name i))
    (fun ω => ∃ M, dec (enc ω M, c ω) ≠ M) (fun ω good => ?_) fun Y => ?_) (by linarith [h.correct])
  · have decrypts (M) : dec (enc ω M, c ω) = M := not_not.1 fun wrong => good ⟨M, wrong⟩
    have uniform : (law fun p : (Fin n → J → F2) × (Fin n → F2 → J → F2) => plant₂ p.1 (fun i => c ω (name i)) p.2) = unif _ :=
      (law_equiv (Equiv.prodComm _ _) _).trans (law_plant₂ fun i => c ω (name i))
    rw [← uniform, pr_law]
    refine congrArg _ (funext fun p => ?_)
    have active (i) : plant₂ p.1 (fun i => c ω (name i)) p.2 (name.symm i) (c ω i) = p.1 (name.symm i) := ite_eq_left (by simp)
    simp only [active, Equiv.apply_symm_apply, decrypts, Equiv.symm_apply_apply]
  · refine le_trans (Law.pr_mono _ fun ω found => ?_) (h.hidden (fun i => Y (name.symm i)) (fun x i => A (x, Y) (name.symm i))
      (IsProj.comp_circ (g := fun (y : V n) i => y (name.symm i)) (by fun_prop) (hA.comp_proj (f := fun x : P => (x, Y)) (by fun_prop))))
    exact funext fun i => (congrFun found (name.symm i)).trans (by simp)

variable {m v K G S : ℕ} {ε : ℝ}

/-- A circuit that finds the hidden bits, for one of the two values of γ, finds the secrets up to constants. -/
theorem hiddenBits_hidden {Coin : Type} [Finite Coin] [Nonempty Coin] {e : Coin → F2} (hard : ParitiesHard m v K (bias e) S ε)
    (hv : v + 4 ≤ m) (hK : K ≤ 2 ^ m) (few : Fintype.card (Team v K J × Fin G) + 2 ≤ 2 ^ m) (size : s + (2 ^ m) ^ 12 ≤ S)
    (Y : Edge v K → F2 → J → F2) {A : Ciphertext v K G J → Edge v K → F2} (hA : HasCirc A s) :
    bias e ^ 2 * ((unif (Coins v K G J Coin)).pr fun ω => A (encrypt e ω fun i => Y i (hiddenBits ω.1 i)) = hiddenBits ω.1) ≤ 4 * ε := by
  have sixteen : 16 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (show 4 ≤ m by omega)
  have room : (2 ^ m) ^ 8 + (2 ^ m) ^ 8 + (2 ^ m) ^ 9 ≤ (2 ^ m) ^ 12 := by
    generalize 2 ^ m = Z at sixteen
    monomial_bound sixteen
  have each (γ : F2) := secrets_hidden hard (by omega) (by omega) hK few
    ((small_integrate (by omega) (by omega) hK sixteen).comp (hA.comp (small_simulate Y γ (by omega) hK (by omega) sixteen))) (by omega)
  have guess := (unif (Coins v K G J Coin)).pr_exists_le fun γ ω =>
    integrate (A (simulate Y γ fun i => noisySample e ω.1 (ω.2 i))) = fun a x => ω.1 a x + ω.1 a 0
  rw [F2.sum_univ] at guess
  rw [← pr_of_law (law_bijective (Involutive.bijective (moved_moved (G := G) (Coin := Coin) Y)))]
  refine (mul_le_mul_of_nonneg_left (le_trans (Law.pr_mono _ fun ω found => ⟨sumAt ω.1 0, ?_⟩) guess) (sq_nonneg _)).trans ?_
  · rw [mul_add]
    linarith [each 0, each 1]
  · rw [← encrypt_selected, ← integrate_hiddenBits]
    exact congrArg integrate found

/-- **Lemma 11.1.** Noisy parities of bias 1/D give a hard planted distribution, if there are enough samples for all labels. -/
theorem planted {D : ℕ} [Nonempty J] (hard : ParitiesHard m v K (1 / D) S ε) (hD : 0 < D) (hK : 0 < K) (hv : 0 < v)
    (enough : K * (v * (2 * Fintype.card J)) * (8 * (m + 2) * D ^ 2 * 2 ^ v) + 2 ≤ 2 ^ m) (size : s + (2 ^ m) ^ 12 ≤ S)
    (advantage : 8 * (D : ℝ) ^ 2 * ε ≤ 1) : ∃ n ≤ 2 ^ m, Lock n J ((2 ^ m) ^ 12) s := by
  have : Nonempty (Fin (2 * D)) := ⟨⟨0, by omega⟩⟩
  have real : (0 : ℝ) < D := Nat.cast_pos.2 hD
  obtain ⟨e, he⟩ : ∃ e : Fin (2 * D) → F2, bias e = 1 / D :=
    ⟨_, (bias_threshold (a := D - 1) (by omega)).trans (by rw [Nat.cast_sub hD]; push_cast; field_simp; ring)⟩
  rw [← he] at hard
  -- All index sets are smaller than the set of the samples.
  have hJ : 0 < Fintype.card J := Fintype.card_pos
  have le (a b : ℕ) (h : K * (v * (2 * Fintype.card J)) * (8 * (m + 2) * D ^ 2 * 2 ^ v) = a * b) : a ≤ 2 ^ m :=
    (Nat.le_of_dvd (by positivity) ⟨b, h⟩).trans ((Nat.le_add_right ..).trans enough)
  have few_K := le K (v * (2 * Fintype.card J) * (8 * (m + 2) * D ^ 2 * 2 ^ v)) (by ring)
  have few_G := le (8 * (m + 2) * D ^ 2 * 2 ^ v * 2) (K * v * Fintype.card J) (by ring)
  have few_bits := le (K * (v * 2 ^ v) * Fintype.card J) (16 * (m + 2) * D ^ 2) (by ring)
  have short := (Nat.pow_le_pow_iff_right one_lt_two).1 (le (2 ^ (v + 4)) (K * v * Fintype.card J * (m + 2) * D ^ 2) (by ring))
  have edges : Fintype.card (Edge v K) = K * (v * 2 ^ v) := by simp
  have few_edges := edges.trans_le ((Nat.le_mul_of_pos_right _ hJ).trans few_bits)
  have many : ((m + 2 : ℕ) : ℝ) ≤ (8 * (m + 2) * D ^ 2 * 2 ^ v : ℕ) * (bias e ^ 2 * (1 / 2 ^ v) / 8) := by
    rw [he]
    push_cast
    exact le_of_eq (by field_simp)
  clear le
  generalize 8 * (m + 2) * D ^ 2 * 2 ^ v = G at enough few_G many
  have few : Fintype.card (Team v K J × Fin G) + 2 ≤ 2 ^ m := by simpa using enough
  have sixteen : 16 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (show 4 ≤ m by omega)
  refine ⟨_, few_edges, IsCircular.lock (c := fun ω : Coins v K G J (Fin (2 * D)) => hiddenBits ω.1) (enc := encrypt e)
    ⟨(decryption_error (by rw [he]; positivity) many).trans ?_, fun Y A hA => ?_⟩ (Fintype.equivFin _).symm ?_
    (small_decrypt (by omega) few_K few_G ((Nat.le_mul_of_pos_left _ (by positivity)).trans few_bits) few_edges sixteen)⟩
  · have : (Fintype.card (Edge v K × J) : ℝ) ≤ 2 ^ m := by rw [Fintype.card_prod, edges]; exact_mod_cast few_bits
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  · have hidden := mul_le_mul_of_nonneg_left (hiddenBits_hidden hard short few_K few size Y hA) (sq_nonneg (D : ℝ))
    rw [he, ← mul_assoc, ← mul_pow, mul_one_div, div_self real.ne', one_pow, one_mul] at hidden
    exact hidden.trans (by linarith)
  · have count := (Nat.le_add_right ..).trans few
    have : v ≤ 2 ^ m := le_trans (by omega) m.lt_two_pow_self.le
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    generalize Fintype.card (Team v K J × Fin G) = N at count
    generalize 2 ^ m = Z at sixteen count this few_K
    monomial_bound sixteen

end NearLinearGoldreich.Labels
