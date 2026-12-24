import OwnKey.CounterMode.HashFunction
import OwnKey.CounterMode.Majority
import OwnKey.CounterMode.NaturalProperty
import OwnKey.CounterMode.OneCoin
import OwnKey.Scheme.NaturalProperties
import Shared.Complexity.Math.Log2
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.Losses

/-! # Counter mode and the hash function (Section 8)

A shallow, circular secure cipher meets both requirements of the public-key scheme, because the failure of either one
would break its counter mode.

* A natural property tells encryptions of zeros from encryptions of a uniform message (`NaturalProperty`). This is the
  only use of low depth.
* A solver for the hint problem finds the key. Encryptions of the key and of zero give labels (`Samples`), one coin for
  each label turns them into an instance whose hidden bits are the key (`OneCoin`), and repeating this gives all its
  bits (`Majority`). Finding the key wins the game (`Game`). This is the only use of encryptions of the key.

A hash function for free-XOR garbling gives such a cipher (`HashFunction`). -/

namespace OwnKey
open Complexity Cryptography Filter

/-! ## A solver for the hint problem finds the key -/

/-- L Z² votes with the advantage 1/Z are enough for all the bits of a key. -/
private theorem votes_suffice {m n L Z : ℕ} (key_fits : m * n ≤ L) (n_le : n ≤ L) (Z_pos : 0 < Z) :
    m * n * Real.exp (-(2 * (L * Z ^ 2 : ℕ) * (1 / Z) ^ 2)) ≤ 1 / 2 ^ n := by
  have exponent : 2 * ((L * Z ^ 2 : ℕ) : ℝ) * (1 / Z) ^ 2 = (L + L : ℕ) := by push_cast; field_simp; ring
  calc (m * n : ℝ) * _ ≤ 2 ^ L * (1 / 2 ^ (L + n)) :=
        mul_le_mul (by exact_mod_cast key_fits.trans Nat.lt_two_pow_self.le)
          (exp_neg_le_one_div_two_pow (exponent ▸ Nat.cast_le.2 (by omega))) (Real.exp_pos _).le (by positivity)
    _ = 1 / 2 ^ n := by rw [pow_add]; field_simp

/-- If the hint problem has solvers of size Z at a length L above the size of the cipher, then samples reveal every key.
The adversary's size is polynomial in any bound M on L and Z. -/
theorem solver_finds_key {m n L T Z M : ℕ} {E : Key m n → Str n → Str n} (solved : HintProblemIsSolved L Z)
    (size : HasCirc (Function.uncurry E) T) (key_fits : m * n ≤ L) (cipher_fits : T + n ≤ L) (Z_pos : 0 < Z)
    (two_le : 2 ≤ M) (L_le : L ≤ M) (Z_le : Z ≤ M) : SamplesRevealKey E (M ^ 15) (1 - 1 / 2 ^ n) := by
  have key_le : m * n ≤ M := key_fits.trans L_le
  have n_le : n ≤ M := by omega
  -- Step 1: the map from the key to the bits of the pads has a solver.
  have solver : HasSolver (padBits (L := L) E) Z := solved _ _ _ _ (by simpa) (hasCirc_padBits size) <|
    calc _ = m * n * L * (T + n) := by simp; ring
      _ ≤ L ^ 3 := by rw [pow_three']; gcongr
  -- Step 2: with our coins, the solver predicts each bit of the key.
  obtain ⟨predictor, small, predicts⟩ := exists_predictor_of_solver solver
  -- Step 3: take the majority of L Z² predictions.
  refine ⟨_, inferInstance, (predictor.iid (Fin (L * Z ^ 2))).map .vote, ?_, ?_, fun k => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    monomial_bound two_le
  · simp only [Law.mem_support_map, Law.mem_support_pi]
    rintro _ ⟨A, possible, rfl⟩
    exact (SampleAdversary.hasCirc_vote fun run => small _ (possible run)).mono (by monomial_bound two_le)
  · exact (sub_le_sub_left (votes_suffice key_fits (by omega) Z_pos) 1).trans
      (SampleAdversary.vote_finds_key E k predictor (by positivity) (predicts k))

private theorem mul_pow_add_le_pow {n : ℕ} (large : 2 ≤ n) (c : ℕ) : n * n ^ c + n ≤ n ^ (c + 2) :=
  calc n * n ^ c + n ≤ 2 * (n * n ^ c) := by linarith [Nat.le_mul_of_pos_right n (by positivity : 0 < n ^ c)]
    _ ≤ n * (n * n ^ c) := Nat.mul_le_mul_right _ large
    _ = n ^ (c + 2) := by ring

variable {N : BlockLengths} {m : ℕ → ℕ} {E : (n : ℕ) → Key (m n) n → Str n → Str n} {c : ℕ} {s : ℝ}

/-- **Lemma 8.2.** Suppose that the hint problem is not hard. Then for infinitely many n, some adversary of
quasi-polynomial size that asks for samples finds every key with probability at least 1 - 2^-n. -/
theorem samples_reveal_key (easy : ¬HintProblemIsHard)
    (size : ∀ᶠ n in N.large, m n ≤ n ^ c ∧ HasCirc (Function.uncurry (E n)) (n ^ c)) :
    ∃ S, Shared.QuasiPolyBounded S ∧ ∃ᶠ n in N.large, SamplesRevealKey (E n) (S n) (1 - 1 / 2 ^ n) := by
  obtain ⟨γ, solved⟩ : ∃ γ : ℕ, ∃ᶠ L in atTop, HintProblemIsSolved L (2 ^ L.log2 ^ γ) := not_forall.1 easy
  refine ⟨fun n => (n ^ (c + 3) + 2 ^ (n ^ (c + 3)).log2 ^ γ) ^ 15, by fun_prop, fun safe => ?_⟩
  -- Take a length L at which the hint problem is solved, and a block length n with n^(c + 2) ≤ L ≤ n^(c + 3).
  have root := N.exists_root (size.and (safe.and (N.eventually (eventually_ge_atTop 2)))) (a := c + 2) (by omega)
  obtain ⟨L, solved, n, lower, (upper : L ≤ n ^ (c + 3)), ⟨short_key, size⟩, safe, large⟩ :=
    (solved.and_eventually root).exists
  have fits : n * n ^ c + n ≤ L := (mul_pow_add_le_pow large c).trans lower
  have key_fits : m n * n ≤ L := by linarith [Nat.mul_le_mul_left n short_key]
  have cipher_fits : n ^ c + n ≤ L := by linarith [Nat.le_mul_of_pos_left (n ^ c) (by omega : 0 < n)]
  have solver_le : 2 ^ L.log2 ^ γ ≤ 2 ^ (n ^ (c + 3)).log2 ^ γ :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (log2_mono upper) γ)
  exact safe <| solver_finds_key solved size key_fits cipher_fits (by positivity) (le_add_right (by omega))
    (le_add_right upper) (le_add_left solver_le)

/-! ## The two requirements -/

/-- **Case 1 of Theorem 1.1.** If one output bit of a secure cipher is shallow, then there are no natural properties. -/
theorem no_natural_properties_of_counter_mode (pos : 0 < s)
    (shallow : ∀ᶠ n in N.large, ∃ j, ∀ k, HasDepth (fun x => E n k x j) (c * n.log2))
    (secure : ∀ᶠ n in N.large, CircularSecure (E n) (subexponential s n) (1 / 3)) : ¬NaturalPropertiesExist := by
  -- The adversary can afford a message with one block for each entry of a table on n^(s/2) variables.
  have room : ∀ᶠ n : ℕ in atTop, 2 ^ ⌊(n : ℝ) ^ (s / 2)⌋₊ * (n + 2) ≤ subexponential s n := by growth
  refine no_natural_properties_of_block_lengths N (c := c + 6) (half_pos pos) ?_
  filter_upwards [shallow, secure, N.eventually room, N.eventually (eventually_ge_atTop 2)]
    with n ⟨j, shallow⟩ secure room large μ few
  have log_pos : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
  have table : 2 ^ μ ≤ 2 ^ ⌊(n : ℝ) ^ (s / 2)⌋₊ := Nat.pow_le_pow_right two_pos (Nat.le_floor few)
  exact secure.no_natural_property shallow ((Nat.mul_le_mul_right _ table).trans room) (by linarith)

private theorem quasiPolyBounded_le_subexponential {f : ℕ → ℕ} (bounded : Shared.QuasiPolyBounded f) (pos : 0 < s) :
    ∀ᶠ n in atTop, f n ≤ subexponential s n :=
  have real : ∀ᶠ n in atTop, (f n : ℝ) ≤ 2 ^ (n : ℝ) ^ s := by growth
  real.mono fun _ => Nat.le_floor

/-- **Case 2 of Theorem 1.1.** If a cipher of polynomial size is circular secure, then the hint problem is hard. -/
theorem hint_problem_is_hard_of_counter_mode (pos : 0 < s)
    (size : ∀ᶠ n in N.large, m n ≤ n ^ c ∧ HasCirc (Function.uncurry (E n)) (n ^ c))
    (secure : ∀ᶠ n in N.large, CircularSecure (E n) (subexponential s n) (1 / 3)) : HintProblemIsHard := by
  by_contra easy
  -- Otherwise an adversary of quasi-polynomial size finds the key,
  obtain ⟨S, small, found⟩ := samples_reveal_key easy size
  have room : ∀ᶠ n in atTop, S n * (6 * n + 2) + (n ^ c + 8 * n + 1) ≤ subexponential s n :=
    quasiPolyBounded_le_subexponential (by fun_prop) pos
  obtain ⟨n, found, ⟨-, size⟩, secure, room, large⟩ :=
    (found.and_eventually (size.and (secure.and (N.eventually (room.and (eventually_ge_atTop 2)))))).exists
  -- which circular security does not allow.
  have hidden : (1 - 1 / 2 ^ n : ℝ) ≤ 1 / 3 + 1 / 2 ^ n := secure.samples_hide_key size found room
  have tiny : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two large)
  linarith

/-! ## The hash function -/

/-- **The proof of Corollary 8.3.** For a shallow, circular correlation robust H, the keyed function H(x ⊕ k) meets the
three hypotheses of Theorem 1.1. -/
theorem hashCipher_qualifies {H : (n : ℕ) → Str n → Str n} (pos : 0 < s)
    (shallow : ∀ᶠ n in N.large, ∀ j, HasDepth (fun x => H n x j) (c * n.log2))
    (robust : ∀ᶠ n in N.large, CircularCorrelationRobust (H n) (subexponential s n)) :
    (∀ᶠ n in N.large, 1 ≤ n ^ (c + 2) ∧ HasCirc (Function.uncurry (hashCipher (H n))) (n ^ (c + 2))) ∧
    (∀ᶠ n in N.large, ∃ j, ∀ k, HasDepth (fun x => hashCipher (H n) k x j) ((c + 2) * n.log2)) ∧
    ∀ᶠ n in N.large, CircularSecure (hashCipher (H n)) (subexponential (min s (1 / 2)) n) (1 / 3) := by
  have large := N.eventually (eventually_ge_atTop 2)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [shallow, large] with n shallow large
    have size : HasCirc (H n) (n * n ^ c) := by simpa using HasCirc.pi_const fun j => (shallow j).hasCirc_pow (by omega)
    exact ⟨Nat.one_le_pow _ _ (by omega), (hasCirc_hashCipher size).mono (mul_pow_add_le_pow large c)⟩
  · filter_upwards [shallow, large] with n shallow large
    have log_pos : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
    exact ⟨⟨0, by omega⟩, fun k => (hasDepth_hashCipher (shallow _) k).mono (by linarith)⟩
  · have birthday : ∀ᶠ n in atTop, 12 * subexponential (1 / 2) n ^ 2 ≤ 2 ^ n := by growth
    filter_upwards [robust, large, N.eventually (quasiPolyBounded_le_subexponential (.const 12) pos),
      N.eventually birthday] with n robust large strong birthday
    have n_pos : 0 < n := by omega
    exact robust.circularSecure n_pos (subexponential_mono n_pos (min_le_left ..)) strong
      (by grw [subexponential_mono n_pos (min_le_right s (1 / 2)), birthday])

end OwnKey
