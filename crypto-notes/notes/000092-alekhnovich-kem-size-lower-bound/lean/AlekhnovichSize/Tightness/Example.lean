import AlekhnovichSize.Tightness
import Shared.Complexity.Circuit.Majority
import Shared.Cryptography.OneWay.Counting

/-!
# The other hypotheses of the size bound can be met, and efficiency is needed

`tightness` gives a KEM that seldom fails. Under the same assumption on decoding, there is also one with as few vectors as
Theorem A.2(a) asks for, and one with that few vectors that fails with probability at most `2^(-m λ)`, for any `m`. So the
hypotheses of Theorem A.2(a) hold together at every `φ`, and so do those of the second half of Theorem 3.1. There is one with
many vectors as well. A recipient with unlimited time gets below the bound.
-/

noncomputable section
namespace AlekhnovichSize.Tightness
open Complexity Cryptography FewVectors Filter Finset Matrix Real

/-- The KEM of the count has only `O(√λ)` vectors. -/
theorem exists_few_vectors (optimal : PrangeOptimal) : ∀ᶠ lam : ℕ in atTop, ∃ (P : Exchange) (K : AlekhnovichKEM P),
    K.Achieves lam 16 ∧ K.failure ≤ 1 / 2 ∧ P.ℓA ≤ lam / logb 2 lam ^ 2 := by
  have C0 := Count.capacity_pos (θ := 1) one_pos
  obtain ⟨B, B0, large⟩ : ∃ B : ℝ, 0 < B ∧ (B ^ 2)⁻¹ < capacity (flipRate 1) := by
    refine ⟨2 / √(capacity (flipRate 1)), by positivity, ?_⟩
    rw [div_pow, sq_sqrt C0.le, inv_div]
    exact div_lt_self C0 (by norm_num)
  filter_upwards [eventually_achieves (γ := 2) (A := 3) optimal one_lt_two three_pos B0,
    eventually_hasCode (γ := 2) (A := 3) two_pos three_pos B0 one_pos one_half_pos (by norm_num) large,
    show ∀ᶠ lam : ℕ in atTop, B * √lam ≤ lam / logb 2 lam ^ 2 by growth]
    with lam achieves ⟨ℓ, ℓ0, side, encode, decode, _, decoder, corrects⟩ few
  exact ⟨_, _, achieves ℓ ℓ0 side encode decode decoder, usualKEM_failure_le corrects, side.trans few⟩

/-- The repetition code of length `b`. -/
theorem repetition_code (b : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1 / 4) :
    HasCode (Str 1) (bernoulliBits (Fin b) q) ((b + 2) ^ 3) (exp (-(2 * b * (1 / 4) ^ 2))) := by
  refine ⟨fun x _ => x 0, fun y _ => majority y, IsProj.hasCirc (by fun_prop), ?_, fun x => ?_⟩
  · exact (HasCirc.pi_const fun _ => hasCirc_majority_of (s := 0) (m := b) (b := fun l (y : Str b) => y l)
      (fun l => IsProj.hasCirc (by fun_prop)) (by simp)).mono (by simp)
  have tail := hoeffding_binomial_upper (ε := 1 / 4) q0 (by linarith) (Fintype.card (Fin b)) (by norm_num)
  rw [← pr_bernoulli_hammingNorm q0 (by linarith), Fintype.card_fin] at tail
  refine le_trans (Law.pr_mono _ fun z wrong => ?_) tail
  have half := two_mul_card_le_of_majority_ne fun right : majority (fun l => x 0 + z l) = x 0 =>
    wrong (funext (Fin.forall_fin_one.2 right))
  have total := card_zero_add_hammingNorm z
  simp only [add_eq_left, Fintype.card_fin] at half total
  linarith [mul_le_mul_of_nonneg_left q1 b.cast_nonneg, show (b : ℝ) ≤ 2 * hammingNorm z by norm_cast; omega]

/-- If the recipient has one vector, then the table has one row, and its noise is exactly independent. Cut it into `g` pieces. -/
theorem HasCode.row {k t g b κ lam S : ℕ} {δ : ℝ} (h : HasCode (Str κ) (bernoulliBits (Fin b) (flipChance (k + k) t)) S δ)
    (le : t ≤ k + k) (fits : lam ≤ g * κ) : HasCode (Str lam) (noiseLaw (.square k 1 (g * b) t)) (g * S) (g * δ) := by
  let read (V : Fin (g * b) → Str 1) (p : Fin g) (y : Fin b) := V (finProdFinEquiv (p, y)) 0
  let write (W : Fin g → Str b) (j : Fin (g * b)) (_ : Fin 1) := W (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have independent (p) : ((noiseLaw (.square k 1 (g * b) t)).map read).map (· p) =
      bernoulliBits (Fin b) (flipChance (k + k) t) := by
    have piece : (fun y : Fin b => finProdFinEquiv (p, y)).Injective := fun x y h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
    let P := Exchange.square k 1 (g * b) t
    change (P.recipientErrors.bind fun e => P.senderErrors.map fun f y => e 0 ⬝ᵥ f (finProdFinEquiv (p, y))) = _
    refine (Law.bind_congr_support _ fun e he => ?_).trans (Law.bind_const P.recipientErrors _)
    have bias := bias_fixedWeight le (e 0)
    rw [Law.bias_eq_pr, (mem_support_fixedWeight le).1 (Law.mem_support_pi.1 he 0)] at bias
    rw [bernoulliBits, flipChance_eq le, show (1 - parityBias (k + k) t t) / 2 = (fixedWeight (k + k) t).pr (e 0 ⬝ᵥ · = 1) by linarith,
      ← Law.map_eq_bernoulliBit, Law.iid, Law.pi_map, ← Law.pi_map_comp (fun _ => fixedWeight (k + k) t) piece]
    rfl
  have pieces : Fintype.card (Fin g) = g := by simp
  rw [← pieces] at fits
  refine (((h.parallel independent).rewire (write := write) (by fun_prop) (by fun_prop) fun W Z => ?_).shorter fits).mono
    (by simp) (by simp)
  funext p y
  simp only [read, write, Pi.add_apply, Equiv.symm_apply_apply]

/-- With one vector for the recipient and `16 m λ²` for the sender, every bit of the key can be repeated `16 m λ` times. -/
theorem exists_almost_never_fails (optimal : PrangeOptimal) {m : ℕ} (pos : 0 < m) : ∀ᶠ lam : ℕ in atTop,
    ∃ (k ℓ t : ℕ) (K : AlekhnovichKEM (.square k 1 ℓ t)),
      K.Achieves lam 16 ∧ K.failure ≤ 1 / 2 ^ (m * lam) ∧ 1 ≤ lam / logb 2 lam ^ 2 := by
  filter_upwards [(show Tendsto (fun lam : ℕ => 2 * lam) atTop atTop by growth).eventually (optimal (33 * m) (1 / 4) (by norm_num)),
    show ∀ᶠ lam : ℕ in atTop, 10 ≤ lam ∧ 256 * (m * lam ^ 2) ≤ lam ^ 3 by growth,
    show ∀ᶠ lam : ℕ in atTop, 50000 * ((lam : ℝ) ^ 3) ^ 7 ≤ 2 ^ (lam / 4 : ℝ) by growth,
    show ∀ᶠ lam : ℕ in atTop, lam * (16 * (m * lam) + 2) ^ 3 ≤ lam ^ 15 by growth,
    show ∀ᶠ lam : ℕ in atTop, 1 ≤ lam / logb 2 lam ^ 2 by growth] with lam looks large spare gates few
  have square : 10 * lam ≤ lam ^ 2 := sq lam ▸ Nat.mul_le_mul_right _ large.1
  have more : lam ^ 2 ≤ m * lam ^ 2 := Nat.le_mul_of_pos_left _ pos
  have columns : lam * (16 * (m * lam)) = 16 * (m * lam ^ 2) := by ring
  obtain ⟨k, hk⟩ : ∃ k, k = 128 * (m * lam ^ 2) := ⟨_, rfl⟩
  have lam0 : (10 : ℝ) ≤ lam := mod_cast large.1
  have flip : flipChance (k + k) (2 * lam) ≤ 1 / 4 := by
    have n0 : (0 : ℝ) < (k + k : ℕ) := Nat.cast_pos.2 (by omega)
    refine (flipChance_le (θ := 1 / 64) (by omega) (by omega) ?_).trans ?_
    · rw [← mul_div_assoc, div_le_div_iff₀ n0 (by norm_num)]
      exact_mod_cast show 2 * lam * (2 * lam) * 64 ≤ 1 * (k + k) by nlinarith
    have rate : ((2 * lam : ℕ) / (k + k : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) n0.le
    unfold flipRate
    linarith [add_one_le_exp (-2 * (1 / 64))]
  obtain ⟨encode, decode, -, decoder, corrects⟩ :=
    (repetition_code (16 * (m * lam)) (Law.pr_nonneg ..) flip).row (g := lam) (lam := lam) (by omega) (by omega)
  specialize looks (k + 1) (by nlinarith [Nat.le_mul_of_pos_left (k + 1) pos]) (by nlinarith)
  refine ⟨k, lam * (16 * (m * lam)), 2 * lam, usualKEM _ encode decode, ?_, (usualKEM_failure_le corrects).trans ?_, few⟩
  · exact usualKEM_achieves (bitSecure_shorten looks (by omega) (by omega))
      (spare.trans (rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))) (decoder.mono gates)
      ⟨large.1, by omega, by omega⟩ (by omega) (by omega)
  have union : (lam : ℝ) ≤ exp (m * lam) := by
    linarith [add_one_le_exp (m * lam : ℝ), show (lam : ℝ) ≤ m * lam by exact_mod_cast Nat.le_mul_of_pos_left lam pos]
  refine (mul_le_mul_of_nonneg_right union (exp_pos _).le).trans ?_
  rw [← exp_add, ← le_log_iff_exp_le (by positivity), one_div ((2 : ℝ) ^ (m * lam)), log_inv, log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left log_two_lt_one.le (show (0 : ℝ) ≤ m * lam by positivity)]

/-- With `16 λ` vectors on each side, every bit of the key can be repeated along a diagonal of the table. This KEM falls under
the case of the proof that uses LPN. -/
theorem exists_many_vectors (optimal : PrangeOptimal) : ∀ᶠ lam : ℕ in atTop,
    ∃ (k ℓ t : ℕ) (K : AlekhnovichKEM (.square k ℓ ℓ t)),
      K.Achieves lam 16 ∧ K.failure ≤ 1 / 2 ^ lam ∧ lam / logb 2 lam ^ 2 < ℓ := by
  filter_upwards [(show Tendsto (fun lam : ℕ => 2 * lam) atTop atTop by growth).eventually (optimal 100 (1 / 4) (by norm_num)),
    show ∀ᶠ lam : ℕ in atTop, 10 ≤ lam ∧ lam ≤ 128 * lam ^ 2 ∧ 128 * lam ^ 2 + 128 * lam ^ 2 ≤ lam ^ 3 by growth,
    show ∀ᶠ lam : ℕ in atTop, 50000 * ((lam : ℝ) ^ 3) ^ 7 ≤ 2 ^ (lam / 4 : ℝ) by growth,
    show ∀ᶠ lam : ℕ in atTop, 16 * lam * 1 * (1 * (16 * lam + 2) ^ 3) ≤ lam ^ 15 by growth,
    show ∀ᶠ lam : ℕ in atTop, 16 * (lam : ℝ) ≤ exp lam by growth,
    show ∀ᶠ lam : ℕ in atTop, lam / logb 2 lam ^ 2 < (16 * lam : ℕ) by growth] with lam looks large spare gates union many
  have square : lam ≤ lam ^ 2 := Nat.le_self_pow (by omega) _
  have lam0 : (10 : ℝ) ≤ lam := mod_cast large.1
  have flip : flipChance (128 * lam ^ 2 + 128 * lam ^ 2) (2 * lam) ≤ 1 / 4 := by
    refine (flipChance_le (θ := 1 / 64) (by omega) (by omega) (le_of_eq (by push_cast; field_simp; norm_num))).trans ?_
    have rate : ((2 * lam : ℕ) / (128 * lam ^ 2 + 128 * lam ^ 2 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)
    unfold flipRate
    linarith [add_one_le_exp (-2 * (1 / 64))]
  have block := ((repetition_code (16 * lam) (Law.pr_nonneg ..) flip).parallel (G := Fin 1)
    (Law.pi_map_apply fun _ => _)).shorter (lam := 1) (by simp)
  rw [Fintype.card_fin, Nat.cast_one, one_mul (exp _)] at block
  obtain ⟨encode, decode, -, decoder, corrects⟩ :=
    block.table (k := 128 * lam ^ 2) (t := 2 * lam) (ℓ := 16 * lam) (g := 1) (lam := lam) (by omega) (by omega) (by omega)
  specialize looks (128 * lam ^ 2 + 16 * lam) (by rw [mul_pow]; omega) (by rw [mul_pow]; omega)
  refine ⟨128 * lam ^ 2, 16 * lam, 2 * lam, usualKEM _ encode decode, ?_, (usualKEM_failure_le corrects).trans ?_, many⟩
  · exact usualKEM_achieves (bitSecure_shorten looks (by omega) (le_of_eq (by ring)))
      (spare.trans (rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith))) (decoder.mono gates) large
      (by omega) (by omega)
  push_cast [mul_one]
  refine (mul_le_mul_of_nonneg_right union (exp_pos _).le).trans ?_
  rw [← exp_add, ← le_log_iff_exp_le (by positivity), one_div ((2 : ℝ) ^ lam), log_inv, log_pow]
  linarith [mul_le_mul_of_nonneg_left log_two_lt_one.le lam.cast_nonneg]

/-! ## The bound needs an efficient recipient -/

/-- With unlimited time, the sender's vector is found from the matrix and its syndrome. -/
theorem exists_unlimited_solver (P : Exchange) : ∃ solve : P.Setup → Str P.kB → Str P.n, ∀ f : Str P.n, hammingNorm f = P.tB →
    ((unif P.Setup).pr fun A => solve A (P.back f + Aᵀ *ᵥ P.front f) ≠ f) ≤ P.n.choose P.tB / 2 ^ P.kB := by
  refine ⟨fun A a => Classical.epsilon fun f => hammingNorm f = P.tB ∧ P.back f + Aᵀ *ᵥ P.front f = a, fun f weight => ?_⟩
  have collides (f' : Str P.n) : ((unif P.Setup).pr fun A =>
      f' ≠ f ∧ P.back f' + Aᵀ *ᵥ P.front f' = P.back f + Aᵀ *ᵥ P.front f) ≤ 1 / 2 ^ P.kB := by
    by_cases same : P.front f' = P.front f
    · refine (Law.pr_eq_zero _ fun A h => h.1 (funext fun i => ?_)).trans_le (by positivity)
      have back : P.back f' = P.back f := add_right_cancel (same ▸ h.2)
      exact Fin.addCases (fun i => congrFun same i) (fun i => congrFun back i) i
    · have := (pr_eq_of_unif (law_vecMul (n := Fin P.kB) (sub_ne_zero.2 same)) (P.back f - P.back f')).le
      rw [card_str, Nat.cast_pow, Nat.cast_ofNat] at this
      refine le_trans (Law.pr_mono _ fun A h => ?_) this
      rw [sub_vecMul, ← mulVec_transpose, ← mulVec_transpose]
      linear_combination h.2
  rw [div_eq_mul_one_div, ← Noise.card_weight]
  refine le_trans (Law.pr_mono _ fun A wrong => ?_) (Law.pr_exists_mem_le_card_mul _ _ fun f' _ => collides f')
  have found := Classical.epsilon_spec
    (p := fun f' => hammingNorm f' = P.tB ∧ P.back f' + Aᵀ *ᵥ P.front f' = P.back f + Aᵀ *ᵥ P.front f) ⟨f, weight, rfl⟩
  exact ⟨_, mem_filter.2 ⟨mem_univ _, found.1⟩, wrong, found.2⟩

/-- A recipient with unlimited time sees no noise, so it needs no redundancy in the code. -/
theorem exists_noiseless_decaps {P : Exchange} {lam : ℕ} {encode : Str lam → P.Table} {decode : P.Table → Str lam}
    (inverse : ∀ x, decode (encode x) = x) (le : P.tB ≤ P.n) :
    ∃ decaps, { usualKEM P encode decode with decaps }.failure ≤ P.ℓB * (P.n.choose P.tB / 2 ^ P.kB : ℝ) := by
  obtain ⟨solve, solves⟩ := exists_unlimited_solver P
  refine ⟨.pure fun (A, e, a, hint) =>
    decode (Function.curry (hint ∘ finProdFinEquiv) + P.sharedBits (P.publicKey A e) fun j => solve A (a j)), ?_⟩
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun e => (Law.ex_comm ..).trans_le (Law.ex_le_const_support _ fun f hf => ?_))
  have union := Law.pr_exists_le_card_mul_const (unif P.Setup) fun j =>
    solves (f j) ((mem_support_fixedWeight le).1 (Law.mem_support_pi.1 hf j))
  rw [Fintype.card_fin] at union
  refine le_trans (Law.ex_mono _ fun A => Law.ex_le_const (unif (Str lam)) fun key => ?_) union
  split_ifs with wrong
  · exact Law.pr_le_one ..
  have right : (fun j => solve A (P.syndromes A f j)) = f := funext fun j => not_not.1 fun h => wrong ⟨j, h⟩
  have found : decode (Function.curry ((Function.uncurry (P.sharedBits (P.publicKey A e) f + encode key) ∘ finProdFinEquiv.symm) ∘
      finProdFinEquiv) + P.sharedBits (P.publicKey A e) fun j => solve A (P.syndromes A f j)) = key := by
    rw [right, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Function.curry_uncurry, add_right_comm,
      F2.module_add_self, zero_add, inverse]
  exact (Law.pr_pure _ _).trans_le (ite_eq_right (not_not.2 found)).le

/-- **The bound needs an efficient recipient.** Take a KEM that meets the hypotheses, and give it a recipient with no limit on its
gates. The other hypotheses do not mention the recipient's circuit, so they still hold. It almost never fails, and it can send
`o(λ^(5/2))` bits. -/
theorem unlimited_time_beats_count (optimal : PrangeOptimal) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ lam : ℕ in atTop,
    ∃ (k ℓ t : ℕ) (K : AlekhnovichKEM (.square k ℓ ℓ t)) (decaps : _), K.Achieves lam 16 ∧
      { K with decaps }.failure ≤ 1 / 2 ^ lam ∧ K.pkLength + K.ctLength ≤ ε * (lam : ℝ) ^ (5 / 2 : ℝ) := by
  have A0 : 0 < ε / 8 := by positivity
  filter_upwards [eventually_achieves (γ := 2) optimal one_lt_two A0 two_pos, eventually_size_le (c := ε) A0 two_pos (by linarith),
    eventually_ge_atTop 1,
    show ∀ᶠ lam : ℕ in atTop, weight 2 lam ≤ length (ε / 8) lam by unfold weight length; growth,
    show ∀ᶠ lam : ℕ in atTop, 2 * √lam ≤ 2 ^ lam by growth,
    show ∀ᶠ lam : ℕ in atTop, weight 2 lam * logb 2 (length (ε / 8) lam + length (ε / 8) lam : ℕ) + 2 * lam ≤ length (ε / 8) lam by
      unfold weight length; growth] with lam achieves size one sparse few unique
  have root : 1 ≤ √(lam : ℝ) := one_le_sqrt.2 (mod_cast one)
  have side : (⌈√(lam : ℝ)⌉₊ : ℝ) ≤ 2 * √lam := by linarith [Nat.ceil_lt_add_one (sqrt_nonneg (lam : ℝ))]
  have fits : lam ≤ ⌈√(lam : ℝ)⌉₊ * ⌈√(lam : ℝ)⌉₊ := by
    exact_mod_cast (mul_self_sqrt lam.cast_nonneg).ge.trans (mul_self_le_mul_self (sqrt_nonneg _) (Nat.le_ceil √(lam : ℝ)))
  generalize ⌈√(lam : ℝ)⌉₊ = ℓ at side fits
  obtain ⟨place⟩ : Nonempty (Fin lam ↪ Fin ℓ × Fin ℓ) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  let encode (x : Str lam) (j i : Fin ℓ) := Function.extend place x 0 (j, i)
  let decode (V : Fin ℓ → Str ℓ) (i : Fin lam) := V (place i).1 (place i).2
  obtain ⟨decaps, rare⟩ := exists_noiseless_decaps (P := exchange 2 (ε / 8) lam ℓ) (encode := encode) (decode := decode)
    (fun x => funext fun i => place.injective.extend_apply x 0 i) (sparse.trans (Nat.le_add_right ..))
  refine ⟨_, ℓ, _, usualKEM (exchange 2 (ε / 8) lam ℓ) encode decode, decaps,
    achieves ℓ (Nat.pos_of_ne_zero (by rintro rfl; omega)) side encode decode (IsProj.hasCirc (by fun_prop)),
    rare.trans ?_, size ℓ side⟩
  clear achieves size rare
  change (ℓ : ℝ) * ((length (ε / 8) lam + length (ε / 8) lam).choose (weight 2 lam) / 2 ^ length (ε / 8) lam) ≤ _
  have k0 : 0 < length (ε / 8) lam := Nat.ceil_pos.2 (by positivity)
  generalize length (ε / 8) lam = k at *
  generalize weight 2 lam = t at *
  have vectors : ((k + k).choose t : ℝ) ≤ 2 ^ (t * logb 2 (k + k : ℕ)) := by
    rw [mul_comm, rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) (Nat.cast_pos.2 (by omega)), rpow_natCast]
    exact_mod_cast Nat.choose_le_pow ..
  have total := rpow_le_rpow_of_exponent_le one_le_two unique
  rw [rpow_add two_pos, two_mul, rpow_add two_pos, rpow_natCast, rpow_natCast] at total
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ total
  calc _ = ((k + k).choose t : ℝ) * (ℓ * 2 ^ lam) := by ring
    _ ≤ _ := by gcongr; exact side.trans few

end AlekhnovichSize.Tightness
