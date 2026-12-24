import AlekhnovichSize.Statements
import AlekhnovichSize.Count
import AlekhnovichSize.Background.Sparse
import Shared.Cryptography.Levels

/-!
# Checks on the definitions

The strongest checks are two of the theorems. `Tightness` and `UsualKeySuffices` show that, if decoding is hard, the two models
contain schemes that are efficient, correct and secure. Here we check that the hardness of decoding is a question about
computation, that broken schemes fail the definitions, that `c(φ)` is a true infimum, and that the library's "infinitely often" is
the paper's.
-/

noncomputable section
namespace AlekhnovichSize.Sanity
open Complexity Cryptography Filter Finset Matrix

variable {n r t : ℕ}

/-- Decoding is not hard for want of information. With unlimited time the error is found, if there are far fewer errors than
syndromes. -/
theorem unlimited_time_decodes (le : t ≤ n) : ∃ solve : _ → Str n, ((SD n r t).pr fun p => solve p.1 ≠ p.2) ≤ n.choose t / 2 ^ r := by
  refine ⟨fun p => Classical.epsilon fun e => hammingNorm e = t ∧ p.1 *ᵥ e = p.2, ?_⟩
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const_support _ fun e he => ?_)
  have collides (e' : Str n) : ((unif (Matrix (Fin r) (Fin n) F2)).pr fun H => e' ≠ e ∧ H *ᵥ e' = H *ᵥ e) ≤ 1 / 2 ^ r := by
    by_cases same : e' = e
    · simp [same]
    · simpa [same, mulVec_sub, sub_eq_zero] using (pr_eq_of_unif (Noise.law_mulVec (ι := Fin r) (sub_ne_zero.2 same)) 0).le
  rw [div_eq_mul_one_div, ← Noise.card_weight]
  refine le_trans (Law.pr_mono _ fun H wrong => ?_) (Law.pr_exists_mem_le_card_mul _ _ fun e' _ => collides e')
  have found := Classical.epsilon_spec (p := fun e' => hammingNorm e' = t ∧ H *ᵥ e' = H *ᵥ e)
    ⟨e, (mem_support_fixedWeight le).1 he, rfl⟩
  exact ⟨_, mem_filter.2 ⟨mem_univ _, found.1⟩, wrong, found.2⟩

/-- Nor is it easy for want of entropy. A guess that ignores the syndrome is right once in `n choose t` times. -/
theorem blind_guess_fails (le : t ≤ n) (guess : Matrix (Fin r) (Fin n) F2 → Str n) :
    ((SD n r t).pr fun p => p.2 = guess p.1.1) ≤ 1 / n.choose t := by
  refine Law.ex_le_const (unif (Matrix (Fin r) (Fin n) F2)) fun H => (mass_fixedWeight le (guess H)).trans_le ?_
  split_ifs <;> simp

/-- The diagonal argument in the proof of Theorem 4.3. If each polynomial is defeated at infinitely many lengths, then there is one
infinite set of lengths along which all of them are. (`Monotonic P` says that `P` also holds for fewer gates and a larger
advantage.) -/
theorem infinitelyOften_iff {P : ℕ → ℕ → ℝ → Prop} (mono : Monotonic P) :
    InfinitelyOften P ↔ ∃ I : Set ℕ, I.Infinite ∧ Polynomially fun n T ε => n ∈ I → P n T ε := by
  refine ⟨fun h => ?_, fun ⟨I, infinite, h⟩ c => (Nat.frequently_atTop_iff_infinite.2 infinite).mp (h c)⟩
  choose x large holds using fun c => frequently_atTop.1 (h c) (c + 1)
  refine ⟨Set.range x, Nat.frequently_atTop_iff_infinite.1 (frequently_atTop.2 fun c => ⟨x c, Nat.le_of_lt (large c), c, rfl⟩),
    fun c => (eventually_gt_atTop ((range c).sup x)).mono ?_⟩
  rintro _ late ⟨j, rfl⟩
  have pos : 0 < x j := (Nat.succ_pos j).trans_le (large j)
  have le : x j ^ c ≤ x j ^ j := Nat.pow_le_pow_right pos (le_of_not_gt fun lt => (le_sup (mem_range.2 lt)).not_gt late)
  exact mono (holds j) le (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.pow_pos pos)) (Nat.cast_le.2 le))

/-- It applies to both sides of Theorem 4.3. -/
theorem monotonic_hides (E : ∀ k, OneBitScheme k) : Monotonic fun k => (E k).Hides :=
  fun _ _ _ _ _ h le le' guess small => (h guess (small.mono le)).trans le'

theorem monotonic_decoding (t : ℕ → ℕ) : Monotonic fun k => Unpredictable (SD (2 * k) k (t k)) :=
  fun _ _ _ _ _ h le le' guess small => (h guess (small.mono le)).trans le'

/-! ## Broken schemes -/

/-- The sender draws a key and sends it as the hint. -/
def clearKEM (P : Exchange) (κ : ℕ) : AlekhnovichKEM P where
  hintLength := κ
  keyLength := κ
  encaps := (unif (Str κ)).map fun key _ => (key, key)
  decaps := .pure fun p => p.2.2.2

/-- It never fails, and it does not have two bits of security in the sense of `Achieves.secure`. -/
theorem clearKEM_insecure (P : Exchange) {κ lam : ℕ} (two : 2 ≤ lam) (long : 2 ≤ κ) : (clearKEM P κ).failure = 0 ∧
    ¬BitSecure lam fun T ε => Unpredictable (clearKEM P κ).session T (1 / 2 ^ (clearKEM P κ).keyLength + ε) := by
  refine ⟨by simp [AlekhnovichKEM.failure, clearKEM, Law.pr], fun h => ?_⟩
  have found := h 1 le_rfl (fun p => p.2.2.2) (IsProj.hasCirc (by fun_prop))
  have quarter {x : ℕ} (hx : 2 ≤ x) : (1 / 2 ^ x : ℝ) ≤ 1 / 2 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hx)
  simp only [AlekhnovichKEM.session, clearKEM, Law.pr_bind, Law.pr_map, Law.map_map, Law.pr_true, Law.ex_const, Real.rpow_natCast,
    Nat.cast_one] at found
  linarith [quarter two, quarter long]

/-- The sender draws a key and sends no hint. -/
def silentKEM (P : Exchange) (κ : ℕ) (decaps : Randomized (P.Setup × (Fin P.ℓA → Str P.n) × (Fin P.ℓB → Str P.kB) × Str 0) (Str κ)) :
    AlekhnovichKEM P where
  hintLength := 0
  keyLength := κ
  encaps := (unif (Str κ)).map fun key _ => (0, key)
  decaps := decaps

/-- Whatever the recipient does, it can only guess the key. -/
theorem silentKEM_fails (P : Exchange) (κ : ℕ) (decaps) : (silentKEM P κ decaps).failure = 1 - 1 / 2 ^ κ := by
  have guess (x : Str κ) : (unif (Str κ)).pr (x ≠ ·) = 1 - 1 / 2 ^ κ := by
    rw [Law.pr_not, Law.pr_congr _ fun _ => eq_comm, pr_unif_eq, card_str, Nat.cast_pow, Nat.cast_ofNat]
  refine ((unif P.Setup).ex_congr fun A => (P.recipientErrors.ex_congr fun e => (P.senderErrors.ex_congr fun f => ?_).trans
    (Law.ex_const ..)).trans (Law.ex_const ..)).trans (Law.ex_const ..)
  exact (Law.ex_comm (unif (Str κ)) decaps _).trans ((Law.ex_congr _ fun D => guess _).trans (Law.ex_const ..))

/-- The one-bit scheme whose public key is zero, so that the message is sent in the clear. -/
def zeroKey (k : ℕ) : OneBitScheme k where
  ℓ := 1
  h := 1
  p := 1 / 40
  c := 1
  p_nonneg := by norm_num
  p_le := le_rfl
  c_ne_zero := fun h => one_ne_zero (congrFun h 0)
  recipient := .pure (fun _ => 0, fun p => (p.2 0).2 0)

/-- It always decrypts, and it hides nothing. -/
theorem zeroKey_insecure (k T : ℕ) {ε : ℝ} (lt : ε < 1) : (zeroKey k).correlation = 1 ∧ ¬(zeroKey k).Hides T ε := by
  have clear (B : Words k k) (b : F2) : (((zeroKey k).encrypt B 0 b).ex fun ct => bitSign (b + (ct (0 : Fin 1)).2 (0 : Fin 1))) = 1 := by
    refine (Law.ex_pi_apply (A := fun _ : Fin 1 => Str k × Str 1) _ 0 fun ct => bitSign (b + ct.2 0)).trans ?_
    refine (Law.ex_congr (bernoulliBits (Fin (2 * k)) (1 / 40)) fun f => ?_).trans (Law.ex_const _ 1)
    change bitSign (b + ((0 : Words 1 k) *ᵥ f + b • (1 : Str 1)) 0) = 1
    simp [bitSign_add]
  have all : ((unif (Words k k)).ex fun B => (unif F2).ex fun b =>
      ((zeroKey k).encrypt B 0 b).ex fun ct => bitSign (b + (ct (0 : Fin 1)).2 (0 : Fin 1))) = 1 := by simp only [clear, Law.ex_const]
  exact ⟨all, fun h => lt.not_ge (all.ge.trans
    (h (fun p => (p.2.2 (0 : Fin 1)).2 (0 : Fin 1)) (IsProj.hasCirc (by fun_prop))))⟩

/-! ## The constant -/

/-- `c(φ) > 6.32` for every `φ ≥ 0`. So the infimum is not over the empty set, where it would be `0`. -/
theorem lt_sizeConstant {φ : ℝ} (nonneg : 0 ≤ φ) : 6.32 < sizeConstant φ := by
  have numbers : flipRate (1 / 2) ≤ 0.4 ∧ 0.01 ≤ capacity 0.4 ∧ 0.01 ≤ binaryKL 0.4 (flipRate (1 / 2)) / Real.log 2 :=
    ⟨by numerical, by numerical, by numerical⟩
  refine constants.1.1.trans_le (le_csInf ⟨_, 100 * (φ + 1), 1 / 2, by positivity, one_half_pos,
    ⟨0.4, numbers.1, by norm_num, by nlinarith [numbers.2.1], by nlinarith [numbers.2.2]⟩, rfl⟩ ?_)
  rintro _ ⟨α, θ, hα, hθ, ⟨p', le, half, rate, exponent⟩, rfl⟩
  exact Count.sizeConstant_le hα hθ ⟨p', le, half, rate, nonneg.trans exponent⟩

end AlekhnovichSize.Sanity
