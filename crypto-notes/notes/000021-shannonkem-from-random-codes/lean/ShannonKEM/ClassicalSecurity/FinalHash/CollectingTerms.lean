import ShannonKEM.ClassicalSecurity.FinalHash.FromInnerGame
import ShannonKEM.GeneralForm.Bounds
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.HitsAreRare
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.AdvantagePerStep
import ShannonKEM.DecryptionFailures.Decapsulation.KeysAgree
/-!
# Collecting the terms

This file names the bound in the inner game and the terms that the final hash adds to it. It brings their
sum into the closed form of the theorem, and compares that with key search.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme.Cca
open Classical Sum Basic Transform ShannonKEM.Search
attribute [local irreducible] avg
set_option exponentiation.threshold 1000
variable [Coding] {R : Parameters} {C : Constants} {p : Weights} {n r G Φa Φb W W' u s level : ℕ}

/-- In the chosen-ciphertext game, where the shared key is the final hash, the advantage is at most
`bound U S T h e`. -/
def SecureWithHash (R : Parameters) (bound : (U S T h e : ℕ) → ℚ) : Prop :=
  ∀ p, (pad R.encryption p).withLongTag.CcaSecure (n := R.keyBlocks) id bound

/-- A bound may be replaced by a larger one, or by one that is at least 1. -/
theorem SecureWithHash.weaken {b b' : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (secure : SecureWithHash R b)
    (weaker : ∀ U S T h e, 2 ^ 14 ≤ h → 1 ≤ b' U S T h e ∨ b U S T h e ≤ b' U S T h e) :
    SecureWithHash R b' := by
  intro p B _ dig U S dest K who h h' c e d T E query longQuery encryption digest charge cost yes
  have probability (real) : (pad R.encryption p).withLongTag.ccaGame (n := R.keyBlocks)
      dig id dest who yes real ∈ Set.Icc 0 1 := by
    iterate 7 refine avg_01 fun _ => ?_
    exact ind_01 _
  rcases weaker U S T h e query with large | larger
  · exact abs_sub_le_of_one_le (probability _) (probability _) large
  · exact le_trans
      (secure p B dig U S dest K who h h' c e d T E query longQuery encryption digest charge cost)
      larger

/-- The bound in the inner game, for the losses `Φa` and `Φb` and the weights `p`. -/
def innerBound (R : Parameters) (C : Constants) (p : Weights) (G Φa Φb W W' U S T h : ℕ) : ℚ :=
  boundOnHits R C p G Φa Φb W W' U S T h +
  -- hashing a message that fails to decrypt, or whose tag belongs to another input too
  triesPerQuery R * (T / h) * (257 / 256 * (C.worstFailure U + U / 2 ^ 384) + 2 ^ R.lm / 2 ^ 559) +
  -- guessed key seeds and tags, and collisions
  costOfTrial R C G U S T * (U / 2 ^ 317) + 5 * S ^ 2 / 2 ^ 321

/-- The same terms, sorted into multiples of the solver's cost and of the number of hash queries. The
solver's overhead is `G`, with `gs` more for each ciphertext and `gu` for each key. The numbers `a`, `b`,
`b'`, `γ` and `η` are the five coefficients of `hitSources`. A hash query is worth `q` guesses, and `δ`
bounds the failure probability. -/
def innerTerms (R : Parameters) (G gs gu W W' : ℕ) (a b b' γ η q δ : ℚ) (U S T h : ℕ) : ℚ :=
  -- decoding a key or a ciphertext, and guessing a key seed or a tag
  (T + G + 4 + S * gs + U * gu : ℕ) *
    (U * a / W + S * (b + b' * (T / h * q / 2 ^ R.lm)) / W' + U / 2 ^ 317) +
  -- finding a failure or a shared tag, and guessing a message
  T / h * (q * (257 / 256 * δ + 2 ^ R.lm / 2 ^ 559 +
    γ * (U * (1 + S * (S * S) / 2 ^ 256) + S * η) / 2 ^ R.lm)) +
  -- collisions
  5 * (S * S) / 2 ^ 321

omit [KeyLength] [Coding] in
theorem innerBound_eq_innerTerms (U S T h : ℕ) : innerBound R C p G Φa Φb W W' U S T h =
    innerTerms R G (2 ^ C.s - R.chainLength * 2 ^ 13) (2 ^ C.u) W W' (p.lossForKey Φa)
      (p.lossForCiphertext Φb) (p.lossForGuess Φb) p.factorForGuess p.excessForGuess
      (16385 / 16384 * (R.chainLength : ℚ)⁻¹) (C.worstFailure U + U / 2 ^ 384) U S T h := by
  unfold innerBound innerTerms boundOnHits hitSources blindGuess costOfTrial triesPerQuery
  ring

/-- What becomes of a bound `b` for the inner game when the shared key is the final hash. -/
def withFinalHash (b : ℕ → ℕ → ℕ → ℕ → ℚ) (U S T h e : ℕ) : ℚ :=
  b U S (T + S * (e + h) + 4) h + (S * S + (T + 4 : ℕ) / h * (1 + S * (S * S) / 2 ^ 256)) / 2 ^ 320

/-- The closed form: the total cost times slightly less than the advantage for each step, plus the
collisions. -/
def collectedBound (R : Parameters) (C : Constants) (p : Weights) (W W' U S T h e : ℕ) : ℚ :=
  if S ≤ 2 ^ 64 then
    C.totalCost U S T h e * (1048576 / 1048577 * R.advantagePerStep C p W W' U U S h) +
      7 * (S * S) / 2 ^ 321
  else 1

omit [KeyLength] [Coding] in
private theorem perStep_nonneg {U S h : ℕ} (chain : 0 < R.chainLength) (query : 0 < h) :
    0 ≤ R.advantagePerStep C p W W' U U S h :=
  le_trans (by positivity) (lt_advantagePerStep chain query).le

/-- **The sum of all terms** is at most the closed form. -/
theorem secure_with_collectedBound (secure : SecureWithHash R (withFinalHash (innerBound R C p G Φa Φb W W')))
    (sizes : SizesFit R) (costs : CostsFit R C G Φa Φb) :
    SecureWithHash R (collectedBound R C p W W') := by
  have overhead := costs.overhead
  have numbers := costs.losses
  have guessesPerQuery := costs.tries.trans one_le_two
  have chain := sizes.chain_pos
  refine secure.weaken fun U S T h e price => ?_
  have query : 0 < h := by omega
  rw [collectedBound, withFinalHash, innerBound_eq_innerTerms, innerTerms]
  split_ifs with few
  case neg => exact .inl le_rfl
  -- The solver's cost `X`, the hash queries `t` of the inner attacker, and those of the given one.
  generalize hX : T + S * (e + h) + 4 + G + 4 + S * (2 ^ C.s - R.chainLength * 2 ^ 13) + U * 2 ^ C.u = X
  have total : (X : ℚ) ≤ C.totalCost U S T h e := by
    have := Nat.mul_le_mul_left S (Nat.sub_le (2 ^ C.s) (R.chainLength * 2 ^ 13))
    exact Nat.cast_le.2 (by simp only [Nat.mul_add] at hX ⊢; omega)
  have queries : ((T + S * (e + h) + 4 : ℕ) / h : ℚ) ≤ X / h := by gcongr; omega
  have own : ((T + 4 : ℕ) / h : ℚ) ≤ (T + S * (e + h) + 4 : ℕ) / h := by gcongr; omega
  have own_nonneg : 0 ≤ ((T + 4 : ℕ) / h : ℚ) := by positivity
  generalize ((T + S * (e + h) + 4 : ℕ) / h : ℚ) = t, ((T + 4 : ℕ) / h : ℚ) = t' at *
  have rounded := mul_le_mul_of_nonneg_right total
    (perStep_nonneg (C := C) (p := p) (W := W) (W' := W') (U := U) (S := S) chain query)
  by_cases small : X * (S * Φb * (W' : ℚ)⁻¹) ≤ 1
  · have main := terms_le_advantagePerStep (p := p) (Wa := W) (U := U) (V := U) numbers X.cast_nonneg
      (own_nonneg.trans own) (queries.trans_eq (div_eq_mul_inv _ _)) few small
    -- Keys that never pass the overlap test fit under the term for guessing a key seed.
    have rejected : t * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) * U ≤ X * 2 * U := by
      have : t ≤ X := queries.trans (div_le_self X.cast_nonneg (mod_cast query))
      gcongr
    have salts := mul_le_mul_of_nonneg_left (cast_cube_le few) own_nonneg
    have seeds : (0 : ℚ) ≤ X * U := by positivity
    exact .inr (by linarith only [main, rounded, rejected, salts, seeds, own, own_nonneg])
  · have large := Scheme.one_le_mul_advantagePerStep (p := p) (Wa := W) (U := U) (V := U) costs.ciphertextLoss
      X.cast_nonneg chain query small
    exact .inl (by linarith only [large, rounded, mul_self_nonneg (S : ℚ)])

/-- **The general bound.** For up to 2^64 ciphertexts, the advantage is at most the total cost times the
advantage for each step, plus S²/2^318. So it is at most `y`, if each value of `y` is at least this or at
least 1. -/
theorem secure_of_collectedBound (secure : SecureWithHash R (collectedBound R C p W W')) (chain : 0 < R.chainLength)
    {y : (U S T h e : ℕ) → ℚ}
    (larger : ∀ U S T h e, 2 ^ 14 ≤ h → 1 ≤ y U S T h e ∨ S ≤ 2 ^ 64 ∧
      C.totalCost U S T h e * R.advantagePerStep C p W W' U U S h + S * S / 2 ^ 318 ≤ y U S T h e) :
    R.Secure y := by
  refine secure.weaken fun U S T h e price => (larger U S T h e price).imp_right ?_
  rintro ⟨few, le⟩
  have : 0 ≤ C.totalCost U S T h e * R.advantagePerStep C p W W' U U S h :=
    mul_nonneg (Nat.cast_nonneg _) (perStep_nonneg chain (by omega))
  rw [collectedBound, ite_eq_left few]
  linarith [mul_self_nonneg (S : ℚ)]

/-- **The comparison with key search.** Suppose that the bound holds for an assumed cost of `W` for each
of `u` keys and `W'` for each of `s` ciphertexts. It is enough that at the largest numbers `u₀` and `s₀`,
the advantage for each step is below `1 / 2 ^ level` by 2^-328. -/
theorem secure_below_keySearch {u₀ s₀ : ℕ} (secure : SecureWithHash R (collectedBound R C p (u * W) (s * W')))
    (chain : 0 < R.chainLength) (keys : 0 < u ∧ u ≤ u₀) (ciphertexts : 0 < s ∧ s ≤ s₀)
    (few : s₀ ≤ 2 ^ 20)
    (numbers : (C.f'' ≤ C.f' ∧ C.f' ≤ C.f) ∧ 30 ≤ C.s ∧
      R.advantagePerStep C p (u₀ * W) (s₀ * W') u₀ u₀ s₀ (2 ^ 14) + 1 / 2 ^ 328 ≤ 1 / 2 ^ level) :
    R.Secure fun U S T h e => if U ≤ u ∧ S ≤ s then C.totalCost U S T h e / 2 ^ level else 1 := by
  obtain ⟨ordered, perCiphertext, below⟩ := numbers
  refine secure_of_collectedBound secure chain fun U S T h e price => ?_
  split_ifs with inside
  case neg => exact .inl le_rfl
  have cost : (0 : ℚ) ≤ C.totalCost U S T h e := Nat.cast_nonneg _
  have worst : R.advantagePerStep C p (u * W) (s * W') U U S h ≤
      R.advantagePerStep C p (u₀ * W) (s₀ * W') u₀ u₀ s₀ (2 ^ 14) :=
    advantagePerStep_le_of_le (count_div_cost_le inside.1 keys.1 (by omega)) (count_div_cost_le inside.2 ciphertexts.1 (by omega)) ordered
      (by omega) (by decide) price
  -- The overhead for each ciphertext pays for the collisions.
  have collisions : (S * S * 2 ^ 10 : ℚ) ≤ C.totalCost U S T h e := by
    have := Nat.pow_le_pow_right two_pos perCiphertext
    have := Nat.mul_le_mul_left S (show S * 2 ^ 10 ≤ 2 ^ C.s + e + h by omega)
    unfold Constants.totalCost
    exact_mod_cast (mul_assoc S S _).trans_le (this.trans ((Nat.le_add_left ..).trans le_self_add))
  refine .inr ⟨by omega, ?_⟩
  linear_combination C.totalCost U S T h e * (worst + below) + collisions / 2 ^ 328

end ShannonKEM.Scheme.Cca
