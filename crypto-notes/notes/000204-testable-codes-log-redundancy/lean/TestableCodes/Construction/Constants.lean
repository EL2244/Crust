import TestableCodes.Construction
import TestableCodes.Heavy.RandomHash
import TestableCodes.TannerCode.Partition

/-!
# The choice of the constants (Sections 4.2 and 7.2)

We arrive at the constant `C` through three exponentials. The degree `K` is exponential in a polynomial in `D`, the
number `e` of bits in a symbol is exponential in a polynomial in `K`, and `C` is a power of `q = 2 ^ e`.
-/

namespace TestableCodes

/-- The conditions of Section 4.2. Here `D` bounds the size of the lists, `γ` is the error allowed, `K` is the degree of
the checks, `r` and `δ` are the parameters of the local codes, and `e` is the number of bits in a symbol. -/
structure Admissible (D : ℕ) (γ : ℝ) (K r : ℕ) (δ : ℝ) (e : ℕ) : Prop where
  D_large : 100 ≤ D
  /-- Events of probability `δ` stay rare after a union bound over the members of a list. -/
  δ_small : D ^ 3 * δ ≤ min γ 1 / 10 ^ 9
  /-- A random hash detects a heavy window (Lemma 5.1). -/
  K_large : leastDegree D ≤ K
  /-- Two different fragments rarely land in the same bucket. -/
  collisions : 1 / 2 ^ K ≤ δ
  /-- The local codes allow as many factors as a minor has (Lemma 5.4). -/
  r_large : (D + 1) * K ≤ r
  prime : e.Prime
  /-- The torus cannot permute the orderings of a list (equation 4.1). -/
  factorial_le : D.factorial ≤ e
  /-- A random hash is usually surjective, since `2 ^ (K - e) ≤ δ`. -/
  two_mul_le : 2 * K ≤ e

/-- The constant `C`. -/
def redundancyFactor (F : Type) [Fintype F] (K : ℕ) : ℕ := Fintype.card F ^ (4 * K + 41)

/-- The value of `ν` for which `n` is within a constant factor of `n₀`. -/
def depth (F : Type) [Fintype F] (n₀ : ℕ) : ℕ := Nat.log (Fintype.card F ^ 8) n₀ + 5

instance (F : Type) [Fintype F] (n₀ : ℕ) : NeZero (depth F n₀) := ⟨Nat.succ_ne_zero _⟩

/-! ## The conditions can be met

We take `δ = 2 ^ -K`, `r = K²` and `L = 4 K`. Lemma 3.6 applies to every `e ≥ 2 ^ (10 r L)`, and Bertrand's postulate
finds a prime that is at most twice as large. -/

/-- The runs of shared digits are long enough: `12 r / 2 ^ L ≤ δ`. -/
private theorem runs_long {K : ℕ} (hK : 12 ≤ K) : 12 * (K * K : ℕ) / (2 : ℝ) ^ (4 * K) ≤ 1 / 2 ^ K := by
  have power : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast K.lt_two_pow_self.le
  have twelve : (12 : ℝ) ≤ 2 ^ K := le_trans (by exact_mod_cast hK) power
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  calc (12 : ℝ) * (K * K) * 2 ^ K ≤ 2 ^ K * (2 ^ K * 2 ^ K) * 2 ^ K := by gcongr
    _ = 1 * 2 ^ (4 * K) := by ring

/-- The logarithm of `C` is at most `2 ^ K ^ 4`. -/
private theorem exponent_le {K e : ℕ} (hK : 400 ≤ K) (upper : e ≤ 2 * 2 ^ (10 * (K * K * (4 * K)))) :
    e * (4 * K + 41) ≤ 2 ^ K ^ 4 := by
  have cube : K ≤ K ^ 3 := Nat.le_self_pow (by omega) K
  have fourth : K ^ 3 * 400 ≤ K ^ 4 := Nat.mul_le_mul_left (K ^ 3) hK
  calc e * (4 * K + 41) ≤ 2 * 2 ^ (10 * (K * K * (4 * K))) * 2 ^ (4 * K + 41) :=
        Nat.mul_le_mul upper Nat.lt_two_pow_self.le
    _ = 2 ^ (40 * K ^ 3 + 4 * K + 42) := by rw [← pow_succ', ← pow_add]; congr 1; ring
    _ ≤ 2 ^ K ^ 4 := Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- **For every large `K` the other constants can be chosen**, with `C` doubly exponential in a polynomial in `K`. -/
theorem exists_admissible {D K : ℕ} {γ : ℝ} (hD : 100 ≤ D) (large : leastDegree D ≤ K)
    (accurate : D ^ 3 * (1 / 2 ^ K) ≤ min γ 1 / 10 ^ 9) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Alphabet F) (r : ℕ) (δ : ℝ) (_ : LocalCodes F r δ),
      Admissible D γ K r δ (bits F) ∧ redundancyFactor F K ≤ 2 ^ 2 ^ K ^ 4 := by
  have hK : 4 * D ≤ K := (four_mul_le_leastDegree D).trans large
  have square : K ≤ K * K := K.le_mul_self
  have cube : K * K ≤ K * K * (4 * K) := Nat.le_mul_of_pos_right _ (by omega)
  -- The number of bits.
  obtain ⟨e, prime, lower, upper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.two_pow_pos (10 * (K * K * (4 * K)))).ne'
  have exceeds : 10 * (K * K * (4 * K)) < e := Nat.lt_two_pow_self.trans lower
  have factorial : D.factorial ≤ e := calc
    D.factorial ≤ K.factorial := Nat.factorial_le (by omega)
    _ ≤ (2 ^ K) ^ K := (Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left K.lt_two_pow_self.le K)
    _ = 2 ^ (K * K) := (pow_mul 2 K K).symm
    _ ≤ e := (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans lower.le
  -- The field.
  have : NeZero e := ⟨prime.ne_zero⟩
  have card := GaloisField.fintype_card 2 e prime.ne_zero
  let _ : Alphabet (GaloisField 2 e) := { bits := e, card_eq := card, le_bits := by omega }
  -- The local codes.
  obtain ⟨J, runs⟩ := exists_sharesRuns (by omega) (by omega) lower.le
  have hundred : (100 : ℝ) ≤ 2 ^ K := by exact_mod_cast le_trans (by omega) K.lt_two_pow_self.le
  have Λ : LocalCodes (GaloisField 2 e) (K * K) (1 / 2 ^ K) :=
    { L := 4 * K, J, runs, runs_long := runs_long (by omega), r_pos := by omega, δ_le := by gcongr }
  have admissible : Admissible D γ K (K * K) (1 / 2 ^ K) e :=
    { D_large := hD, δ_small := accurate, K_large := large, collisions := le_rfl, prime, factorial_le := factorial
      r_large := Nat.mul_le_mul_right K (by omega), two_mul_le := by omega }
  refine ⟨GaloisField 2 e, _, _, _, _, _, Λ, admissible, ?_⟩
  rw [redundancyFactor, card, ← pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos (exponent_le (by omega) upper)

/-! ## The constant bounds the redundancy and the gaps between lengths -/

namespace Labels
variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n n₀ K : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ}

private theorem bits_lt_card : bits F < Fintype.card F := Alphabet.card_eq (F := F) ▸ Nat.lt_two_pow_self

/-- The redundancy is at most `C n`. -/
theorem dim_checks_le_mul (Z : Labels Λ ν n) : (Z.checks K).dim ≤ redundancyFactor F K * n := by
  refine Z.dim_checks_le.trans (Nat.mul_le_mul_right n ?_)
  have large := Alphabet.two_pow_le_card F (k := 4) (by omega)
  have few_bits := bits_lt_card (F := F)
  rw [redundancyFactor]
  generalize Fintype.card F = q at large few_bits
  have window : bits F * q ^ 3 < q * q ^ 3 := (Nat.mul_lt_mul_right (Nat.pow_pos (by omega))).2 few_bits
  calc 15 * q ^ 27 * (bits F * q ^ 3 + 1) ^ K ≤ q * q ^ 27 * (q * q ^ 3) ^ K :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left window K)
    _ = q ^ (4 * K + 28) := by ring
    _ ≤ q ^ (4 * K + 41) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The lengths are not far apart: every interval `[n₀, C n₀]` contains one of our values of `n`. -/
theorem mem_Icc (Z : Labels Λ (depth F n₀) n) (pos : 1 ≤ n₀) : n ∈ Finset.Icc n₀ (redundancyFactor F K * n₀) := by
  have rate := Z.rate
  have length := Z.le_length.trans (Nat.mul_le_mul_right _ bits_lt_card.le)
  have one_lt := Fintype.one_lt_card (α := F)
  rw [G.card_eq, depth, pow_mul] at rate length
  rw [redundancyFactor]
  generalize Fintype.card F = q at rate length one_lt
  -- The number `n₀` lies between two consecutive powers of `q ^ 8`, with the exponents `l` and `l + 1`.
  have below := Nat.pow_log_le_self (q ^ 8) (by omega : n₀ ≠ 0)
  have above := Nat.lt_pow_succ_log_self (Nat.one_lt_pow (by omega : 8 ≠ 0) one_lt) n₀
  generalize Nat.log (q ^ 8) n₀ = l at rate length below above
  have lower : q ^ 27 * n₀ ≤ q ^ 27 * n := calc
    _ ≤ q ^ 32 * (q ^ 8) ^ (l + 1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) above.le
    _ = (q ^ 8) ^ (l + 5) := by ring
    _ ≤ _ := rate
  have upper : n ≤ q ^ (4 * K + 41) * n₀ := calc
    _ ≤ q * (q ^ 8) ^ (l + 5) := length
    _ = q ^ 41 * (q ^ 8) ^ l := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) below
  exact Finset.mem_Icc.2 ⟨Nat.le_of_mul_le_mul_left lower (Nat.pow_pos (by omega)), upper⟩

end Labels

end TestableCodes
