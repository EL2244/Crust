import DecodingToLWE.Rounding.Lifting
import DecodingToLWE.Rounding.UniformSecret
import DecodingToLWE.Samples.SmallErrors
import DecodingToLWE.Statements

/-! # Learning with rounding (Section 12.1)

The paper's reduction, in three steps. Small errors are turned into rounding modulo a power of two Q (`to_rounding`), the
modulus is raised to a multiple of Q (`lift`), and a change of basis makes the secret uniform (`change_basis`). Their files are
`Intervals`, `Lifting` and `UniformSecret`. -/

namespace DecodingToLWE
open Complexity Cryptography Filter Real
variable {𝒜 : Attackers} {ε : ℝ}

/-- For rounding, this is the hardness that the statements speak of. -/
theorem Attackers.CannotLearn.lwr {q p n m K : ℕ} [NeZero q] [NeZero p]
    (h : 𝒜.CannotLearn (unif (Fin n → ZMod q)) (roundedTo p) K) (hm : m ≤ K) :
    𝒜.Indist (lwrReal q p n m) (lwrUniform q p n m) K (1 / K) := by
  refine (h m hm).congr ?_ ?_
  · simp only [realSample, systemOf_labelled, roundedTo, Law.pi_pure]
    exact Law.bind_comm ..
  · rw [unrelatedSample, systemOf_labelled, show (unif (ZMod q)).bind (roundedTo p) = (unif (ZMod q)).map (roundDown p) from rfl,
      lwrUniform, unif_fun (Fin m) (ZMod q)]
    simp only [Law.pi_map]
    rfl

/-- Errors beyond any bound that tends to infinity are negligible. -/
theorem ForPolynomials.large_errors (hε : 0 < ε) {L : ℕ → ℕ} (grows : Tendsto L atTop atTop) :
    ForPolynomials fun n K => ((n : ℝ) ^ (-ε)) ^ L n ≤ 1 / K := .of_negligible fun c => by
  obtain ⟨l, hl⟩ := exists_nat_gt (c / ε)
  rw [div_lt_iff₀ hε] at hl
  have constant : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε) ≤ 1 ∧ ((n : ℝ) ^ (-ε)) ^ l ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [constant, grows.eventually_ge_atTop l] with n h le
  exact (pow_le_pow_of_le_one (by positivity) h.1 le).trans h.2

/-- **The three steps.** The rounding intervals modulo Q = `2 ^ J` are at least `2 L` long, and `L` tends to infinity. -/
theorem SmallErrorsAreHard.rounding (h : SmallErrorsAreHard 𝒜) (hε : 0 < ε) {L : ℕ → ℕ} (grows : Tendsto L atTop atTop) :
    ForPolynomials fun n K => ∀ (J c q p : ℕ) [NeZero q] [NeZero p], 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → 2 * L n * p ≤ 2 ^ J →
      q = c * 2 ^ J → c = 1 ∨ p ∣ 2 ^ J → Bounds K q n → 𝒜.CannotLearn (unif (Fin n → ZMod q)) (roundedTo p) K := by
  -- The reduction adds one unknown, and a smaller exponent θ pays for that.
  obtain ⟨θ, hθ, between⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨smaller, small⟩ := lt_min_iff.1 between
  have large : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ (1 / 2 - ε) ≤ (n : ℝ) ^ (1 / 2 - θ) ∧ (n : ℝ) ^ (-θ) ≤ 1 / 8 ∧ 2 ≤ n := by growth
  have coprime : ForPolynomials fun n K => (4 / 2 ^ n : ℝ) ≤ 1 / K := .of_negligible fun _ => by growth
  replace grows : Tendsto (fun n => L (n + 1)) atTop atTop := grows.comp (tendsto_add_atTop_nat 1)
  refine ForPolynomials.of_succ ?_
  for_polynomials [(((h.sparse_secret hθ small).pow 50).pow 50).pow 50, coprime.pow 4, .succ (.small_modulus (1 / 2 - ε)),
    (((ForPolynomials.large_errors hθ grows).pow 4).pow 50).pow 50, .of_eventually (large.and (grows.eventually_ge_atTop 1))]
    with n K lwe coprime old inside ⟨⟨room, rare, two⟩, pos⟩ J c q p _ _ hJ long multiple fits new
  have : NeZero c := ⟨left_ne_zero_of_mul (multiple ▸ NeZero.ne q)⟩
  have pQ : p ≤ 2 ^ J := (Nat.le_mul_of_pos_left p (by omega)).trans long
  have pq : p ≤ q := (pQ.trans (Nat.le_mul_of_pos_left _ (NeZero.pos c))).trans multiple.ge
  obtain ⟨χ, tail, hard⟩ := lwe J (hJ.trans room)
  have rounded := hard.to_rounding (old J hJ).2.pow.pow pQ long ((tail 1).trans (by rwa [pow_one])) ((tail _).trans inside)
  have lifted := rounded.lift multiple new.pow ((old J hJ).1.trans (Nat.le_self_pow (by omega) K)) pq fits
  exact lifted.change_basis new (new.len_le pq) two coprime

/-- Below any function that tends to infinity there is one that does so at most logarithmically. -/
theorem exists_slower {g : ℕ → ℕ} (grows : Tendsto g atTop atTop) (hε : 0 < ε) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ ∀ n : ℕ, 0 < n → 2 * L n ≤ g n ∧ 2 ^ (2 * L n) ≤ (n : ℝ) ^ ε := by
  have logarithm : Tendsto (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) ^ ε⌋₊) atTop atTop := by growth
  refine ⟨fun n => min (g n) (Nat.log 2 ⌊(n : ℝ) ^ ε⌋₊) / 2, tendsto_atTop.2 fun b => ?_, fun n pos => ?_⟩
  · filter_upwards [grows.eventually_ge_atTop (2 * b), logarithm.eventually_ge_atTop (2 * b)] with n _ _
    omega
  · have one : 1 ≤ ⌊(n : ℝ) ^ ε⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow (Nat.one_le_cast.2 pos) hε.le)
    dsimp only
    refine ⟨by omega, le_trans ?_ (Nat.floor_le (by positivity))⟩
    exact_mod_cast Nat.pow_le_of_le_log (b := 2) (y := ⌊(n : ℝ) ^ ε⌋₊) (by omega) (by omega)

/-- **Theorem 6.4 (d).** In the first case Q is a little larger than `p`, and in the second it is `q` itself. -/
theorem rounding_is_hard (h : SmallErrorsAreHard 𝒜) : RoundingIsHard 𝒜 := fun ε hε c g unbounded => by
  obtain ⟨L, grows, slow⟩ := exists_slower unbounded (half_pos hε)
  refine ForPolynomials.polynomially ?_
  for_polynomials [h.rounding (half_pos hε) grows, .large_modulus c, .small_modulus (1 / 2 - ε / 2), .pow_le c,
    .of_eventually (eventually_gt_atTop 0)] with n K rounding large small samples pos S δ size advantage q p m _ _ hm cases
  obtain ⟨hg, spare⟩ := slow n pos
  have room {i : ℕ} (hi : (2 ^ i : ℕ) ≤ (n : ℝ) ^ (1 / 2 - ε)) : 2 ^ (2 * L n + i) ≤ (n : ℝ) ^ (1 / 2 - ε / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat] at hi
    rw [show 1 / 2 - ε / 2 = ε / 2 + (1 / 2 - ε) by ring, rpow_add (Nat.cast_pos.2 pos), pow_add]
    exact mul_le_mul spare hi (by positivity) (by positivity)
  suffices hard : 𝒜.CannotLearn (unif (Fin n → ZMod q)) (roundedTo p) K from (hard.lwr (hm.trans samples)).mono size advantage
  obtain ⟨⟨i, rfl⟩, hp, hq, divides⟩ | ⟨⟨J, rfl⟩, hq, ratio⟩ := cases
  · obtain ⟨factor, multiple⟩ := (Nat.mul_dvd_mul_right (pow_dvd_pow 2 hg) _).trans divides
    exact rounding (2 * L n + i) factor q _ (room hp) (by rw [pow_add]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      (by rw [multiple, pow_add, mul_comm]) (.inr (pow_dvd_pow 2 (by omega))) (large q hq)
  · have hJ := (pow_le_pow_right₀ one_le_two (Nat.le_add_left J _)).trans (room hq)
    exact rounding J 1 _ p hJ ((Nat.mul_le_mul_right p hg).trans ratio) (one_mul _).symm (.inl rfl) (small J hJ).2

end DecodingToLWE
