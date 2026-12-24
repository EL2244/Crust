import ThreeXors.Background.Arithmetic.SixthPowerBelowExponential
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # Polynomial and subexponential hardness

Corollaries 15.5 and 16.7. The reductions of Sections 15 and 16.1 work at fixed lengths, and their circuits are
polynomial in the key length and the size of the adversary. So they preserve hardness against polynomial size, and turn
hardness against r-subexponential size into the same for a larger r. Here the reductions are hypotheses, which
`GeneratorAndHintProblem` supplies.

A balanced one-way predicate thus gives a local generator and a hard hint problem
(`generator_and_hint_of_pseudorandom`), and so does any pseudorandom predicate. Whatever follows from these two objects
follows from either assumption (`fromBalanced_of_fromLocalGenerator`).

A class of sizes is a relation L, where `L u j` allows the size 2^j for keys of 2^u bits. An assumption T is a property
of such a class. Most statements have two halves, the polynomial case and then the subexponential one. -/

namespace AnyPredicate
open Pke Filter
open ThreeXors (polynomialSize subexponentialSize InBothCases IsBalanced GoldreichOneWay)
open ThreeXors (HintSolved HintHardPolynomially HintHardSubexponentially)

/-! ## Reductions with a polynomial loss -/

/-- For large keys, a size in the class L', multiplied by the loss 2^(C u), is in the class L, both for that key length
and for every greater one. -/
def AbsorbsPolynomialLoss (C : ℕ) (L L' : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L' u j → ∀ u' ≥ u, L u' (j + C * u)

/-- The assumption T against polynomial size gives T' against polynomial size, and T against s-subexponential size gives
T' against 2s-subexponential size. -/
def ImpliesInBothCases (T T' : (ℕ → ℕ → Prop) → Prop) : Prop :=
  ((∀ j, T (polynomialSize j)) → ∀ j, T' (polynomialSize j)) ∧
    ∀ s, 0 < s → T (subexponentialSize s) → T' (subexponentialSize (2 * s))

/-- For large keys, a 2s-subexponential size 2^j, multiplied by the polynomial loss 2^(C u) of a reduction, is an
s-subexponential size. -/
theorem subexponential_absorbs_polynomial (C s : ℕ) (hs : 0 < s) :
    ∃ N, ∀ u ≥ N, ∀ j, j ≤ 2 ^ (u / (2 * s)) → j + C * u ≤ 2 ^ (u / s) := by
  obtain ⟨N, dominates⟩ := LongLabels.grow 1 C s hs
  refine ⟨N, fun u large j allowed => le_trans ?_ (dominates u large)⟩
  rw [Nat.div_div_eq_div_mul, mul_comm s]
  omega

/-- A reduction with a polynomial loss serves both cases. -/
theorem impliesInBothCases_of_polynomial_loss {T T' : (ℕ → ℕ → Prop) → Prop} (C : ℕ)
    (reduction : ∀ L L', AbsorbsPolynomialLoss C L L' → T L → T' L') : ImpliesInBothCases T T' := by
  refine ⟨fun hard a => ?polynomial, fun s hs hard => ?subexponential⟩
  case polynomial =>
    refine reduction _ _ ⟨0, fun u _ j (allowed : j ≤ a * u) u' longer => ?_⟩ (hard (a + C))
    calc j + C * u ≤ a * u + C * u := by gcongr
      _ ≤ (a + C) * u' := by rw [add_mul]; gcongr
  case subexponential =>
    obtain ⟨N, absorbs⟩ := subexponential_absorbs_polynomial C s hs
    refine reduction _ _ ⟨N, fun u large j allowed u' longer => ?_⟩ hard
    calc j + C * u ≤ 2 ^ (u / s) := absorbs u large j allowed
      _ ≤ 2 ^ (u' / s) := Nat.pow_le_pow_right two_pos (Nat.div_le_div_right longer)

/-! ## One-wayness and pseudorandomness (Corollary 15.5) -/

section
variable {k k' d d' : ℕ}

/-- Corollary 15.5(a), from Theorem 15.3. If a balanced predicate is one-way, then one larger predicate is pseudorandom
with every constant advantage, with 4d in place of d and a polynomial loss. -/
theorem pseudorandom_with_polynomial_loss (reduction : OneWayGivesPseudorandomSums) (sums : SumsAreOutputs)
    (hd : 0 < d) {P : V k → F2} (balanced : BalancedPredicate P) :
    ∃ (P' : V (60 * d * k) → F2) (C : ℕ), ∀ e, 0 < e → ∀ L L', AbsorbsPolynomialLoss C L L' →
      OneWayAtStretch P d L → PseudorandomAtStretch P' (4 * d) e L' := by
  obtain ⟨C, reduction⟩ := reduction
  obtain ⟨P', onePredicate⟩ := sums k (60 * d) P
  refine ⟨P', C, fun e he L L' ⟨N₁, absorbs⟩ ⟨N₂, oneWay⟩ => ?_⟩
  obtain ⟨N₃, reduction⟩ := reduction k d e hd he
  refine ⟨N₁ + N₂ + N₃, fun u large j allowed => onePredicate _ _ _ _ (reduction u (by omega) P j balanced ?_)⟩
  -- One-wayness is used for a key that is longer by a constant factor.
  exact oneWay (u + (e + 5)) (by omega) _ (absorbs u (by omega) j allowed _ (by omega))

/-- Testing a key, with τ = 2u, multiplies the size 2^j of an inverter by at most a polynomial. -/
theorem size_with_key_test_le (c j : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    2 ^ j + 2 ^ (c * (2 * u) + c) ≤ 2 ^ (j + (3 * c + 1) * u) :=
  calc 2 ^ j + 2 ^ (c * (2 * u) + c)
      ≤ 2 ^ (j + 3 * c * u) + 2 ^ (j + 3 * c * u) := by gcongr 2 ^ ?_ + 2 ^ ?_ <;> nlinarith
    _ = 2 ^ (j + 3 * c * u + 1) := by ring
    _ ≤ 2 ^ (j + (3 * c + 1) * u) := Nat.pow_le_pow_right two_pos (by linarith)

/-- Corollary 15.5(b), from Lemma 15.4(c). A predicate that is pseudorandom with advantage 1/4 is one-way at the same
stretch, with a polynomial loss. -/
theorem one_way_with_polynomial_loss (test : OneWayOfPseudorandom) (hd : 0 < d) (P : V k → F2) :
    ∃ C, ∀ L L', AbsorbsPolynomialLoss C L L' → PseudorandomAtStretch P d 4 L → OneWayAtStretch P d L' := by
  obtain ⟨c, test⟩ := test
  refine ⟨3 * c + 1, fun L L' ⟨N₁, absorbs⟩ ⟨N₂, pseudorandom⟩ => ⟨N₁ + N₂ + k + d, fun u large j allowed => ?_⟩⟩
  have fewOutputs : 2 ^ (u + u / d) ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right two_pos (by linarith [Nat.div_le_self u d])
  have stretches : 2 ^ u + 2 ≤ 2 ^ (u + u / d) :=
    calc 2 ^ u + 2 ≤ 2 ^ u + 2 ^ u := by gcongr; exact Nat.le_self_pow (by omega) 2
      _ = 2 ^ (u + 1) := by ring
      _ ≤ 2 ^ (u + u / d) := Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (Nat.div_pos (by omega) hd) u)
  refine test u k _ _ (2 * u) P (by omega) (by omega) fewOutputs stretches ?_
  exact Pseudorandom.mono (pseudorandom u (by omega) _ (absorbs u (by omega) j allowed u le_rfl))
    (size_with_key_test_le c j (by omega)) (by norm_num)

/-! ## The hint problem (Corollary 16.7) -/

/-- Theorem 16.1 for a class of sizes L. For large y, the hint problem with 2^y hidden bits is hard at size 2^κ if L
allows the size 2^(32 (κ + y)) for all keys of 2^⌊y/F⌋ bits and more. -/
theorem hint_hard_for_large_lengths (fixed : HintHardAtFixedSizes) (hd : 0 < d) (hd' : 0 < d')
    (P : V k → F2) (P' : V k' → F2) :
    ∃ F, 0 < F ∧ ∀ L, OneWayAtStretch P d L → PseudorandomAtStretch P' d' 4 L →
      ∀ᶠ y in atTop, ∀ κ, 32 * (κ + y) ≤ 2 ^ (y / F) → (∀ u ≥ y / F, L u (32 * (κ + y))) →
        ¬HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ) := by
  obtain ⟨F, z₀, hF, fixed⟩ := fixed k k' d d' hd hd'
  refine ⟨F, hF, fun L ⟨N₁, oneWay⟩ ⟨N₂, pseudorandom⟩ => ?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop hF.ne').eventually_ge_atTop (z₀ + N₁ + N₂)] with y large κ small allowed
  refine fixed P P' (y / F) y κ (by omega) (Nat.mul_div_le y F) small fun u hu => ?_
  exact ⟨oneWay u (by omega) _ (allowed u hu),
    Pseudorandom.mono (pseudorandom u (by omega) _ (allowed u hu)) le_rfl (by norm_num)⟩

/-- If an assumption T makes P one-way and P' pseudorandom with advantage 1/4, then it makes the hint problem hard. In
both cases, z = ⌊y/F⌋ has y ≤ 2Fz, and the exponent 32 (κ + y) is bounded in terms of z. -/
theorem hint_hard_in_both_cases (fixed : HintHardAtFixedSizes) (hd : 0 < d) (hd' : 0 < d')
    (P : V k → F2) (P' : V k' → F2) {T : (ℕ → ℕ → Prop) → Prop}
    (oneWay : ImpliesInBothCases T (OneWayAtStretch P d))
    (pseudorandom : ImpliesInBothCases T (PseudorandomAtStretch P' d' 4)) :
    InBothCases HintHardPolynomially (∃ r, 0 < r ∧ HintHardSubexponentially r) T := by
  obtain ⟨F, hF, hard⟩ := hint_hard_for_large_lengths fixed hd hd' P P'
  have z_large := Nat.tendsto_div_const_atTop hF.ne'
  refine ⟨fun assumed j => eventually_atTop.1 ?polynomial,
    fun s hs assumed => ⟨F * (2 * s) * 2, by positivity, eventually_atTop.1 ?subexponential⟩⟩
  case polynomial =>
    -- For κ = jy, the exponent is at most a constant a times z.
    obtain ⟨a, ha⟩ : ∃ a, a = 64 * (j + 1) * F := ⟨_, rfl⟩
    have linear : ∀ᶠ z : ℕ in atTop, a * z ≤ 2 ^ z := by growth
    filter_upwards [hard _ (oneWay.1 assumed a) (pseudorandom.1 assumed a), z_large.eventually linear,
      eventually_ge_atTop F] with y hard linear large
    have y_le := LongLabels.div_hi hF large
    have exponent : 32 * (j * y + y) ≤ a * (y / F) :=
      calc 32 * (j * y + y) ≤ 32 * (j * (2 * F * (y / F)) + 2 * F * (y / F)) := by gcongr
        _ = a * (y / F) := by rw [ha]; ring
    exact hard _ (exponent.trans linear) fun u longer => exponent.trans (Nat.mul_le_mul_left a longer)
  case subexponential =>
    -- Here κ is about the square root of 2^⌊z/(2s)⌋, which therefore bounds the exponent.
    have dominates := eventually_atTop.2 (LongLabels.grow 32 (2 * F) (2 * s) (by omega))
    filter_upwards [hard _ (oneWay.2 s hs assumed) (pseudorandom.2 s hs assumed), z_large.eventually dominates,
      eventually_ge_atTop F] with y hard dominates large
    have y_le := LongLabels.div_hi hF large
    have exponent : 32 * (2 ^ (y / (F * (2 * s) * 2)) + y) ≤ 2 ^ (y / F / (2 * s)) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      omega
    exact hard _ (exponent.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)))
      fun u longer => exponent.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right longer))

end

/-! ## The two assumptions, in the working definitions -/

/-- Corollaries 15.5(a) and 16.7 for a balanced predicate P that is one-way at stretch 1 + 1/d. Some predicate on 60dk
bits is pseudorandom at stretch 1 + 1/(4d) with advantage 1/e, and the hint problem is hard. -/
def OneWayGivesPseudorandomAndHint : Prop :=
  ∀ k d e (P : ThreeXors.Bits (Fin k) → Fin 2), 0 < d → 0 < e → IsBalanced P →
    ∃ P' : ThreeXors.Bits (Fin (60 * d * k)) → Fin 2,
      ((∀ j, GoldreichOneWay P d (polynomialSize j)) →
        (∀ j, GoldreichPseudorandom P' (4 * d) e (polynomialSize j)) ∧ HintHardPolynomially) ∧
      ∀ s, 0 < s → GoldreichOneWay P d (subexponentialSize s) →
        GoldreichPseudorandom P' (4 * d) e (subexponentialSize (2 * s)) ∧ ∃ r, 0 < r ∧ HintHardSubexponentially r

/-- Corollary 16.7 for any predicate that is pseudorandom at stretch 1 + 1/d with advantage 1/4: the hint problem is
hard. -/
def PseudorandomGivesHint : Prop :=
  ∀ k d (P : ThreeXors.Bits (Fin k) → Fin 2), 0 < d →
    ((∀ j, GoldreichPseudorandom P d 4 (polynomialSize j)) → HintHardPolynomially) ∧
    ∀ s, 0 < s → GoldreichPseudorandom P d 4 (subexponentialSize s) → ∃ r, 0 < r ∧ HintHardSubexponentially r

/-- With no loss, L' is eventually contained in L. So a property Q of all allowed sizes passes from L to L'. -/
theorem AbsorbsPolynomialLoss.restrict {L L' Q : ℕ → ℕ → Prop} :
    AbsorbsPolynomialLoss 0 L L' → (∃ N, ∀ u ≥ N, ∀ j, L u j → Q u j) → ∃ N, ∀ u ≥ N, ∀ j, L' u j → Q u j
  | ⟨N₁, absorbs⟩, ⟨N₂, holds⟩ => ⟨N₁ + N₂, fun u large j allowed =>
    holds u (by omega) j (by simpa using absorbs u (by omega) j allowed u le_rfl)⟩

/-- One-wayness of P makes a larger predicate pseudorandom, both with advantage 1/e and with advantage 1/4. The latter,
together with the one-wayness of P, makes the hint problem hard. -/
theorem pseudorandom_and_hint_of_reductions
    (reduction : OneWayGivesPseudorandomSums) (sums : SumsAreOutputs) (fixed : HintHardAtFixedSizes)
    (fromStrings : OneWayOnTuples) (toStrings : PseudorandomOnStrings) (meanZero : MeanSignZeroOfBalanced) :
    OneWayGivesPseudorandomAndHint := fun k d e P hd he balanced => by
  obtain ⟨P', C, reduction⟩ := pseudorandom_with_polynomial_loss reduction sums hd (meanZero k P balanced)
  have pseudorandom : ImpliesInBothCases (GoldreichOneWay P d) (GoldreichPseudorandom P' (4 * d) e) :=
    impliesInBothCases_of_polynomial_loss C fun L L' absorbs oneWay =>
      toStrings _ _ e P' L' (reduction e he L L' absorbs (fromStrings k d P L oneWay))
  have hint := hint_hard_in_both_cases fixed hd (by omega : 0 < 4 * d) P P' (T := GoldreichOneWay P d)
    (impliesInBothCases_of_polynomial_loss 0 fun L _ absorbs oneWay => absorbs.restrict (fromStrings k d P L oneWay))
    (impliesInBothCases_of_polynomial_loss C fun L L' absorbs oneWay =>
      reduction 4 four_pos L L' absorbs (fromStrings k d P L oneWay))
  exact ⟨P', fun oneWay => ⟨pseudorandom.1 oneWay, hint.1 oneWay⟩,
    fun s hs oneWay => ⟨pseudorandom.2 s hs oneWay, hint.2 s hs oneWay⟩⟩

/-- A pseudorandom predicate is also one-way, so it can play both parts in Theorem 16.1. -/
theorem hint_of_reductions (test : OneWayOfPseudorandom) (fixed : HintHardAtFixedSizes)
    (fromStrings : PseudorandomOnTuples) : PseudorandomGivesHint := fun k d P hd => by
  obtain ⟨C, reduction⟩ := one_way_with_polynomial_loss test hd P
  exact hint_hard_in_both_cases fixed hd hd P P (T := GoldreichPseudorandom P d 4)
    (impliesInBothCases_of_polynomial_loss C fun L L' absorbs pseudorandom =>
      reduction L L' absorbs (fromStrings k d 4 P L pseudorandom))
    (impliesInBothCases_of_polynomial_loss 0 fun L _ absorbs pseudorandom =>
      absorbs.restrict (fromStrings k d 4 P L pseudorandom))

/-! ## Both give a local generator and a hard hint problem -/

/-- Pseudorandomness with advantage 1/e implies pseudorandomness with any larger advantage 1/e'. -/
theorem goldreichPseudorandom_mono {k d e e' : ℕ} {P : ThreeXors.Bits (Fin k) → Fin 2} {L : ℕ → ℕ → Prop}
    (pos : 0 < e') (le : e' ≤ e) : GoldreichPseudorandom P d e L → GoldreichPseudorandom P d e' L := by
  refine fun ⟨N, pseudorandom⟩ => ⟨N, fun u large j allowed D small => ?_⟩
  have weaker : (1 : ℚ) / e ≤ 1 / e' := by gcongr
  obtain ⟨above, below⟩ := pseudorandom u large j allowed D small
  exact ⟨above.trans weaker, below.trans weaker⟩

/-- Goldreich's function with the larger, pseudorandom predicate is the local generator. -/
theorem generator_and_hint_of_pseudorandom (gives : OneWayGivesPseudorandomAndHint)
    (isGenerator : GoldreichIsLocalGenerator) : OneWayGivesGenerator := fun k d e P hd he balanced => by
  obtain ⟨P', polynomial, subexponential⟩ := gives k d e P hd he balanced
  refine ⟨fun oneWay => ?_, fun s hs oneWay => ?_⟩
  · obtain ⟨pseudorandom, hint⟩ := polynomial oneWay
    exact ⟨fun j => isGenerator _ _ e P' _ (pseudorandom j), hint⟩
  · obtain ⟨pseudorandom, r, hr, hint⟩ := subexponential s hs oneWay
    exact ⟨2 * s, r, by omega, hr, isGenerator _ _ e P' _ pseudorandom, hint⟩

/-- How Theorems 11.1, 11.2 and 11.3(b) follow from Theorem 11.3(a). Suppose that a local generator and a hard hint
problem give the conclusion A in the polynomial case and X in the subexponential case. Then so does a balanced one-way
predicate, and so does any predicate that is pseudorandom with a small enough constant advantage. -/
theorem fromBalanced_of_fromLocalGenerator
    (fromOneWay : OneWayGivesGenerator) (givesHint : PseudorandomGivesHint) (isGenerator : GoldreichIsLocalGenerator)
    {A X : Prop} (general : Schemes.FromLocalGenerator A X) : FromBalanced A X := by
  refine ⟨fun k d P hd balanced => ?oneWay, fun k d hd => ?pseudorandom⟩
  case oneWay =>
    obtain ⟨e, he, general⟩ := general (60 * d * k) (4 * d) (by omega)
    obtain ⟨polynomial, subexponential⟩ := fromOneWay k d e P hd he balanced
    refine ⟨fun oneWay => ?_, fun s hs oneWay => ?_⟩
    · obtain ⟨generator, hint⟩ := polynomial oneWay
      exact (general 6).1 generator hint
    · obtain ⟨s', r, hs', hr, generator, hint⟩ := subexponential s hs oneWay
      exact (general 6).2 s' r hs' hr generator hint
  case pseudorandom =>
    obtain ⟨e, he, general⟩ := general k d hd
    -- The generator needs the advantage 1/e, and the hint problem needs 1/4.
    refine ⟨e + 4, by omega, fun P => ?_⟩
    have generator {L} (assumed : GoldreichPseudorandom P d (e + 4) L) : Local.LocalGenerator k d 6 e L :=
      isGenerator k d e P L (goldreichPseudorandom_mono he (by omega) assumed)
    have quarter {L} (assumed : GoldreichPseudorandom P d (e + 4) L) : GoldreichPseudorandom P d 4 L :=
      goldreichPseudorandom_mono four_pos (by omega) assumed
    obtain ⟨polynomial, subexponential⟩ := givesHint k d P hd
    refine ⟨fun assumed => ?_, fun s hs assumed => ?_⟩
    · exact (general 6).1 (fun j => generator (assumed j)) (polynomial fun j => quarter (assumed j))
    · obtain ⟨r, hr, hint⟩ := subexponential s hs (quarter assumed)
      exact (general 6).2 s r hs hr (generator assumed) hint

/-! The project `block-ciphers` uses this short name. -/

alias en_sub := subexponential_absorbs_polynomial

end AnyPredicate
