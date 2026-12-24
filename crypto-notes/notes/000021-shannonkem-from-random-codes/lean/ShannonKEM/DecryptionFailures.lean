import ShannonKEM.GeneralForm.Theorems
import ShannonKEM.DecryptionFailures.KeyClasses.AverageOverKeys
import ShannonKEM.DecryptionFailures.Decapsulation.FromMessageCode
import ShannonKEM.DecryptionFailures.Decapsulation.WorstOfManyKeys
import ShannonKEM.DecryptionFailures.Decapsulation.KeysAgree
/-!
# Decryption failures

The noise bits are not independent: one error of the sender flips a bit for each vector of the key
that has a one in the matching position. The design confines this dependence to one number for each
component, the weight of its noise, and the proof bounds the whole distribution of that number.

1. `RandomCoding`: every slot has its own uniform mask, so only the weight of the noise matters.
2. `NoiseWeight`: the probability of each weight, for the worst key in a range of *total overlap*,
   the number of pairs of the key's ones that share a position. `Taylor` expands around a key with
   disjoint supports (Lemma 14.6). `Coarse`, which is not in the paper, is a cruder bound for the
   weights that the Taylor certificates leave out.
3. `OneBlock`, `NotCovered`, `NotNearest`: from these probabilities, the four failure events of the
   two Reed-Solomon codes. `OneBlock` is Lemmas 14.7 to 14.10, `NotCovered` is Lemma 14.11, and the
   four events are Lemma 14.12.
4. `KeyClasses`: the ranges cover all keys that pass the overlap test, and most keys are better
   (Lemma 14.5).
5. `Decapsulation`: from the message code to the KEM.

Each name is a folder of `DecryptionFailures/`, and `Steps/` defines the statements that join them.
Steps 2 and 3 end in computations. Their folders prove that a computation which succeeds gives a
valid bound, and `Certificates/` has the kernel run it for each range of each parameter set.
`MainTheorems/` feeds the results to the lemmas of this file.

`failures_are_rare` is for the general form. Theorem 4.1 is derived from the unrounded bounds for the
message code, in `Correctness/Exchange.lean`.
-/
noncomputable section
namespace ShannonKEM.DecryptionFailures
open Classical Scheme Slots
set_option exponentiation.threshold 2000
attribute [local irreducible] avg

section
variable {C : MessageCode} {K : OverlapBounds} {k ta tb m : ℕ}

/-! ## One range of total overlap

The hypothesis `noise` is the result of step 2: the list `weights` bounds the probability of each
weight, in units of `1 / 2 ^ s`, for every key whose total overlap is between `lo` and `hi`.

The hypotheses `poly1` and `poly2` are the results of step 3. A `LevelBound` adds up two events: no
test pattern yields the correct polynomial (`NotCoveredBound`), or another polynomial is as close
(`NotNearestBound`). Both are stated for a model of a block with no key in it: the correct codeword
is at a distance that obeys `weights`, and all the others are uniform strings. -/

/-- **Only the weight of the noise matters.** By Shannon's random-coding argument, the real decoder
sees that model. So it fails at most as often as the four events occur. -/
theorem four_failure_events {lo hi s : ℕ} {weights : List (ℕ × ℕ × ℕ)} {δ₁ δ₂ δ : ℚ}
    (fits : C.Fit) (room : tb ≤ k + k)
    (noise : NoiseWeightBound (k + k) C.l ta tb K lo hi s weights)
    (poly1 : LevelBound C.first C.G C.b C.l C.second.h s weights C.n δ₁)
    (poly2 : LevelBound C.second C.G C.b C.l 0 s weights C.n δ₂) (total : δ₁ + δ₂ ≤ δ)
    (e : Fin C.l → OfWeight (Fin k ⊕ Fin k) ta) (in_range : InRange K lo hi fun i => (e i).1)
    (T : ℕ → ℕ → Bit) (μ : Fin m → Bit) :
    (avg fun f : Fin (C.n * C.G) → OfWeight (Fin k ⊕ Fin k) tb => Pr fun g : C.Masks =>
      ¬ C.Decodable (C.read g) T
        (C.received (C.read g) T (fun i => (e i).1) (fun j => (f j).1) μ) μ) ≤ δ :=
  zone fits room ⟨s, weights, δ₁, δ₂, total, noise, poly1, poly2⟩ e in_range T μ

/-! ## Every key -/

/-- The overlap test limits the total overlap. So finitely many ranges, with the upper ends
`hi :: his`, give a bound for *every* key that passes it. -/
theorem every_key {δ : ℚ} {hi : ℕ} {his : List ℕ} (fits : C.Fit)
    (ranges : C.RangeBounds k ta tb K δ 0 (hi :: his)) (room : tb ≤ k + k) :
    C.ClassFailure k ta tb m K δ := by
  intro e passes T μ
  -- The key lies in one of the ranges.
  obtain ⟨_, _, ⟨_, _, _, _, total, noise, poly1, poly2⟩, in_range⟩ :=
    banded e passes his 0 hi ranges (Finset.sum_nonneg fun _ _ => Rat.natCast_nonneg)
  exact four_failure_events fits room noise poly1 poly2 total e in_range T μ

end

variable (X : ParameterSet)

/-- The weights suit the sampler, whose bias then raises no probability by more than a factor of
1 + 2^-28. A draw is rejected with probability `s`, so that 100 draws almost surely suffice. -/
abbrev SamplerFits (s : ℚ) : Prop :=
  (8 ≤ X.ta ∧ 8 ≤ X.tb) ∧ (X.ta ≤ X.k + X.k ∧ X.tb ≤ X.k + X.k) ∧
  (X.code.l * X.ta * (X.k + X.k) * 268435457 ≤ 2 ^ 64 ∧ s ≤ 1 / 21) ∧
  X.code.n * X.code.G * X.tb * (X.k + X.k) * 268435457 ≤ 2 ^ 64

/-- The bounds `δ ≥ δ' ≥ δ''` for the three classes of keys, weighted by the probabilities of the
classes and multiplied by 1 + 2^-28, are below the claimed ones. -/
abbrev ClassesSuffice (δ δ' δ'' ε ε' : ℚ) : Prop :=
  (0 ≤ δ'' ∧ 0 ≤ δ' - δ'' ∧ 0 ≤ δ - δ') ∧
  268435457 / 268435456 *
    (δ'' + (δ' - δ'') * (135 / 128 * ε') + (δ - δ') * (135 / 128 * ε) + 1 / 2 ^ 384) ≤ X.meanFailure ∧
  268435457 / 268435456 * δ ≤ X.everyKeyFailure ∧
  268435457 / 268435456 * δ' ≤ X.usualFailure ∧
  135 / 128 * ε + 1 / 2 ^ 384 ≤ X.unusualKeys

/-- **The theorem on decryption failures, for the message code.** The bound for every key is that of
the class of the overlap test, times the bias of the sampler. Two narrower classes give the better
bounds for typical keys: a draw passes the overlap test and yet lies outside them with probability
at most `ε` and `ε'`. -/
theorem messages_are_decodable {K' K'' : OverlapBounds} {δ δ' δ'' ε ε' s : ℚ}
    (passing : X.code.ClassFailure X.k X.ta X.tb X.m X.overlap δ)
    (middle : X.code.ClassFailure X.k X.ta X.tb X.m K' δ')
    (inner : X.code.ClassFailure X.k X.ta X.tb X.m K'' δ'')
    (outside_middle : ClassBound (X.k + X.k) X.code.l X.ta K' ε)
    (outside_inner : ClassBound (X.k + X.k) X.code.l X.ta K'' ε')
    (rejected : RejectionBound (X.k + X.k) X.code.l X.ta X.overlap s)
    (sampler : SamplerFits X s) (numbers : ClassesSuffice X δ δ' δ'' ε ε') :
    X.MessagesAreDecodable :=
  errs8 passing middle inner outside_middle outside_inner rejected sampler.1
    ⟨sampler.2.1, sampler.2.2.1, sampler.2.2.2, numbers⟩

/-! ## From the message code to the KEM -/

variable {X}

/-- The map `strip` removes the matrix, and leaves the codewords of the selected slots plus the noise
bits. So an admissible decoder misses the message only if it is not decodable. -/
theorem decoder_finds_message [C : Coding] {s : ℚ} (admissible : X.Admits C)
    (decodable : X.MessagesAreDecodable) (sampler : SamplerFits X s) (masks : X.code.l ≤ 128) :
    X.scheme.MissBounds X.meanFailure X.everyKeyFailure X.usualFailure X.unusualKeys :=
  misses ⟨masks, sampler.1⟩ admissible decodable

variable (X) in
/-- The overlap test rejects less than 1% of the draws, and the bounds for single keys give the
bounds `C.worstFailure` for the worst of many. -/
abbrev WorstKeysFit (C : Constants) (s : ℚ) : Prop :=
  (0 ≤ X.everyKeyFailure ∧ 0 ≤ X.usualFailure) ∧
  (0 ≤ s ∧ 268435457 / 268435456 ≤ (101 / 100 : ℚ) ∧
    268435457 / 268435456 + 268435457 / 268435456 * s * (101 / 100) ≤ 101 / 100) ∧
  (0 ≤ X.meanFailure ∧ X.meanFailure ≤ 1 / 2 ^ C.f) ∧
  (0 ≤ X.unusualKeys * X.everyKeyFailure ∧
    X.usualFailure + 2 ^ 32 * (X.unusualKeys * X.everyKeyFailure) ≤ 1 / 2 ^ C.f') ∧
  X.everyKeyFailure ≤ 1 / 2 ^ C.f''

/-- **Real keys**: all that the security proof needs of this section. Even the worst of `U` keys
rarely fails. And an event is at most 1% more likely for tested keys, and barely more likely for the
sender's sampled vectors, than for uniform vectors of the same weights. -/
theorem real_keys [Coding] {C : Constants} {s : ℚ}
    (found : X.scheme.MissBounds X.meanFailure X.everyKeyFailure X.usualFailure X.unusualKeys)
    (rejected : RejectionBound (X.k + X.k) X.code.l X.ta X.overlap s)
    (sampler : SamplerFits X s) (numbers : WorstKeysFit X C s) :
    X.scheme.EveryKeyFailure X.everyKeyFailure ∧
    FailuresAndSampling X.scheme (fun U => C.worstFailure U + U / 2 ^ 384)
      (101 / 100) (1 + 1 / 2 ^ 100) :=
  have h := ready (c := 101 / 100) found rejected
    ⟨⟨numbers.1, ⟨sampler.1.1, sampler.2.1.1⟩, sampler.1.2⟩, sampler.2.1.2, sampler.2.2⟩ numbers.2.1
  ⟨h.1, h.2.steps numbers.2.2⟩

variable (X) in
/-- The indices fit into the hash inputs, and two messages almost never share a tag. -/
abbrev DecapsulationFits : Prop :=
  (SizesFit X.scheme ∧ ((2 : ℚ) ^ 768)⁻¹ * 2 ^ X.scheme.lm ≤ 1 / 2 ^ 448) ∧ X.code.l ≤ 128

/-- **The theorem on decryption failures, for the KEM.** -/
theorem failures_are_rare {s : ℚ} (decodable : X.MessagesAreDecodable)
    (rejected : RejectionBound (X.k + X.k) X.code.l X.ta X.overlap s) (sampler : SamplerFits X s)
    (worst : WorstKeysFit X X.constants s) (sizes : DecapsulationFits X) : X.FailuresAreRare := by
  intro _ _ admissible
  have found := decoder_finds_message admissible decodable sampler sizes.2
  obtain ⟨every, worst_of_many, _⟩ := real_keys found rejected sampler worst
  -- The hash function makes the key, the masks and the coins uniform and independent.
  obtain ⟨_, bound, mean⟩ := Parameters.MissBounds.mean found
  have keys_agree := Scheme.agree bound mean sizes.1
  exact ⟨found, keys_agree, worst_of_many, every⟩

end ShannonKEM.DecryptionFailures
