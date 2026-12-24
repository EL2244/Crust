import ShannonKEM.GeneralForm.Theorems
import ShannonKEM.ClassicalSecurity.FinalHash.CollectingTerms
import ShannonKEM.ClassicalSecurity.Corruptions.CollectingTerms
import ShannonKEM.ClassicalSecurity.Corruptions.Simulator
import ShannonKEM.ClassicalSecurity.Corruptions.FromInnerGame
/-!
# Security against classical attackers

Apart from decryption failures and a few unlikely coincidences, an attacker gains an advantage only
by a rare event, a *hit*: she hashes a challenge message together with the value of its chain. If the
syndromes were uniform strings, she could score a hit only by guessing. So by counting her hits one
notices that they are syndromes, and the solver turns that into a decoding algorithm. The loss is small
because rare events are compared on the scale of square roots. The heart of the argument is
`pre_keys_look_uniform`.

The *pre-key* is the hash of the message from which the shared key is derived. In the *inner game* the
attacker has to tell the pre-keys themselves from uniform strings, and decapsulation returns pre-keys.

1. `LocatingErrors`: a test that notices syndromes gives a solver. This gives the square-root bound.
2. `SimulatedDecapsulation`, `HashChain`, `ManyCiphertexts`: an attacker on the pre-keys is such a test.
3. `FinalHash`: from the pre-keys to the shared keys, with implicit rejection.
4. `Corruptions`: the attacker may also corrupt keys.

Each name is a folder of `ClassicalSecurity/`. The first step builds on `SquareRootBound/`, which has
the trial (resample some columns, eliminate, recombine the rows) and the hybrid argument. The trial is
easier to read in `BasicScheme/OneInstance.lean`, which has the same idea.
-/
noncomputable section
namespace ShannonKEM.ClassicalSecurity
open Classical Scheme Transform
open ShannonKEM.Search (RootBound Certificate)
open ShannonKEM.Scheme.Cca (SecureWithHash innerBound withFinalHash)
set_option exponentiation.threshold 1000
attribute [local irreducible] avg

/-! ## 1. Locating the errors with fewer runs

The solver makes mistakes and undoes them, so that it needs only about 2t/d² runs of a distinguisher
that changes the square root of a probability by d. It keeps a stack of columns, which it resamples in
every trial. The stack is one of a nested sequence of random sets, selected by a *height*. The height
falls at every step and rises when the trial accepts, and a potential function shows that the stack
ends up large and free of errors (`LocatingErrors/Potential.lean`). -/

/-- **The sequential search.** If decoding is hard, then no distinguisher for one syndrome raises the
square root of its acceptance probability by more than a step of about `d`, since the solver would find
the errors with it. `hybridLevel j` is slightly more than `j + 1`, so `affordable` says that the runs of
the solver cost at most `W`. -/
theorem locating_the_errors {solver : Certificate} {P : Dimensions} {n r Φ G Wmax T W : ℕ}
    (numbers : solver.Fit P n r Φ G Wmax) {Ω B : Type} [Fintype Ω] [Nonempty Ω]
    {test : Ω → (B → Bit) → Prop} (hard : DecodingIsHardGiven test T W n r P.t) (small : W ≤ Wmax)
    {x d : ℚ} (hx : 0 ≤ x) (hd : 0 ≤ d) (at_most_one : hybridLevel (0 + P.l) * d ≤ 1)
    (affordable : (Φ : ℚ) * (T + G) ≤ hybridLevel (0 + P.l) * d * (hybridLevel (0 + P.l) * d) * W) :
    NoDistinguisherGains test (Fin P.a) (Fin P.x) (Fin P.b) P.t P.gatesForSyndromes
      fun j => (x + hybridLevel j * d) * (x + hybridLevel j * d) :=
  Search.no_distinguisher_gains numbers hard small hx hd at_most_one affordable

open Sum in
/-- **The square-root bound**, with the loss `Φ` and the overhead `G` of Part III's solver. Let decoding
be hard at the cost `W` for circuits that may run a test of cost `T`. If the test accepts a matrix with
`P.l` syndromes with probability p, and a uniform input with probability p', then
√p ≤ √p' + √(Φ (T + G) / W). The conclusion, for all tests, is called `RootBound P n r Φ G Wmax`. -/
theorem square_root_bound {solver : Certificate} {P : Dimensions} {n r Φ G Wmax : ℕ}
    (numbers : solver.Fit P n r Φ G Wmax) {T W : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (positive : 0 < W) (small : W ≤ Wmax)
    {test : Ω → ((Fin P.a ⊕ Fin P.x) × (Fin P.b ⊕ Fin P.l) → Bit) → Prop}
    (hard : DecodingIsHardGiven test T W n r P.t) :
    SqrtLe
      (avg fun C => avg fun e : Fin P.l → OfWeight (Fin P.a ⊕ Fin P.b) P.t =>
        -- The test sees the matrix `C`, with the syndromes of the vectors `e` as further columns.
        Pr fun ω => test ω fun p => appendColumns C (fun n => syndromeUnder C (e n)) p.1 p.2)
      (avg fun M : Table _ _ => Pr fun ω => test ω fun p => M p.1 p.2)
      (Φ * (T + G) / W) := by
  have := numbers.nonempty_ofWeight
  -- Let x and y be upper bounds on the two square roots on the right.
  intro x y hx hy uniform loss
  rcases le_or_gt y 1 with at_most_one | large
  case inr =>
    exact le_trans (avg_le_const fun _ => avg_le_const fun _ => avg_le_const fun _ => ind_le_one _)
      (one_le_mul_of_one_le_of_one_le (by linarith only [large, hx]) (by linarith only [large, hx]))
  -- Divide y into one step `d` for each syndrome.
  have levels : 0 < hybridLevel (0 + P.l) := lt_of_lt_of_le (by positivity) (hybridLevel_spec _).1
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ hybridLevel (0 + P.l) * d = y :=
    ⟨y / hybridLevel (0 + P.l), by positivity, mul_div_cancel₀ y levels.ne'⟩
  -- No single syndrome gains more than one step.
  have one_syndrome := locating_the_errors numbers hard small hx hd at_most_one
    ((div_le_iff₀ (Nat.cast_pos.2 positive)).1 loss)
  -- The hybrid argument adds up the steps.
  have runs_once : Distinguisher test 0 fun M : Table (Fin P.a ⊕ Fin P.x) (Fin P.b ⊕ Fin P.l) =>
      Pr fun ω => test ω fun p => M p.1 p.2 :=
    ⟨Unit, inferInstance, inferInstance, fun _ M p => M p.1 p.2,
      fun _ => .done (HasV.vec fun p => .inl ⟨p.1, p.2, rfl⟩), fun _ => (avg_const _).symm⟩
  refine hybrid_over_syndromes one_syndrome runs_once
    (by simp only [Nat.card_fin, Dimensions.gatesForSyndromes]; omega) (s := 0)
    (uniform.trans (mul_self_le_mul_self hx (le_add_of_nonneg_right (mul_nonneg ?_ hd))))
  exact le_trans (by positivity) (hybridLevel_spec _).1

/-- The overheads and losses of the reduction are within the constants `C`. The failure bounds
get weaker from one key (`f` bits) to the worst of 2^32 keys (`f'`) to every key (`f''`). -/
abbrev ConstantsFit (R : Parameters) (C : Constants) (G Φa Φb : ℕ) : Prop :=
  SizesFit R ∧ CostsFit R C G Φa Φb ∧ C.f'' ≤ C.f' ∧ C.f' ≤ C.f

/-- At the assumed costs for 2^10 keys and 2^20 ciphertexts, among `U` keys in all, the advantage for
each step is below that of key search by `spare` or more. The solver spends `2 ^ C.s` steps on each
ciphertext. -/
abbrev BelowKeySearch (R : Parameters) (C : Constants) (p : Weights) (W W' level U : ℕ)
    (spare : ℚ) : Prop :=
  (0 < W ∧ 2 ^ 10 * W ≤ 2 ^ C.lgWmax) ∧ (0 < W' ∧ 2 ^ 20 * W' ≤ 2 ^ C.lgWmax) ∧ 30 ≤ C.s ∧
  R.advantagePerStep C p (2 ^ 10 * W) (2 ^ 20 * W') U (2 ^ 10) (2 ^ 20) (2 ^ 14) + spare ≤
    1 / 2 ^ level

variable [Coding] {R : Parameters} {C : Constants} {n r G Φa Φb W W' level : ℕ}

/-! ## 2. The pre-keys

The solver answers a decapsulation query by looking up the tag among the attacker's hash queries and
encrypting. Apart from guessed or colliding tags, the answer is wrong only if the attacker has found
a ciphertext that fails to decrypt. Each attempt at that, or at guessing a message, costs a whole
hash chain. A key is replaced once for all its ciphertexts, and a union bound then treats the
ciphertexts one by one. The probability of a hit is `Encryption.hitProb`, in
`SimulatedDecapsulation/AdvantageNeedsAHit.lean`. -/

omit [Coding] in
/-- `innerBound` covers the bound on hits, the term for failures, and the coincidences. -/
theorem sum_le_innerBound (p : Weights) (fit : SimulationFits R C) {U S T h : ℕ} (hashCost : 2 ^ 14 ≤ h) :
    boundOnHits R C p G Φa Φb W W' U S T h +
      mishapBound R.lm U S T h (triesPerQuery R) (C.worstFailure U + U / 2 ^ 384) +
      2 * U * (T / h + U) / 2 ^ 320 + 2 * (U ^ 2 / 2 ^ 320 + S ^ 2 / 2 ^ 320) ≤
    innerBound R C p G Φa Φb W W' U S T h := by
  have coincidences := coincidences_le (G := G) (U := U) (S := S) (T := T) fit hashCost
  unfold innerBound mishapBound
  linear_combination coincidences

/-- **The pre-keys look uniform** to a chosen-ciphertext attacker: an advantage needs a hit, and hits
are rare. `InnerSecure`, in `SimulatedDecapsulation/InnerGame.lean`, speaks of every attacker `E` of cost
`T` on `U` keys and `S` ciphertexts. -/
theorem pre_keys_look_uniform (p : Weights) (setting : ReductionSetting R C n r G Φa Φb W W')
    (failures : ∀ U, R.encryption.withLongTag.WorstKeyFailure U (C.worstFailure U + U / 2 ^ 384)) :
    R.encryption.withLongTag.InnerSecure (n := R.keyBlocks) id (innerBound R C p G Φa Φb W W') := by
  intro U S dest K who h d T E hashCost charged cost
  have fit := simulationFits_of_costsFit setting.costs
  -- Keys from seeds are as good as uniform keys (`SimulatedDecapsulation/KeysFromSeeds.lean`).
  have keys_from_seeds := advantage_le_advantageUniformKeys (φ := id) dest who E setting.blockNumbersFit
    setting.keyBlocksFit (fun _ => rfl) (by omega) cost
  -- With uniform keys, the advantage is at most the hits plus the failures
  -- (`SimulatedDecapsulation/AdvantageNeedsAHit.lean`).
  have needs_a_hit := advantage_le_hits_add_failures dest who E setting.blockNumbersFit fit.message
    fit.chain (by omega) (fun k => (charged k).elim fun _ _ => by omega) cost (failures U)
  -- Hits are rare, since decoding is hard (`ManyCiphertexts/HitsAreRare.lean`).
  have few_hits := hits_are_rare p setting dest who E hashCost charged cost
  exact le_trans (by linarith only [keys_from_seeds, needs_a_hit, few_hits])
    (sum_le_innerBound p fit hashCost)

variable [KeyLength]

/-! ## 3. The final hash -/

/-- If the pre-keys look uniform, so do the shared keys. The attacker could notice a difference only
by hashing a pre-key. -/
theorem shared_keys_look_uniform {bound : ℕ → ℕ → ℕ → ℕ → ℚ} (sizes : SizesFit R)
    (pre_keys : R.encryption.withLongTag.InnerSecure (n := R.keyBlocks) id bound) :
    SecureWithHash R (withFinalHash bound) :=
  have : Fintype R.encryption.Ct := inferInstanceAs (Fintype (_ × _ ⊕ _))
  fun _ => ccaSecure_of_innerSecure sizes.counters sizes.keyBlocks pre_keys

/-! ## The theorem -/

section
variable (p : Weights)
  (correct : FailuresAndSampling R (fun U => C.worstFailure U + U / 2 ^ 384)
    (101 / 100) (1 + 1 / 2 ^ 100))
  (keys : RootBound (keySyndromes R) n r Φa G (2 ^ C.lgWmax))
  (ciphertexts : RootBound (ciphertextSyndromes R) n r Φb G (2 ^ C.lgWmax))
  (constants : ConstantsFit R C G Φa Φb)
include correct keys ciphertexts constants

/-- **The theorem on classical attackers**, from the failure bound and the two square-root bounds. Its
first half, the general bound, gives Theorem 5.1 (`Bridge/Security.lean`) and Theorem 18.1(a)
(`ManyKeys/WithoutCorruptions.lean`). -/
theorem classical_security (numbers : BelowKeySearch R C p W W' level (2 ^ 10) (1 / 2 ^ 328)) :
    R.ClassicalSecurity C n r W W' level := by
  obtain ⟨failures, vectors⟩ := correct
  obtain ⟨sizes, costs, ordered⟩ := constants
  obtain ⟨hW, hW', below⟩ := numbers
  -- For any assumed costs: the pre-keys, then the shared keys, then the sum of all terms.
  have summed (Wa Wb p keyCost ciphertextCost) (hard : R.Assumption n r Wa Wb) :=
    have pre_keys := pre_keys_look_uniform p
      { vectors, keys, ciphertexts, sizes, costs, keyCost, ciphertextCost, hard } failures
    have shared_keys := shared_keys_look_uniform sizes pre_keys
    Scheme.Cca.secure_with_collectedBound shared_keys sizes costs
  constructor
  · -- The general bound.
    intro Wa Wb p hWa hWb hard
    exact Scheme.Cca.secure_of_collectedBound (summed Wa Wb p hWa hWb hard) sizes.chain_pos
      fun U S _ _ _ _ => if few : S ≤ 2 ^ 64 then .inr ⟨few, (ite_eq_left few).ge⟩ else .inl (ite_eq_right few).ge
  · -- The comparison with key search. The worst case is the largest numbers of keys and ciphertexts.
    intro u s hu hs hard
    have hWa := And.intro (Nat.mul_pos hu.1 hW.1) (Nat.le_trans (Nat.mul_le_mul_right _ hu.2) hW.2)
    have hWb := And.intro (Nat.mul_pos hs.1 hW'.1) (Nat.le_trans (Nat.mul_le_mul_right _ hs.2) hW'.2)
    exact Scheme.Cca.secure_below_keySearch (summed _ _ p hWa hWb hard) sizes.chain_pos hu hs
      le_rfl ⟨ordered, below⟩

/-- A special case, for one key, one ciphertext and one assumed cost. The statements do not use it. -/
theorem one_ciphertext
    (numbers : (0 < W ∧ W ≤ 2 ^ C.lgWmax) ∧ 30 ≤ C.s ∧
      R.advantagePerStep C p W W 1 1 1 (2 ^ 14) + 1 / 2 ^ 328 ≤ 1 / 2 ^ level)
    (hard : R.Assumption n r W W) :
    R.Secure fun U S T h e => if U ≤ 1 ∧ S ≤ 1 then C.totalCost U S T h e / 2 ^ level else 1 := by
  obtain ⟨failures, vectors⟩ := correct
  obtain ⟨sizes, costs, ordered⟩ := constants
  rw [← Nat.one_mul W] at numbers hard
  obtain ⟨hW, below⟩ := numbers
  have pre_keys := pre_keys_look_uniform p
    { vectors, keys, ciphertexts, sizes, costs, keyCost := hW, ciphertextCost := hW, hard } failures
  have summed :=
    Scheme.Cca.secure_with_collectedBound (shared_keys_look_uniform sizes pre_keys) sizes costs
  exact Scheme.Cca.secure_below_keySearch (u₀ := 1) (s₀ := 1) summed sizes.chain_pos
    (by decide) (by decide) (by decide) ⟨ordered, below⟩

end

/-! ## 4. Corruptions -/

/-- **The theorem with corruptions.** Decapsulation is first answered from the hash queries, for all
keys at once (`corruptionSecure_of_one_key`). For each recipient of a possible target, all other keys are
then fixed and built into a program that simulates the attacker's run (`simulate_corrupting_attacker`).
What remains is an eavesdropper on one key, whose hits are rare as before (`eavesdropper_advantage_le`). -/
theorem classical_security_with_corruptions (p : Weights)
    (correct : FailuresAndSampling R (fun U => C.worstFailure U + U / 2 ^ 384)
      (101 / 100) (1 + 1 / 2 ^ 100))
    (keys : RootBound (keySyndromes R) n r Φa G (2 ^ C.lgWmax))
    (ciphertexts : RootBound (ciphertextSyndromes R) n r Φb G (2 ^ C.lgWmax))
    (constants : ConstantsFit R C G Φa Φb)
    (other_keys : Scheme.Corruptions.KeysCanBeWritten R C)
    (numbers : BelowKeySearch R C p W W' level (2 ^ 40) (1 / 2 ^ 285 + 1 / 2 ^ 283)) :
    R.ClassicalSecurityWithCorruptions C n r W W' level :=
  have from_one_key :=
    Transform.Corruptions.corruptionSecure_of_one_key Transform.Corruptions.simulate_corrupting_attacker
  Scheme.Corruptions.secure_with_corruptions_of_one_key p from_one_key correct keys ciphertexts constants
    other_keys numbers

end ShannonKEM.ClassicalSecurity
