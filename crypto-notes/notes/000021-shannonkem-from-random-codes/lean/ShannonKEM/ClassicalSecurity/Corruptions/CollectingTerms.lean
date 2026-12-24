import ShannonKEM.GeneralForm.Bounds
import ShannonKEM.ClassicalSecurity.Corruptions.QueryTrees
import ShannonKEM.ClassicalSecurity.Corruptions.PassiveInnerGame
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.AdvantagePerStep
import ShannonKEM.DecryptionFailures.Decapsulation.KeysAgree
/-!
# Corruptions: collecting the terms

If decoding is hard, an eavesdropper on one key has a small advantage, with one term for the key and one
for each ciphertext (`eavesdropper_le`). In the game with corruptions these terms are counted for each
recipient of a target and for each target. They add up to the attacker's total cost times the advantage
for each step (`general_bound`), which is below that of key search for the costs that the paper assumes
(`below_key_search`). `secure_with_corruptions_of_one_key` states both.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme.Corruptions
open Classical Sum Basic Transform ShannonKEM.Search
attribute [local irreducible] avg
set_option exponentiation.threshold 1000
variable {R : Parameters} {C : Constants} {p : Weights} {n r G Φa Φb W W' u s level : ℕ}

/-- A key's stream of random bytes, the rows of its matrix and its slot strings can be written down
within `2 ^ C.u` steps. -/
def KeysCanBeWritten (R : Parameters) (C : Constants) : Prop :=
  R.la * R.k1 + 2 ^ 11 +
    ((R.k1 + R.slots) * ((R.k2 + R.la + 1087) / 1088) + (R.keyBlocks + 1)) * 2306 ≤ 2 ^ C.u

/-! ## The terms -/

section
omit [KeyLength]
variable {U S V N T h d : ℕ}

/-- One hash query tests so large a fraction of the messages, since a test takes a whole chain. -/
def testedPerQuery (R : Parameters) : ℚ := 16385 / 16384 * (R.chainLength : ℚ)⁻¹ / 2 ^ R.lm

/-- What an eavesdropper of total cost `X` gains from a key with at most `N` ciphertexts: by decoding a
syndrome of the key, by guessing its seed, and by guessing a message. -/
def gainPerKey (R : Parameters) (p : Weights) (Φa W N h : ℕ) (X : ℚ) : ℚ :=
  X * (p.lossForKey Φa / W + 1 / 2 ^ 317) + X / h * testedPerQuery R * p.factorForGuess * (1 + N * (N * N) / 2 ^ 256)

/-- What it gains from each of at most `S` ciphertexts: by decoding one of its syndromes, by guessing its
message, and from a collision. -/
def gainPerTarget (R : Parameters) (p : Weights) (Φb W' S h : ℕ) (X : ℚ) : ℚ :=
  X * (p.lossForCiphertext Φb + p.lossForGuess Φb * (X / h * testedPerQuery R)) / W' + X / h * testedPerQuery R * p.factorForGuess * p.excessForGuess +
    3 * S / 2 ^ 320

/-- The general bound of the theorem, for the assumed costs `W` and `W'`. -/
abbrev generalBound (R : Parameters) (C : Constants) (p : Weights) (W W' U S V N T h d : ℕ) : ℚ :=
  if N ≤ 2 ^ 64 then
    R.totalCostWithCorruptions C U S T h d * (R.advantagePerStep C p W W' U V N h + U / 2 ^ 325) +
      S * S / 2 ^ 317
  else 1

theorem le_totalCost {cost : ℕ}
    (le : cost ≤ T + 2 ^ C.lgG + S * (2 ^ C.s + d + R.chainLength * h) + U * (2 * 2 ^ C.u)) :
    cost ≤ R.totalCostWithCorruptions C U S T h d :=
  Nat.cast_le.2 (by rwa [pow_succ' 2 C.u])

/-- The terms for guessed pre-keys, guessed tags and collisions are far below the main ones. Here `X` is
the total cost, `t` is the number of queries, and `q` is about the reciprocal of the length of the
chain. -/
theorem small_terms_le {X t q : ℚ} (ht : 0 ≤ t) (queries : t ≤ X / 2 ^ 14) (cost : T ≤ X)
    (keys : U * 2 ^ 11 ≤ X) (chain : q ≤ 1) (among : N ≤ S) (targets : N ≤ 2 ^ 64) :
    V * (X / 2 ^ 317 + t * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320) +
      t * q * (257 / 256 * U / 2 ^ 384 + U / 2 ^ 312) + T * U / 2 ^ 448 +
      3 * (U * U + S * S + N * S) / 2 ^ 320 ≤
    1048576 / 1048577 * (X * V / 2 ^ 316) + X * U / 2 ^ 325 + S * S / 2 ^ 317 := by
  have hX : 0 ≤ X := T.cast_nonneg.trans cost
  have perRecipient : X / 2 ^ 317 + t * (1 + N * (N * N) / 2 ^ 256) / 2 ^ 320 ≤
      1048576 / 1048577 * (X / 2 ^ 316) := by
    linarith only [mul_le_mul_of_nonneg_left (cast_cube_le targets) ht, queries, hX]
  have perKey : t * q * (257 / 256 / 2 ^ 384 + 1 / 2 ^ 312) + T / 2 ^ 448 + 3 * U / 2 ^ 320 ≤
      X / 2 ^ 325 := by
    linarith only [mul_le_of_le_one_right ht chain, queries, cost, keys, hX]
  have perCiphertext : (3 * (S + N) / 2 ^ 320 : ℚ) ≤ S / 2 ^ 317 := by
    linarith only [(Nat.cast_le (α := ℚ)).2 among, S.cast_nonneg (α := ℚ)]
  linear_combination (V : ℚ) * perRecipient + (U : ℚ) * perKey + (S : ℚ) * perCiphertext

end

variable [Coding]

/-- A bound may be raised, or replaced by 1. And there are never more targets than ciphertexts. -/
theorem secure_of_le {b b' : (U S V N T h d : ℕ) → ℚ} (secure : R.SecureWithCorruptions b)
    (weaker : ∀ U S V N T h d, 2 ^ 14 ≤ h →
      1 ≤ b' U S V N T h d ∨ ∃ N', min N S ≤ N' ∧ b U S V N' T h d ≤ b' U S V N T h d) :
    R.SecureWithCorruptions b' := by
  intro p B _ dig U S V N nu ns dest can h h' c e d T E keyNames names recipients targets
    hash longHash encryption digest decapsulation total
  rcases weaker U S V N T h d hash with large | ⟨N', enough, le⟩
  · have rate (real) :
        (pad R.encryption p).withLongTag.corruptionGame dig id nu ns dest can E real ∈ Set.Icc 0 1 := by
      iterate 7 refine avg_01 fun _ => ?_
      exact ind_01 _
    exact abs_sub_le_of_one_le (rate _) (rate _) large
  · have among : Nat.card {s // can s} ≤ S := (Finite.card_subtype_le _).trans (Nat.card_fin S).le
    exact (secure p B dig U S V N' nu ns dest can h h' c e d T E keyNames names recipients
      ((le_min targets among).trans enough) hash longHash encryption digest decapsulation total).trans le

section
variable (setting : ReductionSetting R C n r G Φa Φb W W') (written : KeysCanBeWritten R C)
include setting written

/-- The advantage of an eavesdropper on one key and `k` ciphertexts, if it runs an attacker of cost `T` on
`U` keys and `S` ciphertexts. -/
theorem eavesdropper_le {U S N T h d k : ℕ} (hash : 2 ^ 14 ≤ h) (someKey : 0 < U)
    (among_targets : k ≤ N) (among_all : k ≤ S)
    (M : InnerAttacker R.lm Empty R.encryption.withLongTag.Ciphertext (R.encryption.withLongTag.InnerInput 1 k))
    (cheap : M.cost h 0 ≤ T + S * (d + R.chainLength * (h + 2 ^ 13)) + U * (Nat.card R.encryption.Pk +
      2 ^ 11 + (R.encryption.matrixBlocks + (R.keyBlocks + 1)) * 2306) + 4) :
    R.encryption.withLongTag.innerGameProb (n := R.keyBlocks) id (fun _ => 0) Empty.elim M True -
        R.encryption.withLongTag.innerGameProb (n := R.keyBlocks) id (fun _ => 0) Empty.elim M False ≤
      gainPerKey R p Φa W N h (R.totalCostWithCorruptions C U S T h d) +
        gainPerTarget R p Φb W' S h (R.totalCostWithCorruptions C U S T h d) * k := by
  have overhead := setting.costs.overhead
  have chains := setting.costs.chainTables
  obtain ⟨ha, hb, hb', hγ, hη⟩ := p.losses_nonneg Φa Φb
  -- The eavesdropper's cost, with the overheads of the solver, is within the total cost.
  obtain ⟨T', hT', total⟩ : ∃ T' : ℕ, M.cost h 0 ≤ T' ∧
      (T' + G + 4 + k * (2 ^ C.s - R.chainLength * 2 ^ 13) + 1 * 2 ^ C.u : ℕ) ≤
        R.totalCostWithCorruptions C U S T h d := by
    rw [show Nat.card R.encryption.Pk = R.la * R.k1 from
      (Nat.card_prod _ _).trans (by rw [Nat.card_fin, Nat.card_fin])] at cheap
    refine ⟨T + S * (d + R.chainLength * (h + 2 ^ 13)) + U * 2 ^ C.u + 4,
      cheap.trans (by gcongr _ + _ * ?_ + _; exact written), le_totalCost ?_⟩
    have perCiphertext := congrArg (S * ·) (Nat.sub_add_cancel chains)
    generalize 2 ^ C.s - R.chainLength * 2 ^ 13 = rest at perCiphertext ⊢
    linarith only [perCiphertext, overhead, Nat.mul_le_mul_right rest among_all,
      Nat.le_mul_of_pos_left (2 ^ C.u) someKey]
  have advantage := eavesdropper_advantage_le p setting (fun _ => 0) Empty.elim M hash hT'
  refine (le_abs_self _).trans (advantage.trans ?_)
  generalize R.totalCostWithCorruptions C U S T h d = X at total ⊢
  have own : (T' : ℚ) ≤ X := le_trans (Nat.cast_le.2 (by omega)) total
  have hX : 0 ≤ X := T'.cast_nonneg.trans own
  rw [Nat.cast_one]
  calc _ ≤ X * (1 * p.lossForKey Φa / W + k * (p.lossForCiphertext Φb +
          p.lossForGuess Φb * (X / h * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) / 2 ^ R.lm)) / W' + 1 / 2 ^ 317) +
        X / h * (16385 / 16384 * (R.chainLength : ℚ)⁻¹ *
          (p.factorForGuess * (1 * (1 + N * (N * N) / 2 ^ 256) + k * p.excessForGuess) / 2 ^ R.lm)) + 3 * (k * S) / 2 ^ 320 := by
        gcongr
    _ = _ := by
        unfold gainPerKey gainPerTarget testedPerQuery
        ring

/-- **The general bound with corruptions**, for any assumed costs. -/
theorem general_bound (from_one_key : Transform.Corruptions.ReducesToOneKey)
    (failures : ∀ U, R.encryption.withLongTag.WorstKeyFailure U (C.worstFailure U + U / 2 ^ 384)) :
    R.SecureWithCorruptions (generalBound R C p W W') := by
  have chainShare := setting.costs.tries
  have losses := setting.costs.losses
  have sizes := setting.sizes
  have : Fintype R.encryption.Pk := inferInstanceAs (Fintype (_ × _))
  have hX (U S T h d) : 0 ≤ R.totalCostWithCorruptions C U S T h d := Nat.cast_nonneg _
  refine secure_of_le (fun padding => from_one_key R.lm _ padding R.encryption id _ _
    (fun U S _ N T h d => gainPerKey R p Φa W N h (R.totalCostWithCorruptions C U S T h d))
    (fun U S _ _ T h d => gainPerTarget R p Φb W' S h (R.totalCostWithCorruptions C U S T h d))
    (fun _ _ _ _ _ _ _ => True) (fun _ => rfl) sizes.counters sizes.keyBlocks setting.costs.message
    failures ⟨setting.costs.chain, chainShare.trans one_le_two⟩ fun U S V N T h d hash _ => ?passive)
    fun U S V N₀ T h d hash => ?total
  case passive =>
    obtain ⟨ha, hb, hb', hγ, hη⟩ := p.losses_nonneg Φa Φb
    have := hX U S T h d
    exact ⟨by unfold gainPerKey testedPerQuery; positivity,
      by unfold gainPerTarget testedPerQuery; positivity,
      fun k => eavesdropper_le setting written hash⟩
  rw [generalBound]
  split
  case isFalse => exact .inl le_rfl
  -- Count `N` targets, no more than there are ciphertexts.
  obtain ⟨N, hN⟩ : ∃ N, min N₀ S = N := ⟨_, rfl⟩
  have fewer : R.advantagePerStep C p W W' U V N h ≤ R.advantagePerStep C p W W' U V N₀ h := by
    obtain ⟨_, _, _, -, _⟩ := p.ok
    have : N ≤ N₀ := by omega
    unfold Parameters.advantagePerStep
    gcongr
  have own : (T : ℚ) ≤ R.totalCostWithCorruptions C U S T h d :=
    le_totalCost (by simp only [add_assoc, Nat.le_add_right])
  have allKeys : (U * 2 ^ 11 : ℕ) ≤ R.totalCostWithCorruptions C U S T h d :=
    le_totalCost (le_add_left (Nat.mul_le_mul_left U (by unfold KeysCanBeWritten at written; omega)))
  replace hX := hX U S T h d
  by_cases undecoded : R.totalCostWithCorruptions C U S T h d * (N * Φb * (W' : ℚ)⁻¹) ≤ 1
  · refine .inr ⟨N, hN.le, ?_⟩
    simp only [ite_true]
    generalize R.totalCostWithCorruptions C U S T h d = X at *
    -- The main terms are those of the game without corruptions.
    have main := terms_le_advantagePerStep (p := p) (Wa := W) (U := U) (V := V) (h := h) (n := X / h) losses hX
      (by positivity) (div_eq_mul_inv ..).le (show N ≤ 2 ^ 64 by omega) undecoded
    have small := small_terms_le (U := U) (S := S) (V := V) (N := N) (t := T / h) (by positivity)
      (div_le_div₀ hX own (by positivity) (mod_cast hash)) own (mod_cast allKeys) chainShare
      (by omega) (by omega)
    have := (worstFailure_pos (C := C) (U := U)).le
    have perStep : 0 ≤ R.advantagePerStep C p W W' U V N h :=
      le_trans (by positivity) (lt_advantagePerStep sizes.chain_pos (by omega)).le
    unfold gainPerKey gainPerTarget testedPerQuery
    linear_combination 1048576 / 1048577 * main + small + X * fewer + X / 1048577 * perStep +
      (h : ℚ)⁻¹ / 2 ^ 318 * hX + (h : ℚ)⁻¹ * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) *
        (257 / 256 * C.worstFailure U + 2 ^ R.lm / 2 ^ 559) * own
  · -- If she can afford to decode a target, the bound is above 1.
    have large := one_le_mul_advantagePerStep (R := R) (p := p) (Wa := W) (U := U) (V := V) (h := h) losses.2.1 hX
      sizes.chain_pos (by omega) undecoded
    left
    linarith only [large, mul_le_mul_of_nonneg_left fewer hX, mul_nonneg hX U.cast_nonneg,
      mul_self_nonneg (S : ℚ)]

end

/-- With the costs `W` for each of `u` recipients and `W'` for each of `s` targets, the attack does no
better than key search. The worst case is the largest numbers of keys and ciphertexts. -/
theorem below_key_search (secure : R.SecureWithCorruptions (generalBound R C p (u * W) (s * W')))
    (ordered : C.f'' ≤ C.f' ∧ C.f' ≤ C.f) (hu : 0 < u ∧ u ≤ 2 ^ 10) (hs : 0 < s ∧ s ≤ 2 ^ 20)
    (overhead : 30 ≤ C.s)
    (worst : R.advantagePerStep C p (2 ^ 10 * W) (2 ^ 20 * W') (2 ^ 40) (2 ^ 10) (2 ^ 20) (2 ^ 14) +
      (1 / 2 ^ 285 + 1 / 2 ^ 283) ≤ 1 / 2 ^ level) :
    R.SecureWithCorruptions fun U S V N T h d =>
      if (U ≤ 2 ^ 40 ∧ S ≤ 2 ^ 64) ∧ V ≤ u ∧ N ≤ s then R.totalCostWithCorruptions C U S T h d / 2 ^ level
      else 1 := by
  refine secure_of_le secure fun U S V N T h d hash => ?_
  split
  case isFalse => exact .inl le_rfl
  obtain ⟨⟨hU, hS⟩, hV, hN⟩ := ‹(U ≤ 2 ^ 40 ∧ S ≤ 2 ^ 64) ∧ V ≤ u ∧ N ≤ s›
  refine .inr ⟨N, min_le_left _ _, ?_⟩
  rw [generalBound, ite_eq_left (by omega)]
  have hX : 0 ≤ R.totalCostWithCorruptions C U S T h d := Nat.cast_nonneg _
  have perStep := advantagePerStep_le_of_le (R := R) (p := p) (count_div_cost_le (W := W) hV hu.1 (by decide))
    (count_div_cost_le (W := W') hN hs.1 (by decide)) ordered ⟨hU, hV.trans hu.2, hN.trans hs.2⟩ (by decide) hash
  -- Each ciphertext adds 2^30 to the cost, which pays for the collisions.
  have paid : (S * 2 ^ 30 : ℕ) ≤ R.totalCostWithCorruptions C U S T h d :=
    le_totalCost (le_add_right (le_add_left (Nat.mul_le_mul_left S
      (le_add_right (le_add_right (Nat.pow_le_pow_right two_pos overhead))))))
  have hU : (U : ℚ) ≤ 2 ^ 40 := mod_cast hU
  have hS : (S : ℚ) ≤ 2 ^ 64 := mod_cast hS
  push_cast at paid
  generalize R.totalCostWithCorruptions C U S T h d = X at *
  linear_combination X * (perStep + worst) + X / 2 ^ 325 * hU + S / 2 ^ 347 * paid + X / 2 ^ 347 * hS

/-- **The theorem with corruptions**, from the reduction to one key, the failure bound, the square-root
bounds for the syndromes of a key and of a ciphertext, and some inequalities between the constants. -/
theorem secure_with_corruptions_of_one_key (p : Weights) (from_one_key : Transform.Corruptions.ReducesToOneKey)
    (real : FailuresAndSampling R (fun U => C.worstFailure U + U / 2 ^ 384)
      (101 / 100) (1 + 1 / 2 ^ 100))
    (keys : RootBound ⟨R.k1, 0, R.k2, R.ta, R.la⟩ n r Φa G (2 ^ C.lgWmax))
    (ciphertexts : RootBound ⟨R.k2, R.la, R.k1, R.tb, R.lb⟩ n r Φb G (2 ^ C.lgWmax))
    (constants : SizesFit R ∧ CostsFit R C G Φa Φb ∧ (C.f'' ≤ C.f' ∧ C.f' ≤ C.f)) (written : KeysCanBeWritten R C)
    (numbers : (0 < W ∧ 2 ^ 10 * W ≤ 2 ^ C.lgWmax) ∧ (0 < W' ∧ 2 ^ 20 * W' ≤ 2 ^ C.lgWmax) ∧ 30 ≤ C.s ∧
      R.advantagePerStep C p (2 ^ 10 * W) (2 ^ 20 * W') (2 ^ 40) (2 ^ 10) (2 ^ 20) (2 ^ 14) +
        (1 / 2 ^ 285 + 1 / 2 ^ 283) ≤ 1 / 2 ^ level) :
    R.ClassicalSecurityWithCorruptions C n r W W' level := by
  obtain ⟨sizes, costs, ordered⟩ := constants
  obtain ⟨hW, hW', overhead, worst⟩ := numbers
  have general (Wa Wb p hWa hWb) (hard : R.Assumption n r Wa Wb) :=
    general_bound (p := p) ⟨real.2, keys, ciphertexts, sizes, costs, hWa, hWb, hard⟩ written from_one_key
      real.1
  refine ⟨general, fun u s hu hs hard => below_key_search ?_ ordered hu hs overhead worst⟩
  exact general _ _ p ⟨Nat.mul_pos hu.1 hW.1, (Nat.mul_le_mul_right _ hu.2).trans hW.2⟩
    ⟨Nat.mul_pos hs.1 hW'.1, (Nat.mul_le_mul_right _ hs.2).trans hW'.2⟩ hard

end ShannonKEM.Scheme.Corruptions
