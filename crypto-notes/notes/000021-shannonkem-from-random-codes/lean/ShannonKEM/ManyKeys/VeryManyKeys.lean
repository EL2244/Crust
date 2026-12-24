import ShannonKEM.Correctness.Levels
import ShannonKEM.ManyKeys.KeySearch
import ShannonKEM.ManyKeys.WithoutCorruptions
/-!
# Very many keys

The general bound estimates the worth of a guess for every attacker whom it does not give up on. To match
key search, it is enough to consider attackers of cost at most 2^λ, and for them a guess is worth less.
This is the paper's sharper term for guessing.
-/
noncomputable section
set_option exponentiation.threshold 1000

namespace ShannonKEM.Scheme.Cca
open Transform
variable {R : Parameters} {C : Constants} {p : Weights} {G Φa Φb W u s level : ℕ}

/-- The advantage for each step of an attacker of total cost at most `2 ^ level`, on at most `u` keys and
`s` ciphertexts. These are the terms of `innerTerms` and `withFinalHash`, divided by the cost. -/
def cheapRate (R : Parameters) (C : Constants) (p : Weights) (Φa Φb W u s level : ℕ) : ℚ :=
  (u * p.lossForKey Φa / W +
    s * (p.lossForCiphertext Φb + p.lossForGuess Φb *
      (2 ^ level / 2 ^ 14 * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) / 2 ^ R.lm)) / W + u / 2 ^ 317) +
  16385 / 16384 * (R.chainLength : ℚ)⁻¹ *
    (257 / 256 * (1 / 2 ^ C.f'' + u / 2 ^ 384) + 2 ^ R.lm / 2 ^ 559 +
      p.factorForGuess * (u * (1 + s * (s * s) / 2 ^ 256) + s * p.excessForGuess) / 2 ^ R.lm) / 2 ^ 14 +
  (7 * s / 2 ^ 321 + (1 + s * (s * s) / 2 ^ 256) / 2 ^ 320) / 2 ^ 14

theorem secure_if_cheap [KeyLength] [Coding]
    (secure : SecureWithHash R (withFinalHash (innerBound R C p G Φa Φb W W)))
    (overhead : G + 8 ≤ 2 ^ C.lgG) (ordered : C.f'' ≤ C.f' ∧ C.f' ≤ C.f) :
    R.Secure fun U S T h e =>
      if U ≤ u ∧ S ≤ s ∧ C.totalCost U S T h e ≤ 2 ^ level then
        C.totalCost U S T h e * cheapRate R C p Φa Φb W u s level
      else 1 := by
  refine secure.weaken fun U S T h e price => ?_
  split_ifs with inside
  case neg => exact .inl le_rfl
  obtain ⟨hU, hS, cheap⟩ := inside
  obtain ⟨a, b, b', γ, η⟩ := p.losses_nonneg Φa Φb
  rw [withFinalHash, innerBound_eq_innerTerms, innerTerms]
  generalize hX : T + S * (e + h) + 4 + G + 4 + S * (2 ^ C.s - R.chainLength * 2 ^ 13) + U * 2 ^ C.u = X
  have total : (X : ℚ) ≤ C.totalCost U S T h e := by
    have := Nat.mul_le_mul_left S (Nat.sub_le (2 ^ C.s) (R.chainLength * 2 ^ 13))
    exact Nat.cast_le.2 (by simp only [Nat.mul_add] at hX ⊢; omega)
  have hh : (2 ^ 14 : ℚ) ≤ h := mod_cast price
  have queries : ((T + S * (e + h) + 4 : ℕ) / h : ℚ) ≤ X / 2 ^ 14 := by gcongr; omega
  have own : ((T + 4 : ℕ) / h : ℚ) ≤ X / 2 ^ 14 := by gcongr; omega
  have ciphertexts : (S : ℚ) ≤ X / 2 ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    have := Nat.mul_le_mul_left S (show 2 ^ 14 ≤ e + h by omega)
    exact_mod_cast (show S * 2 ^ 14 ≤ X by omega)
  have nonneg : 0 ≤ ((T + S * (e + h) + 4 : ℕ) / h : ℚ) := by positivity
  have failure : C.worstFailure U ≤ 1 / 2 ^ C.f'' :=
    one_div_pow_le_one_div_pow_of_le one_le_two (by split_ifs <;> omega)
  have failure_pos : 0 < C.worstFailure U := worstFailure_pos
  generalize ((T + S * (e + h) + 4 : ℕ) / h : ℚ) = t, ((T + 4 : ℕ) / h : ℚ) = t' at *
  generalize C.totalCost U S T h e = Y at *
  have hY : 0 ≤ Y := X.cast_nonneg.trans total
  have fewer : t ≤ Y / 2 ^ 14 := queries.trans (by gcongr)
  have most : t ≤ 2 ^ level / 2 ^ 14 := fewer.trans (by gcongr)
  have fewer' : t' ≤ Y / 2 ^ 14 := own.trans (by gcongr)
  have collisions : (S * S : ℚ) ≤ Y / 2 ^ 14 * s := by
    gcongr
    exact ciphertexts.trans (by gcongr)
  replace hU : (U : ℚ) ≤ u := mod_cast hU
  replace hS : (S : ℚ) ≤ s := mod_cast hS
  refine .inr ?_
  calc _ ≤ Y * (u * p.lossForKey Φa / W +
          s * (p.lossForCiphertext Φb + p.lossForGuess Φb *
            (2 ^ level / 2 ^ 14 * (16385 / 16384 * (R.chainLength : ℚ)⁻¹) / 2 ^ R.lm)) / W + u / 2 ^ 317) +
        Y / 2 ^ 14 * (16385 / 16384 * (R.chainLength : ℚ)⁻¹ *
          (257 / 256 * (1 / 2 ^ C.f'' + u / 2 ^ 384) + 2 ^ R.lm / 2 ^ 559 +
            p.factorForGuess * (u * (1 + s * (s * s) / 2 ^ 256) + s * p.excessForGuess) / 2 ^ R.lm)) +
        5 * (Y / 2 ^ 14 * s) / 2 ^ 321 +
        (Y / 2 ^ 14 * s + Y / 2 ^ 14 * (1 + s * (s * s) / 2 ^ 256)) / 2 ^ 320 := by
        gcongr ?_ * (?_ * _ / _ + ?_ * (_ + _ * (?_ * _ / _)) / _ + ?_ / _) +
          ?_ * (_ * (_ * (?_ + ?_ / _) + _ + _ * (?_ * (_ + ?_ * (?_ * ?_) / _) + ?_ * _) / _)) +
          5 * ?_ / _ + (?_ + ?_ * (_ + ?_ * (?_ * ?_) / _)) / _
    _ = _ := by unfold cheapRate; ring

end ShannonKEM.Scheme.Cca

namespace ShannonKEM.KEM.ManyKeys
open Classical Sum Function Params Bridge ManyKeyLevel
set_option synthInstance.maxSize 2000
attribute [local irreducible] Scheme.Parameters.keyVectors avg

/-- If decoding is hard at the cost `W`, then attackers of total cost at most `2 ^ level`, on at most `u`
keys and `s` ciphertexts, have at most the advantage `rate` for each step. -/
def CheapAttackers (Y : ParameterSet) (W u s level : ℕ) (rate : ℚ) : Prop :=
  ∀ [Transform.KeyLength] [C : Scheme.Coding], Y.Admits C → Y.scheme.Assumption Y.n Y.r W W →
    Y.scheme.Secure fun U S T h e =>
      if U ≤ u ∧ S ≤ s ∧ Y.constants.totalCost U S T h e ≤ 2 ^ level then
        Y.constants.totalCost U S T h e * rate
      else 1

theorem advantage_le_one {P : Params} {U S : ℕ} (X : P.Implementation) (recipient : Fin S → Fin U)
    (accepts : World P U S → Prop) : X.manyKeyAdvantage recipient accepts ≤ 1 := by
  have range (real) : 0 ≤ X.experiment recipient real accepts ∧ X.experiment recipient real accepts ≤ 1 := by
    constructor
    · refine Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => ?_
      split_ifs
      · exact Law.const_le_ex _ fun _ => Law.pr_nonneg ..
      · exact le_rfl
    · refine Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => ?_
      split_ifs
      · exact Law.ex_le_const _ fun _ => Law.pr_le_one ..
      · exact zero_le_one
  exact abs_sub_le_iff.2 ⟨by linarith [range true, range false], by linarith [range true, range false]⟩

theorem veryManyKeys {L : ManyKeyLevel} {Y : ParameterSet} (proved : Proved L Y) {W u s : ℕ} {rate : ℚ}
    (cheap : CheapAttackers (withParams Y L.params) W u s L.lam rate) {cost : ℝ} (le : W ≤ cost)
    (numbers : (0 < W ∧ W ≤ L.Wmax) ∧ (u ≤ 2 ^ 40 ∧ s ≤ 2 ^ 64) ∧
      (0 ≤ rate ∧ rate + 1 / 2 ^ 283 ≤ 1 / 2 ^ L.lam) ∧
      2 ^ 30 * (L.c₁ + L.c₂ + 1) + L.params.digestGates +
        2 * (L.params.ℓB * (L.params.k + L.params.ℓA) + L.params.fill) ≤ L.d ∧
      0 < L.G ∧ L.GU ≤ 2 ^ 37 ∧ L.GS + L.params.digestGates + 2 + 2 ^ 14 ≤ 2 ^ 36) :
    L.ManyKeysMatchKeySearch u s cost := by
  obtain ⟨range, ⟨fewKeys, few⟩, ⟨nonneg, below⟩, paid, positive, forKeys, forCiphertexts⟩ := numbers
  intro hard X U S hU hS recipient E
  obtain rfl | some := S.eq_zero_or_pos
  · rw [no_ciphertexts]; positivity
  -- Nothing is claimed for attackers who can afford key search.
  by_cases poor : E.cost + L.G + 2 ^ 37 * (U + S) ≤ 2 ^ L.lam
  case neg =>
    refine (advantage_le_one ..).trans ((one_le_div (by positivity)).2 ?_)
    exact_mod_cast (not_le.1 poor).le
  obtain ⟨⟨room, key⟩, -, ⟨-, overhead, perCiphertext, perKey⟩, gates, queries⟩ := proved.numbers
  obtain ⟨-, hard⟩ := proved.hard (Finset.mem_Ioc.2 range) (isHard_of_le hard le)
  obtain ⟨_, length⟩ := exists_keyLength key
  obtain ⟨_, admissible, same⟩ := exists_coding proved.theorems room X
  replace nonneg : (0 : ℝ) ≤ rate := mod_cast nonneg
  have final := small_terms (U := U) (S := S) (T := E.cost) (h := 2 ^ 14) (rate := rate)
    (total := E.cost + L.G + 2 ^ 37 * (U + S)) (most := 2 ^ L.lam)
    (by simpa using (Rat.cast_le (K := ℝ)).2 below) (by omega) (by omega) (by norm_num) (by omega)
  refine le_trans (advantage_le (ε := (E.cost + L.G + 2 ^ 37 * (U + S) : ℕ) * rate) X recipient proved.fits
    (.of_bounds proved.theorems.messages_are_decodable) (by positivity) _ (fun _ _ w => w.Accepts E)
    (fun _ _ => ?_) (seeds_are_hidden (by norm_num) E)) (le_trans ?_ (final.trans_eq (by norm_num)))
  case refine_2 =>
    gcongr ?_ + _
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨A, cost, run⟩ := to_general length E (2 * Nat.card Empty + 2 ^ 12)
  have charge : Y.encryptionGates + 2 ^ 20 + Y.encryptionQueries * 2 ^ 14 + 1 + (L.params.digestGates + 2) +
      2 * Nat.card (Fin 1088 ⊕ (Fin L.params.ℓB × (Fin L.params.k ⊕ Fin L.params.ℓA) ⊕
        Fin L.params.fill) ⊕ Fin 0) + 3 * 2 ^ 14 ≤ L.d := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, gates,
      queries]
    linarith
  let T := E.cost + 2 + 2 ^ Y.constants.lgG +
    S * (2 ^ Y.constants.s + (L.params.digestGates + 2) + 2 ^ 14) + U * 2 ^ Y.constants.u
  have total : T ≤ E.cost + L.G + 2 ^ 37 * (U + S) := by
    have keys := Nat.mul_le_mul_left U (perKey.trans forKeys)
    have ciphertexts := Nat.mul_le_mul_left S
      (show 2 ^ Y.constants.s + (L.params.digestGates + 2) + 2 ^ 14 ≤ 2 ^ 36 by omega)
    simp only [T]
    linarith
  have bound := (cheap admissible ⟨hard, hard⟩ 0 Empty
    (fun _ => digestOf X) U S recipient (Fin U) id (2 ^ 14) _ _ _ L.d _ A le_rfl le_rfl
    ((proved.theorems.encryption_circuit admissible).1 0 _)
    ((Specification.specified_digest _ (general L.params) Empty _).2 _ _ _ (digestCost X)) charge
    cost).trans_eq (ite_eq_left ⟨hU, hS, show (T : ℚ) ≤ _ from mod_cast total.trans poor⟩)
  have game (real) := ccaGame_eq_viewPr (n := (dimensions L.params).keyBlocks) (general L.params)
    (digestOf X) id recipient real A _ run
  refine (drawn_advantage_le length X same recipient (fun _ w => w.Accepts E) (ε := T * rate)
    fun _ => (congrArg₂ (fun a b => |a - b|) (game True) (game False)).ge.trans bound).trans ?_
  rw [Rat.cast_mul, Rat.cast_natCast]
  gcongr

end ShannonKEM.KEM.ManyKeys

namespace ShannonKEM.MainTheorems
open Scheme Specification DecryptionFailures ClassicalSecurity KEM.ManyKeys
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option synthInstance.maxSize 2000

theorem cheapAttackers {Y : ParameterSet} {G Φa Φb W u s level : ℕ} (p : Weights)
    (real : ∀ [C : Coding], Y.Admits C → FailuresAndSampling Y.scheme
      (fun U => Y.constants.worstFailure U + U / 2 ^ 384) (101 / 100) (1 + 1 / 2 ^ 100))
    (keys : Search.RootBound (keySyndromes Y.scheme) Y.n Y.r Φa G (2 ^ Y.constants.lgWmax))
    (ciphertexts : Search.RootBound (ciphertextSyndromes Y.scheme) Y.n Y.r Φb G (2 ^ Y.constants.lgWmax))
    (numbers : ConstantsFit Y.scheme Y.constants G Φa Φb ∧ 0 < W ∧ W ≤ 2 ^ Y.constants.lgWmax) :
    CheapAttackers Y W u s level (Cca.cheapRate Y.scheme Y.constants p Φa Φb W u s level) := by
  intro _ _ admissible hard
  obtain ⟨failures, vectors⟩ := real admissible
  obtain ⟨⟨sizes, costs, ordered⟩, range⟩ := numbers
  exact Cca.secure_if_cheap (shared_keys_look_uniform sizes (pre_keys_look_uniform p
    { vectors, keys, ciphertexts, sizes, costs, keyCost := range, ciphertextCost := range, hard } failures))
    costs.overhead ordered

open Slots.Level1 in
theorem level1_cheap : CheapAttackers level1 (2 ^ 215) (2 ^ 26) (2 ^ 46) 143 (Cca.cheapRate level1.scheme
    level1.constants ⟨1 / 1000, 217 / 1000, 782 / 1000, 2 ^ 25, by decide +kernel⟩ 3148000 2730000
    (2 ^ 215) (2 ^ 26) (2 ^ 46) 143) :=
  have sampler : SamplerFits level1 (1 / 405) := by decide +kernel
  cheapAttackers _ (fun admissible => (real_keys
      (decoder_finds_message admissible level1_decodable sampler (by decide)) rejection sampler
      (by decide +kernel)).2)
    (square_root_bound solver_constants.1) (square_root_bound solver_constants.2) (by decide +kernel)

open Slots.Level3 in
theorem level3_cheap : CheapAttackers level3 (2 ^ 280) (2 ^ 26) (2 ^ 46) 207 (Cca.cheapRate level3.scheme
    level3.constants ⟨1 / 1000, 224 / 1000, 775 / 1000, 2 ^ 25, by decide +kernel⟩ 7178000 5986000
    (2 ^ 280) (2 ^ 26) (2 ^ 46) 207) :=
  have sampler : SamplerFits level3 (1 / 170) := by decide +kernel
  cheapAttackers _ (fun admissible => (real_keys
      (decoder_finds_message admissible level3_decodable sampler (by decide)) rejection sampler
      (by decide +kernel)).2)
    (square_root_bound solver_constants.1) (square_root_bound solver_constants.2) (by decide +kernel)

open Slots.Level5 in
theorem level5_cheap : CheapAttackers level5 (2 ^ 340) (2 ^ 18) (2 ^ 38) 272 (Cca.cheapRate level5.scheme
    level5.constants ⟨1 / 1000, 105 / 1000, 894 / 1000, 2 ^ 22, by decide +kernel⟩ 11430000 10390000
    (2 ^ 340) (2 ^ 18) (2 ^ 38) 272) :=
  have sampler : SamplerFits level5 (1 / 239) := by decide +kernel
  cheapAttackers _ (fun admissible => (real_keys
      (decoder_finds_message admissible level5_decodable sampler (by decide)) rejection sampler
      (by decide +kernel)).2)
    (square_root_bound solver_constants.1) (square_root_bound solver_constants.2) (by decide +kernel)

end ShannonKEM.MainTheorems
