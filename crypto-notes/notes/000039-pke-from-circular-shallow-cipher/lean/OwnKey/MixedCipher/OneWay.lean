import OwnKey.Background.WeakPRF
import OwnKey.MixedCipher.KnownPairs
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Monotonic

/-! # The pseudorandom function needs no further assumption

Map a key and 4n plaintexts to these plaintexts and their ciphertexts. The pairs nearly always determine the key up to
two candidates, so whoever inverts this function recovers the key. Hence it is one-way, and any one-way function gives a
pseudorandom function. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Finset

variable {n S T Z : ℕ}

/-- Under the key d, the cipher agrees with P on more than half of all plaintexts. -/
def IsSymmetry (P : Str n → Str n) (d : Str n × Str n) : Prop := 1 / 2 < (unif _).pr fun x => mixedCipher P d x = P x

open Classical in
/-- A permutation has at most two symmetries (d₁, d₂). Indeed, d₂ is 0 or 2^(n-1), and it determines d₁. -/
theorem card_symmetries_le (P : Equiv.Perm (Str n)) : #{d | IsSymmetry P d} ≤ 2 := by
  have meet {E F : Str n → Prop} (hE : 1 / 2 < (unif _).pr E) (hF : 1 / 2 < (unif _).pr F) : ∃ x, E x ∧ F x :=
    (unif _).exists_of_pr_pos (by linarith [(unif _).le_pr_and E F])
  refine (card_le_card_of_injOn (t := {0, 2 ^ n}) (fun d => 2 * num d.2) (fun d member => ?_)
    fun d member e member' same => ?_).trans card_le_two
  · have often : IsSymmetry P d := by simpa using member
    obtain ⟨x, here, there⟩ := meet often (often.trans_eq (pr_unif_comp (law_add_right d.1) _).symm)
    rw [mixedCipher, LinearBits.add_add_cancel_right, ← here, mixedCipher] at there
    have own_negative : -residue d.2 = residue d.2 :=
      neg_eq_iff_add_eq_zero.2 (by simpa [add_assoc] using congrArg residue there)
    rw [ZMod.neg_eq_self_iff, ← ZMod.val_eq_zero, val_residue] at own_negative
    simpa using own_negative
  · obtain ⟨x, first, second⟩ := meet (by simpa using member : IsSymmetry P d) (by simpa using member' : IsSymmetry P e)
    have second_eq : d.2 = e.2 := num_injective (by simpa using same)
    rw [← second, mixedCipher, mixedCipher, second_eq] at first
    exact Prod.ext (add_left_cancel (P.injective ((addModEquiv e.2).injective first))) second_eq

/-- Two keys that differ by any other d rarely agree on many random plaintexts. -/
theorem pr_agree_le {P : Str n → Str n} {d : Str n × Str n} (other : ¬IsSymmetry P d) (key : Str n × Str n) (q : ℕ) :
    ((unif (Fin q → Str n)).pr fun x => ∀ i, mixedCipher P (shiftKey d key) (x i) = mixedCipher P key (x i)) ≤
      (1 / 2) ^ q := by
  rw [pr_unif_forall fun x => mixedCipher P (shiftKey d key) x = mixedCipher P key x, Fintype.card_fin]
  refine pow_le_pow_left₀ (Law.pr_nonneg ..) (le_trans ?_ (not_lt.1 other)) q
  rw [← pr_unif_comp (law_add_right key.1) fun x => mixedCipher P d x = P x, shiftKey_comm]
  exact Law.pr_mono _ fun x same => (addModEquiv key.2).injective ((mixedCipher_shiftKey ..).symm.trans same)

/-- The one-way function. -/
def knownPairs (P : Str n → Str n) (p : (Str n × Str n) × (Fin (4 * n) → Str n)) : Fin (4 * n) → Str n × Str n :=
  fun i => (p.2 i, mixedCipher P p.1 (p.2 i))

theorem hasCirc_knownPairs {P : Str n → Str n} (size : HasCirc P T) : HasCirc (knownPairs P) (4 * n * (T + 6 * n)) := by
  have input := IsProj.id (α := (Str n × Str n) × (Fin (4 * n) → Str n))
  have plaintext (i : Fin (4 * n)) := (IsProj.apply i).comp input.snd
  exact (HasCirc.pi_const fun i => (plaintext i).wiring.prodMk
    ((hasCirc_mixedCipher size).comp_proj (input.fst.prodMk (plaintext i)))).mono (by simp)

/-- If key recovery is Z-hard, then the function is inverted with probability at most 3/Z. -/
theorem KeyRecoveryIsHard.oneWay {P : Equiv.Perm (Str n)} (hard : KeyRecoveryIsHard P Z) (fits : S + 8 * n ≤ Z) :
    OneWay (knownPairs P) S (3 / Z) := by
  classical
  intro invert size
  -- The key in a preimage differs from the true one by some d. For a fixed d this is an attack on the cipher.
  have attack (d : Str n × Str n) :
      ((unif _).pr fun p => (shiftKey d).symm (invert (knownPairs P p)).1 = p.1) ≤ 1 / Z := by
    have key := IsProj.id (α := Str n × Str n)
    have undo := (key.fst.wiring.add (IsProj.const (-d.1)).wiring).prodMk
      (hasCirc_subMod key.snd.wiring (IsProj.const d.2).wiring)
    rw [pr_unif_prod]
    exact hard.fewer_pairs (by omega) ((undo.comp (IsProj.id.fst.comp_circ size)).mono (by simp; omega))
  -- So is a blind guess.
  have guess : 1 / (2 ^ n * 2 ^ n) ≤ (1 / Z : ℝ) := by
    have blind := hard (fun _ => 0) (IsProj.const _).hasCirc
    simpa [Law.pr_eq, ex_unif] using blind
  -- If the inverter succeeds, then d is a symmetry, or else the two keys agree on all the plaintexts by chance.
  calc _ ≤ ((unif _).pr fun p => ∃ d ∈ ({d | IsSymmetry P d} : Finset _),
            (shiftKey d).symm (invert (knownPairs P p)).1 = p.1) +
          (unif ((Str n × Str n) × (Fin (4 * n) → Str n))).pr fun p => ∃ d ∈ ({d | ¬IsSymmetry P d} : Finset _),
            ∀ i, mixedCipher P (shiftKey d p.1) (p.2 i) = mixedCipher P p.1 (p.2 i) := by
        refine Law.pr_le_add _ fun p => ?_
        generalize invert (knownPairs P p) = p'
        intro preimage
        obtain ⟨d, differ⟩ := (shiftKey p.1).surjective p'.1
        rw [shiftKey_comm] at differ
        by_cases symmetry : IsSymmetry P d
        · exact .inl ⟨d, by simpa, by rw [← differ, Equiv.symm_apply_apply]⟩
        · refine .inr ⟨d, by simpa, fun i => ?_⟩
          obtain ⟨plaintext, ciphertext⟩ := Prod.mk.inj (congrFun preimage i)
          rwa [plaintext, ← differ] at ciphertext
    _ ≤ 2 * (1 / Z) + 2 ^ n * 2 ^ n * (1 / 2) ^ (4 * n) := by
        refine add_le_add ((Law.pr_exists_mem_le_card_mul _ _ fun d _ => attack d).trans ?_)
          ((Law.pr_exists_mem_le_card_mul _ _ (p := (1 / 2) ^ (4 * n)) fun d other => ?_).trans ?_)
        · gcongr
          exact_mod_cast card_symmetries_le P
        · rw [pr_unif_prod]
          exact Law.ex_le_const _ fun key => pr_agree_le (by simpa using other) key _
        · gcongr
          exact_mod_cast (card_le_univ _).trans_eq (by simp)
    _ ≤ 3 / Z := by
        have : 2 ^ n * 2 ^ n * (1 / 2) ^ (4 * n) = (1 / (2 ^ n * 2 ^ n) : ℝ) := by
          rw [one_div_pow, pow_mul']
          field_simp
        linear_combination guess + this

/-- Hard key recovery gives a weak pseudorandom function of polynomial size, with a polynomial loss. -/
theorem weakPRF_from_key_recovery : ∃ c > 0, ∃ e > 0, ∀ {n T Z : ℕ} {P : Equiv.Perm (Str n)}, HasSize P T → T ^ e ≤ Z →
    KeyRecoveryIsHard P (Z ^ c) → ∃ (l d : ℕ) (f : Str l → Str d → F2),
      l ≤ T ^ e ∧ d ≤ T ^ e ∧ HasCirc (Function.uncurry f) (T ^ e) ∧ IsWeakPRF f Z := by
  obtain ⟨c, from_one_way⟩ := exists_weakPRF_of_oneWay
  refine ⟨5 + c, by omega, 7 * (c + 1), by omega, fun {n T Z P} ⟨two_le, length_le, forward, _⟩ large hard => ?_⟩
  have weaken {a b : ℕ} (le : a ≤ b) : T ^ a ≤ T ^ b := Nat.pow_le_pow_right (by omega) le
  have T_le : T ≤ Z := (Nat.le_self_pow (by omega) T).trans large
  have oneWay : OneWay (knownPairs P) (Z ^ c) (1 / (Z : ℝ) ^ c) := by
    have length_le := length_le.trans T_le
    have two_le := two_le.trans T_le
    have pos : 0 < Z ^ c := by positivity
    rw [pow_add] at hard
    rw [← Nat.cast_pow]
    generalize Z ^ c = S at *
    refine (hard.oneWay (S := S) (by monomial_bound two_le)).mono le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by monomial_bound two_le : 3 * S ≤ Z ^ 5 * S)
  have short : len ((Str n × Str n) × (Fin (4 * n) → Str n)) ≤ T ^ 7 ∧ len (Fin (4 * n) → Str n × Str n) ≤ T ^ 7 := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    constructor <;> monomial_bound two_le
  obtain ⟨l, d, f, seed, point, size, prf⟩ := from_one_way (by monomial_bound two_le) ((weaken (by omega)).trans large)
    short.1 short.2 ((hasCirc_knownPairs forward).mono (by monomial_bound two_le)) oneWay
  have le : (T ^ 7) ^ c ≤ T ^ (7 * (c + 1)) := (pow_mul ..).ge.trans (weaken (by omega))
  exact ⟨l, d, f, seed.trans le, point.trans le, size.mono le, prf⟩

end OwnKey
