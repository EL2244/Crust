import OneKey.Advantage.Main
import OneKey.Known.GenericAttack
import OneKey.Known.IndependentKeys
import OneKey.Known.ManyChains
import OneKey.Known.Slide
import OneKey.Known.TryingKeys
import Shared.LinearAlgebra.Numerical

/-!
# Tests of the definitions

First the cipher and the key schedules, then ciphers that fail the notions of security in the statements, and then chains.
`Game/Advantage` shows that `Adv` is a true supremum and that coins do not help. The theorems show that a distinguisher
cannot cheat, and the attacks in `Known` show that it can do what it should.
-/

namespace OneKey
open Equiv

variable {n r : ℕ}

/-- The recursive definition of the cipher gives the familiar formula. -/
theorem keyAlternating_three (k : Fin 4 → Block n) (P : Fin 3 → Perm (Block n)) (x : Block n) :
    keyAlternating k P x = k 3 + P 2 (k 2 + P 1 (k 1 + P 0 (k 0 + x))) := rfl

/-- Repeating the key is a bijective schedule, so Theorem 1.2 and Table 1 apply to it. -/
theorem repeatedKey_eq_bijectiveSchedule : repeatedKey n r = bijectiveSchedule fun _ => 1 := rfl

/-- A rotation wraps around. -/
theorem rotate_one : ∀ a b c : ZMod 2, ∀ j, rotate 1 ![a, b, c] j = ![b, c, a] j := by decide

/-- For two rounds, the only nonempty sum of round keys that need not be hard to guess is `k₀ + k₂`. -/
theorem isLinkSet_two : ∀ S : Finset (Fin 3), IsLinkSet S ↔ S ≠ ∅ ∧ S ≠ {0, 2} := by
  unfold IsLinkSet
  decide

/-- A repeated key fails the hypothesis of Theorem 1.3, since the sum of the first two round keys is always zero. -/
theorem repeatedKey_has_a_public_sum (hr : 2 ≤ r) :
    ∃ S : Finset (Fin (r + 1)), IsLinkSet S ∧ ((repeatedKey n r).pr fun k => ∑ i ∈ S, k i = 0) = 1 := by
  have ne : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨{0, ⟨1, by omega⟩}, ⟨by simp, fun h => ?_⟩, ?_⟩
  · have := h.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last, Fin.val_zero] at this
    omega
  · exact (unif (Block n)).pr_eq_one fun K => (Finset.sum_pair ne).trans (ZModModule.add_self K)

open Known in
/-- With known round keys, one query of each kind breaks the cipher. -/
theorem known_keys_fall (k : Fin (r + 1) → Block n) : 1 - 1 / 2 ^ n ≤ Adv (Law.pure k) keyAlternating 1 1 := by
  have cheap (x : Block n) : Learnable (ι := Fin r) (fun _ => 1) fun E P => (E x, keyAlternating k P x) :=
    ((Learnable.cipher x).pair (Learnable.encrypt x k id)).mono fun a => by cases a <;> simp
  refine le_trans (le_of_eq ?_) (sub_le_Adv {0} cheap (by simp) (fun E P => ∀ x ∈ ({0} : Finset _), E x = keyAlternating k P x)
    ?_ fun P => pr_predictions_le {0} Function.injective_id _)
  · simp [Law.pr_pure]
  · rintro E P E' P' same explains x hx
    obtain ⟨eq, eq'⟩ := Prod.mk.inj (same x hx)
    exact eq.trans ((explains x hx).trans eq'.symm)

/-- Against few queries, from two rounds on, one key is not as good as many. -/
theorem independent_lt_repeated {q : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q) (few : 80 * q ^ 2 < 2 ^ n) :
    Adv (independentKeys n r) keyAlternating q q < Adv (repeatedKey n r) keyAlternating q q := by
  have room : 4 * q ≤ 2 ^ n := by nlinarith
  have hn : 2 ≤ n := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega : 2 ^ 2 ≤ 2 ^ n)
  refine (independent_keys_are_secure n r q q).trans_lt (lt_of_lt_of_le ?_ (trying_keys_works n r q hn hq (by omega)))
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have few : (80 * q ^ 2 : ℝ) < 2 ^ n := by exact_mod_cast few
  calc (q * (4 * q / 2 ^ n) ^ r : ℝ) ≤ q * (4 * q / 2 ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
          ((div_le_one (by positivity)).2 (by exact_mod_cast room)) hr) pos.le
    _ = q / (5 * 2 ^ n) * (80 * q ^ 2 / 2 ^ n) := by field_simp; ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 few)

/-- A repeated key on 128 bits does not keep the advantage of `2 ^ 99` queries below `1 / 2 ^ 32`. -/
theorem not_withstands_repeatedKey : ¬Withstands (repeatedKey 128 r) 99 (1 / 2 ^ 32) := fun h =>
  absurd ((trying_keys_works 128 r (7 * 2 ^ 96) (by norm_num) (by norm_num) (by norm_num)).trans (h _ (by numerical)))
    (by norm_num)

/-- On long enough blocks Theorem 1.1 separates round numbers. Four rounds with one key withstand `2 ^ 6300` queries on
8192 bits, and three rounds do not, whatever their keys. -/
theorem four_rounds_outlast_three : Withstands (repeatedKey 8192 4) 6300 (1 / 2 ^ 40) ∧
    ∀ keys : Law (Fin (3 + 1) → Block 8192), ¬Withstands keys 6300 (1 / 4) := by
  have exact : ((2 ^ 6300 : ℕ) : ℝ) = (2 : ℝ) ^ (6300 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine ⟨fun q hq => ?_, fun keys h => ?_⟩
  · have fewer : q ≤ 2 ^ 6300 := Nat.cast_le.1 (hq.trans exact.ge)
    exact (Adv_mono fewer fewer).trans ((repeated_key_is_secure 8192 4 _ (by decide) (by decide) Nat.one_le_two_pow).trans
      (by numerical))
  · exact absurd ((Known.generic_attack (m := 2 ^ 6298) id keys (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (h _ exact.le)) (by norm_num)

/-- One key with one permutation and no rotation does not match independent keys. -/
theorem identical_rounds_do_not_match (hr : 2 ≤ r) :
    ¬MatchesIndependentKeys r fun n q => Adv (repeatedKey n r) onePermutation q q := fun h => by
  obtain ⟨A, slide⟩ := identical_rounds_fall
  obtain ⟨C, converts⟩ := h (1 / 2) one_half_pos
  obtain ⟨a, ha⟩ := exists_nat_ge (max A 1)
  have a1 : (1 : ℝ) ≤ a := (le_max_right _ _).trans ha
  have small := (tendsto_pow_const_div_const_pow_of_one_lt (C * 3) one_lt_two).const_mul (64 * (2 ^ C * a) ^ 3 : ℝ)
  rw [mul_zero] at small
  obtain ⟨k, few, hk⟩ := ((small.eventually_lt_const one_pos).and (Filter.eventually_ge_atTop (C + a + 1))).exists
  have wins := (converts (2 * k) (a * 2 ^ k) (by omega) (Nat.mul_pos (by exact_mod_cast a1) (Nat.two_pow_pos k))
    (slide _ r _ (((le_max_left _ _).trans ha).trans (Nat.cast_le.2 (by omega))) (by
      rw [pow_mul', Real.sqrt_sq (by positivity)]
      push_cast
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ha) (by positivity)))).trans
    (independent_keys_are_secure _ r _ _)
  have k1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 * k) ^ C * a := ⟨_, rfl⟩
  have t1 : 1 ≤ t := ht ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) a1
  have cube : 64 * t ^ 3 < 2 ^ k := by
    rw [← mul_div_assoc, div_lt_one (by positivity)] at few
    exact lt_of_eq_of_lt (by rw [ht, pow_mul]; ring) few
  have shape : (((2 * k) ^ C * (a * 2 ^ k) : ℕ) : ℝ) = t * 2 ^ k := by rw [ht]; push_cast; ring
  have ratio : (4 * (t * 2 ^ k) / 2 ^ (2 * k) : ℝ) = 4 * t / 2 ^ k := by rw [pow_mul']; field_simp
  rw [shape, ratio] at wins
  have le : (4 * t / 2 ^ k : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [pow_le_pow_right₀ t1 (by omega : 1 ≤ 3)])
  refine absurd (wins.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) le hr) (by positivity)))
    (not_le.2 ?_)
  calc (t * 2 ^ k * (4 * t / 2 ^ k) ^ 2 : ℝ) = 64 * t ^ 3 / 2 ^ k / 4 := by field_simp; ring
    _ < 1 / 2 := by linarith [(div_lt_one (by positivity : (0 : ℝ) < 2 ^ k)).2 cube]

/-! ## Chains and sum capture -/

open Cryptography Finset

/-- A chain for `K` computes the encryption of its plaintext under `K`. -/
theorem chain_encrypts {D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool} {E : Perm (Block n)}
    {P : Fin r → Perm (Block n)} {K : Block n} {v : Fin (r + 1) → Block n} (h : v ∈ chainsFor D (oracle E P) K) :
    keyAlternating (fun _ => K) P (v 0) = K + v (Fin.last r) := by
  have rounds (i : Fin r) : P i (K + v i.castSucc) = v i.succ := by
    simp only [chainsFor, mem_filter, mem_univ, true_and] at h
    obtain ⟨-, eq⟩ | ⟨-, eq⟩ := h.2 i
    exacts [eq, ((symm_apply_eq (P i)).1 eq).symm]
  clear h D
  induction r with
  | zero => rfl
  | succ r ih =>
    have shorter := ih (P := Fin.init P) (v := Fin.init v) fun i => rounds i.castSucc
    exact congrArg (K + ·) ((congrArg (P (Fin.last r)) shorter).trans (rounds (Fin.last r)))

open Known in
/-- Random queries give most keys a chain once `q ^ (r + 1)` is about `N ^ r`, so the exponent in `FewKeysHaveAChain` is the
right one. -/
theorem most_keys_can_have_a_chain {q : ℕ} (few : q ≤ 2 ^ n) (enough : 16 * (2 * 2 ^ n) ^ r ≤ q ^ (r + 1)) :
    ∃ D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool, IsDistinguisher q q D ∧
      3 / 4 * 2 ^ n ≤ idealWorld.ex fun O => #{K | (chainsFor D O K).Nonempty} := by
  classical
  obtain ⟨text, distinct⟩ : ∃ text : Fin q → Block n, Function.Injective text :=
    (Function.Embedding.nonempty_of_card_le (by simpa using few)).elim fun f => ⟨f, f.injective⟩
  let D (L : Fin r → Fin q → Block n) : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool :=
    askAll (univ.toList.map fun a : Option (Fin r) × Fin q => (a.1, true, a.1.elim text L a.2))
  have asked (L O i l) : (i, true, i.elim text L l) ∈ (D L).asked O := by
    rw [asked_askAll]
    exact List.mem_map.2 ⟨(i, l), mem_toList.2 (mem_univ _), rfl⟩
  have each (ω : World (Option (Fin r)) (Block n)) (K : Block n) :
      3 / 4 ≤ (unif _).pr fun L => (chainsFor (D L) ω.answers K).Nonempty := by
    let v : Fin (r + 1) → Perm (Block n) := Fin.induction 1 fun i w => ω (some i) * (Equiv.addLeft K * w)
    refine (le_pr_many_complete (fun j => Equiv.addLeft K * v j.castSucc) (univ.image text) (t := 1) le_rfl
      (card_block n ▸ few) ?_).trans (Law.pr_mono _ fun L many => ?_)
    · rw [card_image_of_injective _ distinct, card_univ, Fintype.card_fin, card_block, div_pow, mul_div_assoc',
        le_div_iff₀ (by positivity), ← pow_succ']
      exact_mod_cast (by simpa using enough)
    · obtain ⟨x, hx⟩ := card_pos.1 many
      obtain ⟨hx, found⟩ := mem_filter.1 hx
      obtain ⟨l, -, rfl⟩ := mem_image.1 hx
      refine ⟨fun i => v i (text l), ?_⟩
      simp only [chainsFor, mem_filter, mem_univ, true_and]
      refine ⟨⟨_, .inl ⟨asked L _ none l, rfl⟩⟩, fun i => .inl ⟨?_, rfl⟩⟩
      obtain ⟨m, hm⟩ := found i
      exact (show L i m = K + v i.castSucc (text l) from hm) ▸ asked L _ (some i) m
  obtain ⟨L, best⟩ := (unif (Fin r → Fin q → Block n)).exists_ex_le fun L =>
    idealWorld.ex fun O => #{K | (chainsFor (D L) O K).Nonempty}
  refine ⟨D L, Option.forall.1 (show Within (D L) fun _ => q from fun i => (costsAtMost_askAll _ _).mono ?_),
    le_trans ?_ best⟩
  · rw [List.map_map, sum_map_toList, Fintype.sum_prod_type, sum_comm]
    simp
  · simp only [ex_idealWorld]
    rw [Law.ex_comm]
    refine Law.const_le_ex _ fun ω => ?_
    rw [Law.ex_card_filter]
    exact le_trans (by simp [mul_comm]) (sum_le_sum fun K _ => each ω K)

open Known Classical in
/-- Sum capture fails for the identity. A subspace `V` with `q` elements leads to itself in `q²` ways, and Theorem 8.5 allows
about `q³ / N + √(n q³)`. -/
theorem identity_captures {m : ℕ} (le : m ≤ n) :
    ∃ D : QueryAlg (Query Empty (Block n)) (Block n) Bool, IsDistinguisher (2 ^ m) 0 D ∧ ∃ V : Finset (Block n), #V = 2 ^ m ∧
      2 ^ m * 2 ^ m ≤ #{(k, a, u, v, b) : Block n × Block n × Block n × Block n × Block n |
        a ∈ V ∧ Learns D (oracle 1 Empty.elim) none u v ∧ b ∈ V ∧ k + a = u ∧ k + v = b} := by
  obtain ⟨pad, injective⟩ : ∃ pad : Block m →+ Block n, Function.Injective pad :=
    ⟨Function.ExtendByZero.hom _ (Fin.castLE le), Function.extend_injective (Fin.castLE_injective le) _⟩
  refine ⟨askAll (univ.toList.map fun a => (none, true, pad a)), ⟨(costsAtMost_askAll _ _).mono ?_, nofun⟩, univ.image pad,
    by simp [card_image_of_injective _ injective], le_trans (b := #(univ : Finset (Block m × Block m))) (by simp) ?_⟩
  · rw [List.map_map, sum_map_toList]
    simp
  refine card_le_card_of_injOn (fun t => (pad t.2 - pad t.1, pad t.1, pad t.2, pad t.2, pad t.2 - pad t.1 + pad t.2))
    (fun t _ => mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ (mem_univ _), .inl ⟨?_, rfl⟩, ?_, sub_add_cancel _ _, rfl⟩)
    fun t _ t' _ eq => Prod.ext (injective (congrArg (·.2.1) eq)) (injective (congrArg (·.2.2.1) eq))
  · rw [asked_askAll]
    exact List.mem_map.2 ⟨t.2, mem_toList.2 (mem_univ _), rfl⟩
  · rw [← map_sub, ← map_add]
    exact mem_image_of_mem _ (mem_univ _)

end OneKey
