import CipherToDecoding.Cipher.Circuits
import CipherToDecoding.Cipher.Family
import CipherToDecoding.Statements
import Shared.Complexity.Boolean.Compose
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.OneWay.Counting
import Shared.LinearAlgebra.Growth
import Shared.Probability.Part
import Shared.Probability.RandomLinear

/-!
# The definitions behave as they should
-/

namespace CipherToDecoding
open Complexity Cryptography Filter Shared

theorem encryption_is_permutation : EncryptionIsPermutation := Cipher.encrypt_bijective

theorem cipher_is_efficient : CipherIsEfficient := fun y E => by
  obtain ⟨c, bounded⟩ := E.exists_bounded
  have poly : PolyBounded (circuitSize c) := .mul (.add (.mul (.const c) .id) (.const 2))
    (.add (.add (.pow .id c) (.mul .id (.mul .id (.add .id (.const 2))))) (.mul (.const 3) .id))
  obtain ⟨d, size⟩ := poly.exists_le_pow
  refine ⟨d, fun i L => ?_⟩
  have size := size (E.member i).n (Nat.le_of_succ_le (E.member i).three_le)
  have encrypt := (bounded i).hasCirc_encryptOn.comp_proj
    (IsProj.id.fst.prodMk ((IsProj.const ((E.member i).entries L)).prodMk IsProj.id.snd))
  exact ⟨(encrypt.mono size).congr fun x => ((E.member i).encryptOn_entries (x.1, L) x.2).symm,
    ((bounded i).hasCirc_decrypt_keyed L).mono size⟩

/-- The simple cipher, as a family with `y = 1`. -/
def simpleFamily : Family 1 where
  member := simpleCipher
  increasing i j h := show 6 * i + 3 < 6 * j + 3 by omega
  no_gaps := (eventually_ge_atTop 6).mono fun x hx => ⟨(x + 2) / 6, by simp only [simpleCipher]; omega⟩
  rounds := ⟨1, fun i => by
    have below := Real.natLog_two_le_logb (6 * i + 3)
    have above := Real.logb_lt_natLog_two_add_one (6 * i + 3)
    simp only [simpleCipher, abs_le]
    constructor <;> linarith⟩
  schedule := ⟨0, fun i f hf => by
    have wires : Shallow 0 (id : Block (simpleCipher i).n → _) :=
      (MapInSizeDepth.wiring Sum.inl).congr fun x j => by cases h : x j <;> simp [h]
    obtain rfl | ⟨_, rfl⟩ := hf <;> exact ⟨wires, wires⟩⟩

theorem simple_cipher_is_family : SimpleCipherIsFamily := ⟨simpleFamily, rfl⟩

theorem key_is_hidden_without_pairs : KeyIsHiddenWithoutPairs := fun E B => by
  refine ⟨1 / 2, by norm_num, .of_forall fun i A _ => ?_⟩
  have empty (ω) : (E i).knownPairs ω 0 = .pure Fin.elim0 := (law_congr fun _ => funext nofun).trans (law_const _)
  simp only [Cipher.keyRecovery, empty, Law.map_pure, Law.bind_pure_comp, Law.pr_map, Law.pr_prod']
  refine Law.ex_le_const _ fun L => ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq _)).trans_le ?_
  have : 2 ^ 1 ≤ Fintype.card (Block (E i).n) := by
    rw [Fintype.card_fun, ZMod.card, ZMod.card]
    exact Nat.pow_le_pow_right two_pos (NeZero.pos (E i).n)
  exact (one_div_le_one_div_of_le two_pos (by exact_mod_cast this)).trans (by norm_num)

/-! ## Examples -/

/-- The matrix that takes `v` to `i ↦ v (i + a)`. -/
def rotation (a : ZMod 9) : GL (ZMod 9) F2 where
  val := .of fun i j => if j = i + a then 1 else 0
  inv := .of fun i j => if i = j + a then 1 else 0
  val_inv := by revert a; decide +kernel
  inv_val := by revert a; decide +kernel

/-- A test vector for the simple cipher on 9 bits, with rotations by 1, 2 and 3 as matrices. By Definition 7.1 the
states are 110110011, 100100111, 110111101 and 010101110. -/
theorem encrypt_example :
    List.ofFn (n := 9) ((simpleCipher 1).encrypt (![1, 0, 1, 1, 0, 0, 0, 1, 0], fun r => rotation (r + 1 : ℕ))
      ![0, 1, 1, 0, 1, 0, 0, 0, 1]) = [1, 0, 1, 1, 0, 1, 1, 0, 1] := by
  decide +kernel

/-- There is a family for every number of rounds. -/
theorem nonempty_family {y : ℝ} (hy : 0 ≤ y) : Nonempty (Family y) := ⟨{
  member i :=
    { simpleCipher i with
      rounds := ⌊y * Real.logb 2 (6 * i + 3 : ℕ)⌋₊ + 1, rounds_pos := Nat.succ_pos _, roundKey _ := .refl _ }
  increasing := simpleFamily.increasing
  no_gaps := simpleFamily.no_gaps
  rounds := ⟨1, fun i => by
    have nonneg : 0 ≤ y * Real.logb 2 (6 * i + 3 : ℕ) :=
      mul_nonneg hy (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ 6 * i + 3)))
    have below := Nat.floor_le nonneg
    have above := Nat.lt_floor_add_one (y * Real.logb 2 (6 * i + 3 : ℕ))
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp only [simpleCipher] <;> rw [Nat.cast_add_one] <;> linarith⟩
  schedule :=
    let ⟨c, shallow⟩ := simpleFamily.schedule
    ⟨c, fun i f hf => by obtain rfl | ⟨_, rfl⟩ := hf <;> exact shallow i _ (.inl rfl)⟩ }⟩

/-- The exponents that Theorem 7.4 needs begin below those that the attack rules out, and the examples of the paper lie
in between. -/
theorem exponents_are_compatible : (∀ y ∈ Set.Ioo (1 / 3 : ℝ) 2, (1 + 2 * y) / 5 < min y ((1 + y) / 3)) ∧
    (0.61 : ℝ) ∈ Set.Ioo ((1 + 2 * 1) / 5) (min 1 ((1 + 1) / 3)) ∧
    (1 / 0.85 + 1 / 0.55 : ℝ) < 3 ∧ (0.55 : ℝ) < min 1 ((1 + 1) / 3) :=
  ⟨fun y ⟨_, _⟩ => lt_min (by linarith) (by linarith), by norm_num, by norm_num, by norm_num⟩

/-- Without errors, decoding is not hard. -/
theorem decoding_without_errors (r : ℕ → ℕ) :
    ¬Polynomially fun N => Unpredictable (syndromeDecoding (r N) (fixedWeight N 0)) := fun hard => by
  obtain ⟨N, hard, two⟩ := ((hard 1).and (eventually_ge_atTop 2)).exists
  have found := hard (fun _ => 0) (IsProj.const _).hasCirc
  rw [Law.pr_eq_one_iff.2 fun p hp => ?_, one_le_div (by positivity)] at found
  · exact absurd (Nat.cast_le_one.1 found) (by simp only [pow_one]; omega)
  · obtain ⟨H, -, hp⟩ := Law.mem_support_bind.1 hp
    obtain ⟨e, he, rfl⟩ := Law.mem_support_map.1 hp
    exact (hammingNorm_eq_zero.1 ((mem_support_fixedWeight N.zero_le).1 he)).symm

open Matrix in
/-- Without errors, Alekhnovich's scheme hides nothing: an encryption of 0 is orthogonal to the first column of the
key. -/
theorem alekhnovich_without_errors : ¬Polynomially fun n => (alekhnovichScheme n 0).Hides := fun hides => by
  obtain ⟨n, hides, large⟩ := ((hides 2).and (eventually_ge_atTop 4)).exists
  let i : Fin (2 * n) := ⟨0, by omega⟩
  let j : Fin n := ⟨0, by omega⟩
  have advantage := hides 0 1 (fun v => v.2 ⬝ᵥ fun r => v.1.1 r j)
    ((hasCirc_dotProduct_of_isProj (by fun_prop) (by fun_prop)).mono (by simp only [Fintype.card_fin]; nlinarith))
  have none : fixedWeight (2 * n) 0 = .pure 0 := Law.ext' fun φ =>
    (Law.ex_congr_support _ fun e he => congrArg φ
      (hammingNorm_eq_zero.1 ((mem_support_fixedWeight (Nat.zero_le _)).1 he))).trans (Law.ex_const _ _)
  simp only [Encryption.view, alekhnovichScheme, none, ite_true, one_ne_zero, ite_false, Law.pr_bind, Law.pr_map,
    Law.ex_bind, Law.ex_map, Law.ex_pure, Law.ex_const, Law.map_pure, add_zero] at advantage
  have zero (A : Matrix (Fin (2 * n)) (Fin n) F2) (b : Str (2 * n)) :
      (((unif _).cond fun y => y ᵥ* A = 0 ∧ y ⬝ᵥ b = 0).ex fun y =>
        (Law.pure y).pr fun y => (y ⬝ᵥ fun r => A r j) = 1) = 0 :=
    (Law.pr_eq_zero_iff (E := fun y => (y ⬝ᵥ fun r => A r j) = 1)).2 fun y dual one => by
      obtain ⟨-, code, -⟩ := (Law.mem_support_cond (Law.pr_pos_iff.2 ⟨0, by simp, by simp⟩)).1 dual
      exact zero_ne_one ((congrFun code j).symm.trans one)
  have one : 1 / 4 ≤ (unif (Matrix (Fin (2 * n)) (Fin n) F2)).ex fun A =>
      (unif (Str (2 * n))).pr fun c => (c ⬝ᵥ fun r => A r j) = 1 := by
    have entry : ((unif (Matrix (Fin (2 * n)) (Fin n) F2)).pr fun A => A i j = 1) = 1 / 2 :=
      (pr_unif_comp (law_apply (K := fun _ => Fin n → F2) i) fun a => a j = 1).trans <| by
        rw [pr_unif_comp (law_apply (K := fun _ => F2) j) (· = 1), pr_unif_eq, ZMod.card, Nat.cast_ofNat]
    refine le_of_eq_of_le (by rw [Law.ex_mul_const, ← Law.pr_eq, entry]; norm_num)
      (Law.ex_mono (φ := fun A => (if A i j = 1 then 1 else 0) * (1 / 2)) _ fun A => ?_)
    split_ifs with h
    · rw [pr_unif_comp (law_dotProduct_left fun e => zero_ne_one ((congrFun e i).symm.trans h)) (· = 1), pr_unif_eq,
        ZMod.card, Nat.cast_ofNat, one_mul]
    · exact (zero_mul _).trans_le (Law.pr_nonneg _ _)
  simp only [zero, Law.ex_const, zero_sub, abs_neg] at advantage
  have small : (1 : ℝ) / (n ^ 2 : ℕ) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by norm_cast; nlinarith)
  linarith [le_abs_self ((unif (Matrix (Fin (2 * n)) (Fin n) F2)).ex fun A =>
    (unif (Str (2 * n))).pr fun c => (c ⬝ᵥ fun r => A r j) = 1)]

end CipherToDecoding
