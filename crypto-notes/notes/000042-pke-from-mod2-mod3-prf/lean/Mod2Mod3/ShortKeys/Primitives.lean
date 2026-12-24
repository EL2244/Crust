import Mod2Mod3.Prediction.FromPseudorandom
import Mod2Mod3.Prediction.OneBit
import Mod2Mod3.ShortKeys.Basic
import Mod2Mod3.ShortKeys.LowDepth
import Shared.Complexity.Bits.Strings

/-! # Three sources of hard functions with short keys

A weak pseudorandom function is hard to predict, and so are some bit of a block cipher and the decryption map of a secret-key
encryption scheme. -/

namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard Filter Function
open Pke (UpExp LowExp upExp_floor_rpow lowExp_floor_rpow)

variable {d : ℕ} {s s' : ℝ}

/-- Some function of depth d log n, with n key bits and at most n input bits, is mildly unpredictable from uniform inputs. -/
def HardShallowFunction (d : ℕ) (s : ℝ) (n : ℕ) : Prop :=
  ∃ (p : ℕ) (F : Str n → Str p → F2) (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (key : Ω → Str n),
    p ≤ n ∧ HasDepth (uncurry F) (d * Nat.log 2 n) ∧
      MildlyUnpredictable (fun ω => F (key ω)) uniformInputs (sizeBound s n) (1 / n ^ 2)

/-! ## Weak pseudorandom functions -/

theorem hard_of_weakPRF {F : ∀ n, Str n → Str n → F2} (pos : 0 < s') (lt_one : s' < 1) (smaller : s' < s)
    (shallow : ∀ᶠ n : ℕ in atTop, HasDepth (uncurry (F n)) (d * Nat.log 2 n))
    (secure : ∀ᶠ n : ℕ in atTop, WeakPRF (F n) (sizeBound s n) (sizeBound s n) (1 / 4)) :
    ∀ᶠ n : ℕ in atTop, HardShallowFunction d s' n := by
  have up := (upExp_floor_rpow pos.le).add_const pos.le 3
  filter_upwards [shallow, secure, up.eventually_le (lowExp_floor_rpow (pos.trans smaller).le) smaller,
    up.eventually_le .id lt_one, eventually_ge_atTop 3] with n shallow secure room few large
  have eight {k : ℕ} (le : ⌊(n : ℝ) ^ s'⌋₊ + 3 ≤ k) : sizeBound s' n * 8 ≤ 2 ^ k :=
    (pow_add 2 _ 3).ge.trans (Nat.pow_le_pow_right two_pos le)
  have Z_pos : 0 < sizeBound s' n := Nat.two_pow_pos _
  refine ⟨n, F n, Str n, inferInstance, inferInstance, id, le_rfl, shallow,
    (mildlyUnpredictable_of_weakPRF secure (le_trans (by rw [len_F2]; omega) (eight room))).mono le_rfl ?_⟩
  -- The challenge is among the examples with probability at most 1/8.
  have repeats : (sizeBound s' n : ℝ) / Fintype.card (Str n) ≤ 1 / 8 := by
    rw [show Fintype.card (Str n) = 2 ^ n by simp, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast eight few
  have mild : 1 / (n : ℝ) ^ 2 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by norm_cast; nlinarith)
  rw [show (Fintype.card F2 : ℝ) = 2 by simp]
  linarith

/-! ## Block ciphers -/

theorem HasNoLongGaps.exists_lengths {L : Set ℕ} (dense : HasNoLongGaps L) {θ : ℝ} (pos : 0 < θ) :
    ∃ n : ℕ → ℕ, UpExp n θ ∧ LowExp n θ ∧ ∀ᶠ v : ℕ in atTop, n v ∈ L := by
  obtain ⟨y, up, low⟩ := Mod2Mod3.exists_lengths pos
  obtain ⟨n, near⟩ := ((low.tendsto pos).eventually dense).choice
  exact ⟨n, (up.const_mul 2).of_le (near.mono fun _ h => h.2.2), low.of_le (near.mono fun _ h => h.2.1),
    near.mono fun _ h => h.1⟩

/-- For keys of v bits, take a block length a little below v, so that all round keys fit, and a bit of the ciphertext that is
hard to predict. -/
theorem hard_of_block_cipher {L : Set ℕ} {ℓ : ℕ → ℕ} {E : ∀ n, Str (ℓ n) → Str n → Str n} (pos : 0 < s') (smaller : s' < s)
    (dense : HasNoLongGaps L) (short : ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ L → (ℓ n : ℝ) ≤ (n : ℝ) ^ (1 + δ))
    (shallow : ∀ᶠ n : ℕ in atTop, n ∈ L → ∀ i, HasDepth (fun kx => uncurry (E n) kx i) (d * Nat.log 2 n))
    (secure : ∀ᶠ n : ℕ in atTop, n ∈ L → ¬Predictable (E n) {unif (Str n)} (sizeBound s n) (1 / 100)) :
    ∀ᶠ v : ℕ in atTop, HardShallowFunction d s' v := by
  have s_pos := pos.trans smaller
  obtain ⟨θ, θ_gt, θ_lt⟩ := exists_between ((div_lt_one s_pos).2 smaller)
  have θ_pos := (div_pos pos s_pos).trans θ_gt
  obtain ⟨n, up, low, allowed⟩ := dense.exists_lengths θ_pos
  have keys_up := (upExp_floor_rpow (β := 1 + (1 - θ)) (by linarith)).comp up (by linarith) θ_pos.le
  filter_upwards [allowed, (low.tendsto θ_pos).eventually ((short (1 - θ) (by linarith)).and (shallow.and secure)),
    low.eventually_pos, up.eventually_le .id θ_lt, eventually_ge_atTop 100, keys_up.eventually_le .id (by nlinarith),
    ((up.clog.mono pos.le).add (upExp_floor_rpow pos.le)).eventually_le ((lowExp_floor_rpow s_pos.le).comp low s_pos θ_pos)
      ((div_lt_iff₀' s_pos).1 θ_gt)] with v allowed ⟨short, shallow, secure⟩ n_pos n_le large fits room
  generalize n v = n at allowed short shallow secure n_pos n_le fits room
  replace fits : ℓ n ≤ v := (Nat.le_floor (short allowed)).trans fits
  have length : len (Str n) = n := by simp
  have size : len (Str n) * sizeBound s' v ≤ sizeBound s n := by
    rw [length]
    exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two n)).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos room))
  have mild : len (Str n) * (1 / (v : ℝ) ^ 2) ≤ 1 / 100 := by
    have : (n : ℝ) * 100 ≤ v * v := by exact_mod_cast Nat.mul_le_mul n_le large
    rw [length, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Ω, _, _, key, hard⟩ := exists_hard_key (secure allowed)
  obtain ⟨i, hard⟩ := (hard.mono size mild).exists_bit (by rwa [length])
  refine ⟨n, fun k x => E n (resize v (ℓ n) k) x i.1, Ω, ‹_›, ‹_›, fun ω => resize (ℓ n) v (key ω), n_le, ?_, ?_⟩
  · exact ((shallow allowed i.1).comp_proj ((isProj_resize.comp IsProj.id.fst).prodMk IsProj.id.snd)).mono (by gcongr)
  · simp only [resize_resize fits]
    exact hard

/-! ## Secret-key encryption -/

namespace SecretKeyScheme
variable {n c p Z : ℕ} {S : SecretKeyScheme n c}

/-- A known plaintext with its ciphertext is an example of the decryption map. -/
theorem sample_eq {k : Str n} (valid : k ∈ S.key.support) : S.sample k = (S.sample k).map fun e => (e.1, S.dec k e.1) := by
  simp only [sample, Law.bind_map, Law.map_map]
  exact Law.bind_congr _ fun μ => Law.map_congr_support _ fun y honest => by rw [S.correct k valid μ y honest]

/-- So decryption is hard to predict, if the inputs are encryptions of uniform bits. Here g is decryption as a function of the part
of the ciphertext that it needs. -/
theorem Secure.not_predictable (secure : S.Secure Z) {keep : Str c → Str p} {g : Str n → Str p → F2} (free : IsProj keep)
    (same : ∀ k y, g k (keep y) = S.dec k y) : ¬Predictable g Set.univ Z (1 / 4) := by
  rintro ⟨r, A, small, accurate⟩
  let loss (j : Fin (r + 1)) (k : Str n) := predictionError (A j) (g k) ((S.sample k).map fun e => keep e.1)
  -- Fix the best coins j of the predictor.
  obtain ⟨j, best⟩ := (unif (Fin (r + 1))).exists_le_ex fun j => S.key.ex (loss j)
  rw [Law.ex_comm] at best
  replace best := best.trans (Law.ex_le_const _ fun k => accurate _ _ ⟨⟨k, rfl⟩, trivial⟩)
  refine (secure (fun z => A j (fun i => (keep (z.1 i).1, (z.1 i).2), keep z.2)) ((small j).comp_proj (by fun_prop))).not_ge ?_
  calc 3 / 4 ≤ S.key.ex fun k => 1 - loss j k := by rw [Law.ex_sub, Law.ex_const]; linarith
    _ = _ := Law.ex_congr_support _ fun k valid => by
      rw [sample_eq valid]
      simp only [loss, predictionError, Law.iid, Law.pi_map, Law.map_prod_map, Law.pr_map, same, ← Law.pr_not, not_not]

theorem hardShortKey (large : 2 ^ 12 ≤ n) (shallow : HasDepth (uncurry S.dec) (d * Nat.log 2 n))
    (secure : S.Secure (sizeBound s n)) : HardShortKey (d * 24) (2 * d + 1) 2 s n := by
  obtain ⟨p, keep, g, few, free, shallow, same⟩ := shallow.shorten
  refine hardShortKey_of_not_predictable (by omega) (few.trans ?_) (shallow.layered large) fun easy =>
    secure.not_predictable free same (CanLearn.mono easy (fun _ _ => id) le_rfl ?_)
  · rw [pow_mul']
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact one_div_le_one_div_of_le (by norm_num) (by norm_cast; rw [pow_one]; omega)

end SecretKeyScheme
end Mod2Mod3
