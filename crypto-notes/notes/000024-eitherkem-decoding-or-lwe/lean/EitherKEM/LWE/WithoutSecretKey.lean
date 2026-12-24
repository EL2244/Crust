import EitherKEM.LWE.Games
import EitherKEM.LWE.Matrix
import EitherKEM.LWE.Tags
/-!
# Decapsulation without the secret key (Steps 2 and 3 of Theorem 11.5)

We take the paper's two steps in the opposite order. The streams of the challenges are drawn separately, and all other
streams get the message in the tag. After that, decrypting and reading the tag give the same answer, except on a
ciphertext that fails to decrypt. The attacker cannot find such a ciphertext, so the oracle may read the tag.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
set_option exponentiation.threshold 700
variable {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

/-- What the attacker is shown, if the matrix is `A` and the challenges are encrypted with the randomness `r`. -/
def honest (A : L.SquareMatrix) (sk : L.ExpandedKey) (x : Fin J → L.Point) (r : Fin J → Bits L.CoinPosition) :
    Shown L J :=
  ⟨keyFor A sk, sk.ζ, fun c => L.coreOf A (keyFor A sk) (x c) (r c)⟩

variable [L.Listed]

/-- The sender's randomness for one matrix seed, as a function of the salt and the message. -/
def coinsAt (seed : Seed) : Region L.code L.Point L.CoinPosition :=
  L.coinsRegion.comap (Prod.mk seed) fun _ _ same => (Prod.mk.inj same).2

@[simp] theorem coinsAt_domain (seed : Seed) : (coinsAt (L := L) seed).domain = 49 := rfl

theorem matrix_write_coins (seed : Seed) (H F) : L.matrix ((coinsAt seed).write H F) = L.matrix H :=
  Level.matrix_write _ _ _ (by simp)

theorem derive_write_coins (seed : Seed) (H F) : X.derive ((coinsAt seed).write H F) = X.derive H :=
  X.derive_write _ _ _ (by simp)

theorem encrypt_write_coins {seed : Seed} {pk : Bits L.KeyPosition₂} (own : pk ∘ inl = seed) (H F y) :
    L.encrypt ((coinsAt seed).write H F) pk y = (F y ∘ inl, L.coreOf (L.matrix H seed) pk y (F y)) := by
  have read : L.coinsRegion.read ((coinsAt seed).write H F) (seed, y) = F y :=
    congrFun ((coinsAt seed).read_write H F) y
  rw [L.encrypt_eq, own, read, matrix_write_coins]

/-- The hash function with the message in every tag. -/
def retagged (seed : Seed) (Γ : Pads L) (H : L.Hash) : L.Hash :=
  (coinsAt seed).write H fun y => retag Γ y ((coinsAt seed).read H y)

/-- The hash function with the streams `r` for the challenges. -/
def planted (seed : Seed) (x : Fin J → L.Point) (r : Fin J → Bits L.CoinPosition) (H : L.Hash) : L.Hash :=
  (coinsAt seed).write H (extend x r ((coinsAt seed).read H))

theorem δ₂_mem : 0 ≤ L.δ₂ ∧ L.δ₂ < 1 := by
  have mem {y : ℝ} (pos : 0 < y) : 0 ≤ 1 / (2 : ℝ) ^ y ∧ 1 / (2 : ℝ) ^ y < 1 :=
    have := Real.one_lt_rpow one_lt_two pos
    ⟨by positivity, (div_lt_one (by linarith)).2 this⟩
  rcases L.cases with rfl | rfl | rfl <;> exact mem (by norm_num)

variable {sk : L.ExpandedKey} (secret : ∀ i, sk.vectors i ∈ L.lwe.Ω) {x : Fin J → L.Point}
include secret

/-- **Step 2.** With the message in the tag, she cannot tell whether her oracle decrypts or reads the tag. -/
theorem failures_are_not_found (distinct : Injective x) (r) (Γ : Pads L) (H : L.Hash) (key) :
    let v := honest (L.matrix H sk.seed) sk x r
    let hash (F : L.Point → Bits L.CoinPosition) := (coinsAt sk.seed).write H (extend x r fun y => retag Γ y (F y))
    |(unif _).ex (fun F => play X B (L.decrypt sk) v (hash F) key) -
      (unif _).ex fun F => play X B (fromTag Γ) v (hash F) key| ≤ 2 * (usage B).notices L.δ₂ := by
  intro v hash
  refine (observer B _).bad_values_shown (coinsAt sk.seed) H (fun y s => extend x r (fun _ => retag Γ y s) y) _
    δ₂_mem.1 δ₂_mem.2 (decrypt_rarely_fails (L.matrix H sk.seed) secret) (fun F => answer X (L.decrypt sk) v (hash F))
    (fun F => answer X (fromTag Γ) v (hash F)) (fun ct y => y = fromTag Γ (X.relabel v.pk ct))
    (fun _ _ _ h h' => h.trans h'.symm) fun ct F F' agree => ?_
  obtain ⟨same, decrypts⟩ := agree _ rfl
  have derive (F) : X.derive (hash F) = X.derive H := derive_write_coins ..
  have encrypt (F y) : L.encrypt (hash F) v.pk y = _ := encrypt_write_coins (seed := sk.seed) rfl H _ y
  simp only [answer, derive]
  generalize X.relabel v.pk ct = core at same decrypts
  by_cases challenge : ∃ c, v.core c = core
  · rw [ite_eq_left challenge, ite_eq_left challenge]
  -- Any other ciphertext that is accepted has its message in the tag.
  have tagged (y) (accepted : (L.encrypt (hash F) v.pk y).2 = core) :
      L.coreOf (L.matrix H sk.seed) v.pk y (retag Γ y (F y)) = core := by
    rw [encrypt] at accepted
    rwa [extend_apply' _ _ _ fun ⟨c, here⟩ =>
      challenge ⟨c, by rwa [← here, distinct.extend_apply] at accepted⟩] at accepted
  rw [show L.encrypt (hash F') v.pk (fromTag Γ core) = L.encrypt (hash F) v.pk (fromTag Γ core) by
    simp only [encrypt, extend_def, same]]
  by_cases found : L.decrypt sk core = fromTag Γ core
  · rw [found]
  rw [ite_eq_right fun accepted => found ((fromTag_retag ..).symm.trans (congrArg (fromTag Γ) (tagged _ accepted))),
    ite_eq_right fun accepted => found ((congrArg (L.decrypt sk) (tagged _ accepted)).symm.trans (not_not.1 decrypts))]

omit secret in
/-- The game in which the oracle reads the tag. The challenges have the randomness `r`, and the attacker's keys are
derived from `preKey`. -/
def fromTags (sk : L.ExpandedKey) (x : Fin J → L.Point) (r : Fin J → Bits L.CoinPosition) (preKey : Fin J → Seed)
    (Γ : Pads L) (A : L.SquareMatrix) (H : L.Hash) : ℝ :=
  play X B (fromTag Γ) (honest A sk x r) (planted sk.seed x r (retagged sk.seed Γ H))
    (keys X (honest A sk x r) H preKey)

/-- **Steps 2 and 3,** for given challenges. -/
theorem reading_the_tags (distinct : Injective x) (r preKey) :
    |(unif L.Hash).ex (fun H => (unif (L.Point → Bits L.CoinPosition)).ex fun F =>
        let v := honest (L.matrix H sk.seed) sk x r
        play X B (L.decrypt sk) v ((coinsAt sk.seed).write H (extend x r F)) (keys X v H preKey)) -
      (unif (Pads L)).ex fun Γ => (unif L.Hash).ex fun H => fromTags X B sk x r preKey Γ (L.matrix H sk.seed) H| ≤
    1 / 2 ^ 336 + 2 * (usage B).notices L.δ₂ := by
  rw [Law.ex_congr (unif (Pads L)) fun Γ => (coinsAt sk.seed).ex_write _, Law.ex_comm (unif (Pads L))]
  unfold fromTags keys planted retagged
  simp only [Region.read_write, Region.write_write, matrix_write_coins, derive_write_coins]
  refine Law.abs_ex_sub_le_const _ fun H => ?_
  have failures := (unif (Pads L)).abs_ex_sub_le_const fun Γ =>
    failures_are_not_found X B secret distinct r Γ H fun c =>
      X.derive H (honest (L.matrix H sk.seed) sk x r).pk (preKey c) ((honest (L.matrix H sk.seed) sk x r).core c)
  refine (abs_sub_le ..).trans (add_le_add ?_ failures)
  exact tags_look_random (fun F => play X B _ _ ((coinsAt sk.seed).write H (extend x r F)) _) fun _ => play_mem_Icc ..

omit secret in
/-- The game that can be staged without the secret vectors, from their syndromes under a uniform matrix. -/
def staged (real : Bool) (sk : L.ExpandedKey) : ℝ :=
  (unif (Fin J → L.Point)).ex fun x => (unif (Fin J → Seed)).ex fun other =>
  (unif (Fin J → Bits L.CoinPosition)).ex fun r => (unif (Pads L)).ex fun Γ =>
  (unif L.SquareMatrix).ex fun A => (unif (Blocks L)).ex fun T => (unif L.Hash).ex fun H =>
    fromTags X B sk x r (if real then fun c => r c ∘ inl else other) Γ A (programmed sk.seed T A H)

/-- **The game can be staged without the secret key.** -/
theorem without_secret_key (few : J ≤ 2 ^ 20) (real : Bool) :
    |(unif L.Hash).ex (withKey X B real sk) - staged X B real sk| ≤ 2 * (usage B).notices L.δ₂ + 1 / 2 ^ 279 := by
  have nonneg := (usage B).notices_nonneg (δ₂_mem (L := L)).1
  have repeats := rarely_repeats (ι := L.PointPosition) few (by simp)
  unfold withKey
  rw [Law.ex_comm]
  refine (abs_ex_sub_le_of_bad _ (¬ Injective ·) (ε := 1 / 2 ^ 336 + 2 * (usage B).notices L.δ₂ + 1 / 2 ^ 700)
    (by positivity) (fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => play_mem_Icc ..)
    (fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ =>
      ex_mem_Icc fun _ => play_mem_Icc ..)
    fun x distinct => ?_).trans (by linarith)
  replace distinct := not_not.1 distinct
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun other => ?_
  -- Draw the streams of the challenges first.
  refine le_of_eq_of_le (congrArg (|· - _|) ?_) <| Law.abs_ex_sub_le_const _ fun r => (abs_sub_le ..).trans <|
    add_le_add (reading_the_tags X B secret distinct r (if real then fun c => r c ∘ inl else other))
      (Law.abs_ex_sub_le_const _ fun Γ => matrix_can_be_programmed sk.seed _ fun _ _ => play_mem_Icc ..)
  rw [(coinsAt sk.seed).ex_write, Law.ex_comm (unif (Fin J → Bits L.CoinPosition))]
  refine Law.ex_congr _ fun H => Eq.trans ?_ ((ex_plant distinct fun F r =>
    play X B (L.decrypt sk) (honest (L.matrix H sk.seed) sk x r) ((coinsAt sk.seed).write H F)
      (keys X (honest (L.matrix H sk.seed) sk x r) H (if real then fun c => r c ∘ inl else other))).trans
    (Law.ex_comm ..))
  unfold keys encrypted
  have publicKey (F) : L.publicKey ((coinsAt sk.seed).write H F) sk = keyFor (L.matrix H sk.seed) sk := by
    rw [Level.publicKey, matrix_write_coins, keyFor]
  simp only [publicKey, derive_write_coins, encrypt_write_coins (pk := keyFor _ sk) (seed := sk.seed) rfl]
  rfl

end EitherKEM.LWE
