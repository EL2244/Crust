import EitherKEM.LWE.Failures
import EitherKEM.Queries.Reprogramming
/-!
# The games of Theorem 11.5, and its first two steps

All the games have one form. The attacker sees a public key and challenges. Her decapsulation oracle finds a *candidate*
for the salt and the message of a ciphertext, encrypts it again and compares. In the real game the candidate is found by
decrypting.

In Steps 0 and 1 we use three times that she cannot find a hash input that she knows nothing about.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
set_option exponentiation.threshold 700

abbrev Core (L : Level) : Type := Bits L.CiphertextPosition₂

/-- What the attacker is shown, apart from the keys. -/
structure Shown (L : Level) (J : ℕ) where
  pk : Bits L.KeyPosition₂
  ζ : Seed
  core : Fin J → Core L

variable {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

section
variable (candidate : Core L → L.Point) (v : Shown L J) (H : L.Hash)

/-- The answer to a decapsulation query. -/
def answer (ct : Core L) : Bits (Unit ⊕ Fin L.κ) :=
  let core := X.relabel v.pk ct
  let again := L.encrypt H v.pk (candidate core)
  if ∃ c, v.core c = core then 0
  else if again.2 = core then 1 ⧺ X.derive H v.pk again.1 core else 0 ⧺ X.derive H v.pk v.ζ core

/-- The keys of the challenges, if they had these pre-keys. -/
def keys (preKey : Fin J → Seed) (c : Fin J) : Key L.code := X.derive H v.pk (preKey c) (v.core c)

def input (key : Fin J → Key L.code) : Bits (Input L.code L.KeyPosition₂ (Fin 320) L.CiphertextPosition₂ J) :=
  v.pk ⧺ v.ζ ⧺ fun p => (X.relabel v.pk (v.core p.1) ⧺ key p.1) p.2

/-- The probability that she accepts. -/
def play (key : Fin J → Key L.code) : ℝ := B.accepts (twoOracles H (answer X candidate v H)) (input X v key)

theorem play_mem_Icc (key) : play X B candidate v H key ∈ Set.Icc 0 1 := (observer B _).isProb _ _

end

/-- What she is shown in the real game, for the salts and messages `x`. -/
def encrypted (sk : L.ExpandedKey) (H : L.Hash) (x : Fin J → L.Point) : Shown L J :=
  ⟨L.publicKey H sk, sk.ζ, fun c => (L.encrypt H (L.publicKey H sk) (x c)).2⟩

/-- The game for a given key, in which her keys are derived either from the true pre-keys or from other strings. -/
def withKey (real : Bool) (sk : L.ExpandedKey) (H : L.Hash) : ℝ :=
  (unif (Fin J → L.Point)).ex fun x => (unif (Fin J → Seed)).ex fun other =>
    play X B (L.decrypt sk) (encrypted sk H x) H <| keys X (encrypted sk H x) H <|
      if real then fun c => (L.encrypt H (L.publicKey H sk) (x c)).1 else other

/-- The game of Definition 9.1. -/
def game (real : Bool) : ℝ := X.lweKEM.game (fun H σ _ => X.lweKEM.ζ H σ) B.accepts real

theorem oracles_eq (H σ) (x : Fin J → L.Point) :
    let sk := L.expand H σ
    X.lweKEM.oracles (h := hashGates) (d := L.d) H σ (fun c => (X.lweKEM.encaps H (L.publicKey H sk) (x c)).1) =
      twoOracles H (answer X (L.decrypt sk) (encrypted sk H x) H) := by
  refine (KEM.oracles_eq ..).trans (congrArg _ (funext fun ct => ?_))
  simp only [X.encaps_eq, X.decaps_eq]
  refine if_congr (exists_congr fun c => Involutive.eq_iff (X.relabel_relabel _)) rfl ?_
  exact apply_ite (fun p : Bits Unit × Key L.code => p.1 ⧺ p.2) ..

theorem game_eq (real : Bool) : game X B real = (unif L.Hash).ex fun H => (unif MasterSeed).ex fun σ =>
    (unif (Fin J → L.Point)).ex fun x => (unif (Fin J → Key L.code)).ex fun random =>
      let sk := L.expand H σ
      play X B (L.decrypt sk) (encrypted sk H x) H fun c =>
        if real then keys X (encrypted sk H x) H (fun c => (L.encrypt H (L.publicKey H sk) (x c)).1) c
        else random c := by
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun σ => Law.ex_congr _ fun x => Law.ex_congr _ fun _ => ?_
  exact congrArg₂ B.accepts (oracles_eq X H σ x) rfl

variable [L.Listed] {α κ : Type}

omit [L.Listed] in
theorem encrypted_write (sk : L.ExpandedKey) (R : Region L.code α κ) (H F) (other : R.domain ≠ 58 ∧ R.domain ≠ 49) :
    encrypted (J := J) sk (R.write H F) = encrypted sk H := by
  unfold encrypted
  rw [Level.publicKey_write _ _ _ other.1, Level.encrypt_write _ _ _ other]

/-- Few among 2^20 random strings of at least 320 bits are equal. -/
theorem rarely_repeats {ι : Type} [Fintype ι] (few : J ≤ 2 ^ 20) (long : 320 ≤ Fintype.card ι) :
    (unif (Fin J → Bits ι)).pr (¬ Injective ·) ≤ 1 / 2 ^ 280 := by
  refine pr_not_injective.trans (le_trans (b := (2 ^ 20) ^ 2 / 2 ^ 320) ?_ (by norm_num))
  rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ J.cast_nonneg (by exact_mod_cast few) 2) (by positivity)
    (pow_le_pow_right₀ one_le_two long)

/-- **Step 0.** In the random game, the keys may as well be derived from uniform pre-keys. -/
theorem preKeys_in_place_of_keys (few : J ≤ 2 ^ 20) (real : Bool) :
    |game X B real - (unif L.Hash).ex fun H => (unif MasterSeed).ex fun σ => withKey X B real (L.expand H σ) H| ≤
      (usage B).notices (1 / 2 ^ 300) + 1 / 2 ^ 280 := by
  rw [game_eq]
  cases real
  case true =>
    simp only [withKey, ite_true, Law.ex_const, sub_self, abs_zero]
    exact add_nonneg (Usage.notices_nonneg _ (by positivity)) (by positivity)
  simp only [withKey, Bool.false_eq_true, ite_false, Law.ex_comm (unif L.Hash) (unif MasterSeed),
    Law.ex_comm (unif L.Hash) (unif (Fin J → L.Point))]
  refine Law.abs_ex_sub_le_const _ fun σ => Law.abs_ex_sub_le_const _ fun x => L.deriveRegion.abs_ex_sub_le fun H => ?_
  unfold keys
  simp (disch := simp) only [Level.expand_write, encrypted_write, X.derive_eq, Region.read_write]
  generalize encrypted (L.expand H σ) H x = v, L.decrypt (L.expand H σ) = candidate
  rw [abs_sub_comm]
  refine (hidden_places (u := usage B) (p := 1 / 2 ^ 300) (unif (Fin J → Seed))
    (fun other c => (other c, X.label v.pk (v.core c))) (by positivity) (fun a => ?_)
    (fun F => play X B candidate v (L.deriveRegion.write H F)) fun key => ?_).trans (add_le_add le_rfl ?_)
  · have one (c : Fin J) : (unif (Fin J → Seed)).pr (· c = a.1) ≤ 1 / 2 ^ 320 :=
      (pr_unif_comp (law_apply (K := fun _ => Seed) c) (· = a.1)).trans_le (by rw [pr_bits_eq, Fintype.card_fin])
    refine (Law.pr_mono _ fun _ => Exists.imp fun _ => congrArg Prod.fst).trans
      ((Law.pr_exists_le_card_mul_const _ one).trans ?_)
    rw [Fintype.card_fin]
    linarith [show (J : ℝ) ≤ 2 ^ 20 by exact_mod_cast few]
  · -- A decapsulation query derives one key.
    refine (observer B _).probes L.deriveRegion H _ (fun ct =>
      let core := X.relabel v.pk ct
      let again := L.encrypt H v.pk (candidate core)
      (if again.2 = core then again.1 else v.ζ, X.label v.pk core)) fun ct F F' same => ?_
    simp (disch := simp) only [answer, Level.encrypt_write, X.derive_eq, Region.read_write] at same ⊢
    split_ifs at same ⊢ <;> simp only [same]
  · exact (Law.pr_mono _ fun _ => mt fun distinct _ _ same => distinct (congrArg Prod.fst same)).trans
      (rarely_repeats few (Fintype.card_fin _).ge)

omit [L.Listed] in
/-- Once the key is expanded, only the attacker's hash queries read the domains 48 and 53. -/
theorem probes_withKey (real sk) (R : Region L.code α κ) (a : α) (H)
    (other : (R.domain ≠ 58 ∧ R.domain ≠ 49) ∧ R.domain ≠ 52) :
    Probes (usage B) fun F => withKey X B real sk (R.write H F) := by
  unfold withKey play keys answer
  simp only [encrypted_write _ R _ _ other.1, Level.encrypt_write _ R _ other.1, Level.publicKey_write _ R _ other.1.1,
    X.derive_write _ R _ other.2]
  exact .ex _ fun _ => .ex _ fun _ => (observer B _).probes R H _ (fun _ => a) fun _ _ _ _ => rfl

/-- **Step 1.** The matrix seed, the secret vectors and ζ may be drawn independently of the hash function. -/
theorem independent_key (real : Bool) :
    |(unif L.Hash).ex (fun H => (unif MasterSeed).ex fun σ => withKey X B real (L.expand H σ) H) -
      (unif Seed).ex fun ζ => (unif Seed).ex fun seed => (L.lwe.sample.iid (Fin L.ℓA)).ex fun e =>
        (unif L.Hash).ex (withKey X B real ⟨seed, e, ζ⟩)| ≤ 2 * (usage B).notices (1 / 2 ^ 300) := by
  have seed := hidden_seed (u := usage B) L.masterRegion
    (fun H out => withKey X B real (L.keyOf (L.keyRegion.read H (out ∘ inl)) (out ∘ inr)) H) fun H out => by
      simp only [L.keyRegion.read_congr (L.masterRegion.agree_write H _ (use := L.keyRegion.domain) (by simp))]
      exact probes_withKey X B real _ _ 0 H (by simp)
  have keySeed := hidden_seed (u := usage B) L.keyRegion
    (fun H out => (unif Seed).ex fun ζ => withKey X B real (L.keyOf out ζ) H)
    fun H out => .ex _ fun ζ => probes_withKey X B real _ _ 0 H (by simp)
  simp only [ex_append (α := Fin 640), elim_comp_inl, elim_comp_inr] at seed
  have drawn : ((unif L.Hash).ex fun H => (unif (Bits (Fin 320 ⊕ L.SamplePosition L.ℓA))).ex fun out =>
      (unif Seed).ex fun ζ => withKey X B real (L.keyOf out ζ) H) = (unif Seed).ex fun ζ => (unif Seed).ex fun seed =>
      (L.lwe.sample.iid (Fin L.ℓA)).ex fun e => (unif L.Hash).ex (withKey X B real ⟨seed, e, ζ⟩) := by
    simp only [Law.ex_comm (unif L.Hash), ← law_vectorsOf]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun ζ => ex_append _
  rw [drawn] at keySeed
  simp only [two_mul, L.expand_eq]
  exact (abs_sub_le ..).trans (add_le_add (seed.trans (Usage.notices_mono _ (by norm_num)))
    (keySeed.trans (Usage.notices_mono _ (by norm_num))))

end EitherKEM.LWE
