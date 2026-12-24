import OwnKey.Background.Blocks
import OwnKey.Background.Distinguishers
import OwnKey.Background.KDM
import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Math.Sizes

/-! # Affine-KDM security cannot be had for free

Every scheme of size T is broken in size 2^O(T), by asking for one more encryption than the key has bits and trying all
keys. A scheme that resists smaller sizes gives a one-way function. So nothing like a one-time pad meets the conclusion
of Theorem 1.3. -/

noncomputable section
namespace OwnKey.SecretKeyScheme
open Complexity Cryptography

variable {T q : ℕ} (S : SecretKeyScheme T)

/-- Some key decrypts the ciphertexts c to w. -/
private def Explains (w : Str q) (c : Fin q → Str S.ciphertextLength) : Prop := ∃ X, w = fun i => S.dec (X, c i)

/-- A circuit tests this by trying every key. -/
private theorem exists_test (w : Str q) :
    ∃ test, HasCirc test (2 ^ S.keyLength * (q * T + 2 * q + 1)) ∧ ∀ c, test c = (1 : F2) ↔ S.Explains w c := by
  have one_key (X : Str S.keyLength) := (IsProj.const w).wiring.decideEq <| HasCirc.pi_const fun i =>
    S.small.2.comp_proj (f := fun c : Fin q → Str S.ciphertextLength => (X, c i)) (by fun_prop)
  exact ⟨_, (HasCirc.decideExists one_key).ofBool.mono (by simp), fun c => by simp [Explains]⟩

/-- Encryptions of w always pass the test. -/
private theorem always_explains (w : Str q) : (S.encryptions fun i _ => w i).pr (S.Explains w) = 1 :=
  (unif (Str S.keyLength × (Fin q → Str S.coins))).pr_eq_one fun p => ⟨p.1, funext fun _ => (S.correct ..).symm⟩

/-- For some w that is one bit longer than the key, encryptions of zeros pass it at most half of the time. -/
private theorem seldom_explains :
    ∃ w : Str (S.keyLength + 1), (S.encryptions fun _ _ => 0).pr (S.Explains w) ≤ 1 / 2 := by
  generalize S.encryptions (fun (_ : Fin (S.keyLength + 1)) _ => 0) = zeros
  let messages := unif (Str (S.keyLength + 1))
  have few_keys (c) : messages.pr (S.Explains · c) ≤ 1 / 2 :=
    (messages.pr_exists_le_card_mul_const fun X => (pr_unif_eq fun i => S.dec (X, c i)).le).trans_eq <| by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
  obtain ⟨w, below_mean⟩ := messages.exists_le_ex fun w => zeros.pr (S.Explains w)
  exact ⟨w, below_mean.trans <|
    (messages.pr_prod' zeros fun p => S.Explains p.1 p.2).trans_le (Law.ex_le_const _ few_keys)⟩

/-- Every scheme of size T is broken in size 2^(8T). -/
theorem keys_can_be_tried : ¬S.AffineKDMSecure ((2 ^ T) ^ 8) := by
  intro secure
  have two : 2 ≤ 2 ^ T := Nat.le_self_pow S.size_pos.ne' 2
  have keys : 2 ^ S.keyLength ≤ 2 ^ T := Nat.pow_le_pow_right two_pos S.short.1
  have T_le : T ≤ 2 ^ T := Nat.lt_two_pow_self.le
  have short : S.keyLength ≤ 2 ^ T := S.short.1.trans T_le
  generalize 2 ^ T = M at *
  obtain ⟨w, seldom⟩ := S.seldom_explains
  obtain ⟨test, size, decides⟩ := S.exists_test w
  have advantage := secure.encryptions (fun i => .const (w i)) (by rw [Fintype.card_fin]; monomial_bound two) test size
  have small : 1 / (M ^ 8 : ℕ) ≤ (1 / 2 ^ 8 : ℝ) := by
    push_cast
    gcongr
    exact_mod_cast two
  simp only [decides, always_explains] at advantage
  linarith [(abs_le.1 advantage).2]

/-- The map from q bits, a key and coins to these bits and their encryptions. -/
def knownMessages (q : ℕ) (p : Str q × Str S.keyLength × (Fin q → Str S.coins)) :
    Str q × (Fin q → Str S.ciphertextLength) :=
  (p.1, fun i => S.enc (p.2.1, p.1 i, p.2.2 i))

theorem hasCirc_knownMessages : HasCirc (S.knownMessages q) (q * T) :=
  (IsProj.id.fst.wiring.prodMk (.pi_const fun i => S.small.1.comp_proj
    (f := fun p : Str q × Str S.keyLength × (Fin q → Str S.coins) => (p.2.1, p.1 i, p.2.2 i)) (by fun_prop))).mono
    (by simp)

/-- A secure scheme gives a one-way function of size polynomial in T. The key in a preimage decrypts the ciphertexts to
the bits, and for encryptions of zeros there is seldom such a key. -/
theorem AffineKDMSecure.oneWay {S : SecretKeyScheme T} {Z Z' t : ℕ} (secure : S.AffineKDMSecure Z)
    (room : Z' + (S.keyLength + t) * (T + 3) ≤ Z) :
    OneWay (S.knownMessages (S.keyLength + t)) Z' (1 / Z + 1 / 2 ^ t) := by
  intro A size
  let Passes (w : Str (S.keyLength + t)) (c : Fin (S.keyLength + t) → Str S.ciphertextLength) : Prop :=
    w = fun i => S.dec ((A (w, c)).2.1, c i)
  have test (w) : HasCirc (fun c => if Passes w c then (1 : F2) else 0) (Z' + (S.keyLength + t) * (T + 2)) := by
    have key : HasCirc (fun c => (A (w, c)).2.1) Z' :=
      IsProj.id.snd.fst.comp_circ (size.comp_proj ((IsProj.const w).prodMk .id))
    have decrypt := key.share (HasCirc.pi_const fun i => S.small.2.comp_proj
      (f := fun p : (Fin (S.keyLength + t) → Str S.ciphertextLength) × Str S.keyLength => (p.2, p.1 i)) (by fun_prop))
    exact ((IsProj.const w).wiring.eqTest decrypt).mono (by simp; linarith)
  have alike (w) := pr_le_of_test
    (secure.encryptions (fun i => .const (w i)) (by rw [Fintype.card_fin]; linarith)) (test w)
  generalize S.encryptions (fun (_ : Fin (S.keyLength + t)) _ => 0) = zeros at alike
  let messages := unif (Str (S.keyLength + t))
  have few_keys (c) : messages.pr (Passes · c) ≤ 1 / 2 ^ t :=
    (messages.pr_mono fun w passes => (⟨_, passes⟩ : ∃ X, w = fun i => S.dec (X, c i))).trans <|
    (messages.pr_exists_le_card_mul_const fun X => (pr_unif_eq fun i => S.dec (X, c i)).le).trans_eq <| by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, pow_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
  calc _ ≤ messages.ex fun w => (S.encryptions fun i _ => w i).pr (Passes w) := by
        rw [pr_unif_prod]
        refine messages.ex_mono fun w => Law.pr_mono (unif _) fun p inverts => funext fun i => ?_
        have bits := congrArg Prod.fst inverts
        have ciphertext := congrFun (congrArg Prod.snd inverts) i
        exact (congrFun bits i).symm.trans ((S.correct ..).symm.trans (congrArg (fun c => S.dec (_, c)) ciphertext))
    _ ≤ messages.ex fun w => zeros.pr (Passes w) + 1 / Z := messages.ex_mono alike
    _ ≤ 1 / Z + 1 / 2 ^ t := by
        rw [Law.ex_add, Law.ex_const, add_comm]
        exact add_le_add le_rfl
          ((messages.pr_prod' zeros fun p => Passes p.1 p.2).trans_le (Law.ex_le_const _ few_keys))

/-- A scheme without coins is broken in linear size. Encryptions of 0 and 1 differ, and two encryptions of 0 do not. -/
theorem coins_are_needed {Z : ℕ} (none : S.coins = 0) (large : 2 * T + 2 ≤ Z) : ¬S.AffineKDMSecure Z := by
  intro secure
  have ciphertext (i : Fin 2) := (IsProj.apply (δ := fun _ : Fin 2 => Str S.ciphertextLength) i).wiring
  have test := ((ciphertext 0).eqTest (ciphertext 1)).mono (t := 2 * T) (by simpa using S.short.2.2)
  have advantage := secure.encryptions (f := fun i _ => ![0, 1] i) (fun i => .const _) (by simpa) _ test
  have real : ((S.encryptions fun (i : Fin 2) _ => ![0, 1] i).pr fun c => (if c 0 = c 1 then 1 else 0 : F2) = 1) = 0 :=
    (unif (Str S.keyLength × (Fin 2 → Str S.coins))).pr_eq_zero fun p => by
      have differ : S.enc (p.1, 0, p.2 0) ≠ S.enc (p.1, 1, p.2 1) := fun same =>
        zero_ne_one ((S.correct p.1 0 _).symm.trans (by rw [same, S.correct]))
      simpa using differ
  have ideal : ((S.encryptions fun (_ : Fin 2) _ => 0).pr fun c => (if c 0 = c 1 then 1 else 0 : F2) = 1) = 1 :=
    (unif (Str S.keyLength × (Fin 2 → Str S.coins))).pr_eq_one fun p =>
      ite_eq_left (congrArg (fun r => S.enc (p.1, 0, r)) (funext fun j => (j.cast none).elim0))
  have small : (1 / Z : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ Z))
  rw [real, ideal] at advantage
  linarith [(abs_le.1 advantage).1]

/-- The one-time pad, with a key of one bit. -/
def oneTimePad : SecretKeyScheme 1 where
  keyLength := 1
  coins := 0
  ciphertextLength := 1
  enc p _ := p.1 0 + p.2.1
  dec p := p.1 0 + p.2 0
  correct X b _ := LinearBits.add_add_cancel_left ..
  short := by omega
  small :=
    have key {X : Type} [Bits X] : HasCirc (fun p : Str 1 × X => p.1 0) 0 := ((IsProj.apply 0).comp IsProj.id.fst).wiring
    ⟨(HasCirc.pi_const fun _ => key.add IsProj.id.snd.fst.wiring).mono (by simp),
      (key.add ((IsProj.apply 0).comp IsProj.id.snd).wiring).mono (by simp)⟩

theorem oneTimePad_is_broken : ¬oneTimePad.AffineKDMSecure 4 := oneTimePad.coins_are_needed rfl le_rfl

end OwnKey.SecretKeyScheme
