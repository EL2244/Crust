import ThreeXors.PuncturedKeys.TwoCiphertexts
import ThreeXors.PublicKeys.Encryption.OneBitScheme

/-! # The scheme of the chain has punctured keys

The receiver evaluates a tree pseudorandom function at the capsule. Its key, punctured at one capsule, opens all the
others. The security proof of the chain (`real_indist_ideal`) already shows that the session key looks uniform next to
this punctured key. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Keys
open Pke.Path

/-- A capsule is the sender's last name, with 3n + 1 blocks of n + 1 bits. -/
abbrev Capsule (n : ℕ) : Type := Blocks (3 * n + 1) (n + 1)

/-- A capsule, the masked message and an authenticator. -/
abbrev Ciphertext (n : ℕ) : Type := (Capsule n × F2) × V n

/-- A capsule, and the co-path to it in the tree of the last key. -/
abbrev PuncturedKey (n : ℕ) : Type := Capsule n × (Fin ((3 * n + 1) * (n + 1)) → V n)

/-- The secret key: the keys of the pseudorandom function and the other coins of key generation. -/
abbrev KeyCoins (n : ℕ) (R₀ R₁ : Type) : Type := (Fin (3 * n + 2) → V n) × Rest n (3 * n) (n + 1) (Session n) R₀ R₁

section OneLength
variable {R₀ E₀ R₁ E₁ : Type} {n : ℕ} (S : Parts n (3 * n) (n + 1) (Session n) R₀ E₀ R₁ E₁)

/-- Replaces the session key in a view of the encapsulation by the two ciphertexts. -/
def encryptBoth (v : Parts.View n (3 * n) (n + 1) (Session n) E₀ E₁) :
    Cca.View (Key (3 * n) E₀ E₁ × PuncturedKey n) (Ciphertext n) :=
  ((v.1, v.2.1, v.2.2.1), fun m => Cca.wrap v.2.1 v.2.2.2 m)

/-- The view with the given capsule and session key. -/
def idealView (p : (KeyCoins n R₀ R₁ × Capsule n) × Session n) :
    Cca.View (Key (3 * n) E₀ E₁ × PuncturedKey n) (Ciphertext n) :=
  encryptBoth (S.challenge p.1.1.1 p.1.1.2 p.1.2 p.2)

/-- The view with the capsule and session key of an honest sender. -/
def realView (x : KeyCoins n R₀ R₁ × V (3 * n + 1)) : Cca.View (Key (3 * n) E₀ E₁ × PuncturedKey n) (Ciphertext n) :=
  idealView S ((x.1, S.kem.capsule (S.kem.key x.1) x.2), S.kem.session (S.kem.key x.1) x.2)

/-- Decrypts with a punctured key. It rejects the capsule at which the key is punctured. -/
def puncturedDecryption (p : PuncturedKey n × Ciphertext n) : F2 × F2 :=
  Cca.unwrap (if p.2.1.1 = p.1.1 then 0 else (1, (S.cutPrf (cut (flat p.1.1) p.1.2 0) p.2.1.1).1.2)) p.2

variable {S}

/-- If the sender's capsule decapsulates correctly, then the real view plays exactly the true challenger. -/
theorem challenger_eq_play {x : KeyCoins n R₀ R₁ × V (3 * n + 1)}
    (correct : S.kem.decap x.1 (S.kem.capsule (S.kem.key x.1) x.2) = (1, S.kem.session (S.kem.key x.1) x.2)) :
    S.kem.system.challenger x = Cca.play (puncturedDecryption S) (realView S x) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun q => (Cca.unwrap_eq correct q).trans ?_))
  refine if_congr .rfl rfl
    (if_congr .rfl rfl (congrArg (Cca.unwrap · q) (ite_congr rfl (fun _ => rfl) fun other => ?_)))
  exact congrArg (fun y => ((1 : F2), y.1.2)) (Parts.cutPrf_cut_leaving (S := S) _ 0 other).symm

/-- The loss of the chain, for perfectly correct encodings. -/
private theorem loss_le_of_exact {ε : ℝ} :
    Parts.loss n (3 * n) (n + 1) ε 0 (1 / 2 ^ n) ≤ 12 * (n + 1) * (ε + 1 / 2 ^ n) :=
  calc _ = 12 * (n + 1) * ε + (3 * n + 5) * (1 / 2 ^ n : ℝ) := by simp only [Parts.loss]; push_cast; ring
    _ ≤ 12 * (n + 1) * ε + 12 * (n + 1) * (1 / 2 ^ n : ℝ) := by gcongr; linarith [n.cast_nonneg (α := ℝ)]
    _ = _ := by ring

/-- That loss also covers the probability 2^-n of an incorrect key, or of a guessed authenticator. -/
private theorem guess_le {ε : ℝ} (nonneg : 0 ≤ ε) : (1 : ℝ) / 2 ^ n ≤ 12 * (n + 1) * (ε + 1 / 2 ^ n) :=
  (le_add_of_nonneg_left nonneg).trans (le_mul_of_one_le_left (by positivity) (by linarith [n.cast_nonneg (α := ℝ)]))

/-- If the parts of the chain are correct and secure, then its scheme has punctured keys. -/
theorem system_punctured [Bits R₀] [AddCommGroup R₀] [LinearBits R₀] [Finite R₀] [Bits R₁] [AddCommGroup R₁]
    [LinearBits R₁] [Finite R₁] [Bits E₀] [Bits E₁] {c w s σ : ℕ} {ε : ℝ} (correct : S.Correct 0) (small : S.Small c)
    (secure : S.Secure σ ε) (size : Cca.HaveSize (realView S) (idealView S) (puncturedDecryption S) w)
    (encrypts : Cca.HasGates (encryptBoth (n := n) (E₀ := E₀) (E₁ := E₁)) w) (room : s * w + w + 2 * c ≤ σ) :
    S.kem.system.Punctured s (12 * (n + 1) * (ε + 1 / 2 ^ n)) := by
  have guess := guess_le (n := n) secure.long.nonneg
  have long : (2 : ℝ) ^ n ≤ 4 * (1 / 2 ^ n) ^ 2 * 2 ^ (3 * n + 1) :=
    (le_mul_of_one_le_left (by positivity) one_le_two).trans (two_mul_two_pow_le (3 * n).le_succ)
  -- The real view of the encapsulation looks like the ideal one, and w gates turn either into a view of the scheme.
  have hidden := Parts.real_indist_ideal secure correct small n.succ_pos room (by positivity) long
  refine Cca.System.punctured_of_views size ?_ ((hidden.map encrypts.hasCirc le_rfl).mono le_rfl loss_le_of_exact) ?_
  · -- The challenger is played exactly, unless the key is one that errs.
    have rare := (pr_unif_fst (Ξ := V (3 * n + 1)) _).trans_le (Parts.kem_correct correct)
    rw [mul_zero, zero_add] at rare
    exact le_trans (Law.pr_mono _ fun x wrong => ⟨x.2, fun right => wrong (challenger_eq_play right)⟩)
      (rare.trans guess)
  · -- For each key and capsule, a uniform session key makes the view ideal.
    rw [law_prod]
    refine .bind _ fun p => (Cca.isIdeal_wrap (T := Fin n) (idealView S (p, 0)).1 p.2).mono ?_
    rwa [Fintype.card_fin]

end OneLength
end Pke.Keys
