import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.LongTag
import ShannonKEM.GeneralForm.Transform
import ShannonKEM.Specification.EncryptionCircuit.Relabel
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.BadEvents
import ShannonKEM.Background.KeepTactic
/-! This file carries a bound on the failure probability over to keys and ciphertexts that are
derived by hashing, for any fixed key seed, salt and message. The main result, `whole_mean`, bounds
the probability of a decryption failure, over the hash function, by `δ + share`, given nonnegative
failure bounds for the individual keys that average at most `δ` and hold except with probability at
most `share` over the key. The file also bounds the probability that another message has the same
tag (`shared`), and shows that outside these two events decapsulation returns the sender's shared
key (`agrees`). -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm : ℕ}
attribute [local irreducible] avg
/-- A stream of the use `d` is uniform, and independent of everything that reads the hash function
only at other uses. -/
theorem fresh (d n : ℕ) (a : Bytes40) (v : SaltAndMessage lm → Bit) (hd : d < 256) (hn : n < 2 ^ 56) (f : Hash lm → (Fin n → Block) → ℚ)
    (inv : ∀ H H' : Hash lm, (∀ d' j a u v, d' < 256 ∧ d ≠ d' → j < 2 ^ 56 → H' (hashInput d' j a u v) = H (hashInput d' j a u v)) → ∀ z, f H' z = f H z) :
    (avg fun H => f H (hashStream H d n a v)) = avg fun z => avg fun H => f H z := by
  have inj (i j : Fin n) (y : Sum.elim (streamLabel d i a) v = Sum.elim (streamLabel d j a) v) : i = j :=
    Fin.ext (streamInput_inj ⟨hd, hd⟩ (Nat.lt_trans i.2 hn) (Nat.lt_trans j.2 hn) y).2.1
  refine (avg_extend inj _).trans (Eq.trans (avg_congr fun H => avg_congr fun z => ?_) (avg_comm f))
  refine (congrArg (f _) (funext fun j => extend_on inj H z j)).trans (inv H _ (fun d' j _ _ _ p q => ?_) z)
  exact extend_off (e := fun i : Fin n => Sum.elim (streamLabel d i a) v) (fun i y => p.2 (hashInput_fields_inj (u := fun _ => 0) ⟨hd, p.1⟩ (Nat.lt_trans i.2 hn) q y).1) _ _
/-- Dropping the first of some uniform blocks leaves uniform blocks. -/
theorem tail {n : ℕ} (f : (Fin n → Block) → ℚ) : (avg fun z : Fin (n + 1) → Block => f fun j => z j.succ) = avg f :=
  (avg_cons _).trans (avg_congr fun G => avg_const (f G))
variable {P : Encryption lm} {δ share : ℚ}
/-- For the matrix `A`, the masks `g` and the coins `c`, decryption does not return `m`, although only
`m` fits the tag. -/
def bad (P : Encryption lm) (sk : P.Sk) (m : Fin lm → Bit) (A : Fin P.matrixBlocks → Block) (g : Fin P.maskBlocks → Block) (c : Fin P.coinBlocks → Block) : Prop := P.decrypt sk A g (P.encrypt A (P.publicKey A sk) g c m) (· = m) ≠ m
/-- The recipient decodes the honest ciphertext for the salt and message `w` to something other than
that message. -/
def Lost (P : Encryption lm) (H : Hash lm) (seed : Bytes40) (sk : P.Sk) (w : SaltAndMessage lm → Bit) : Prop := bad P sk (w ∘ inr) (P.matrix H seed) (P.masks H (tag (P.coins H seed w 0))) fun j => P.coins H seed w j.succ
/-- Another message, hashed with the same salt, has the same tag as the message in `w`. -/
def Shared (P : Encryption lm) (H : Hash lm) (seed : Bytes40) (w : SaltAndMessage lm → Bit) : Prop := ∃ μ, μ ≠ w ∘ inr ∧ tag (P.coins H seed w 0) = tag (P.coins H seed (Sum.elim (w ∘ inl) μ) 0)
/-- Outside these two events, the recipient accepts the honest ciphertext and finds its pre-key. -/
theorem opens {H seed sk w} (q : ¬ (Lost P H seed sk w ∨ Shared P H seed w)) :
    P.decryptAndCheck H seed sk (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) = fun o => o.elim 1 (first40 (P.coins H seed w 0)) := by
  have e := decrypt_eq_of_unique_tag P (fun _ : Fin 1 => seed) (fun _ => sk) (H := H) (H' := unchained P.chainLength H) (u := 0) (y := P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) rfl (congrArg (fun y => tag (H y)) addChainSum_streamLabel)
    fun v => q (v.imp_right fun ⟨μ, a, b⟩ => ⟨μ, a, b.trans (congrArg (fun y => tag (H y)) addChainSum_streamLabel)⟩)
  rw [(direct_scheme_unchained P H).2.2.2.2.1] at e
  simp only [Encryption.decryptAndCheck, e, ite_true]
/-- For a fixed key, the hash function supplies uniform masks and coins. So a failure bound for every
matrix also bounds the probability over the hash function. -/
theorem oneKey (ok : CountersFit P) (seed : Bytes40) (sk : P.Sk) (w : SaltAndMessage lm → Bit) (good : ∀ A, P.failureProb sk A (w ∘ inr) ≤ δ) : (Pr fun H => Lost P H seed sk w) ≤ δ := by
  simp only [Lost]
  rw [Pr, avg_unchained P.chainLength]
  simp only [fun H => (real_scheme_unchained P H).1, fun H => (direct_scheme_unchained P H).2.1, show ∀ H, P.matrix (unchained P.chainLength H) seed = P.matrix H seed from fun H => funext fun j =>
    unchained_of_not_hasUse fun z => absurd ((hasUse_hashInput (v := fun _ => 0) (by decide)).1 z) (by decide)]
  have a := fresh 5 (P.coinBlocks + 1) seed w (by decide) ok.2.2 (fun H z => ind (bad P sk (w ∘ inr) (P.matrix H seed) (P.masks H (tag (z 0))) fun j => z j.succ)) fun H H' q z => by
    rw [show P.matrix H' seed = P.matrix H seed from funext fun j => q 1 _ _ _ _ (by decide) (ok.1.1 j), show P.masks H' _ = P.masks H _ from funext fun j => q 2 _ _ _ _ (by decide) (Nat.lt_trans j.2 ok.2.1)]
  have b (t c) : (avg fun H => ind (bad P sk (w ∘ inr) (P.matrix H seed) (P.masks H t) c)) = avg fun g => avg fun H => ind (bad P sk (w ∘ inr) (P.matrix H seed) g c) :=
    fresh 2 P.maskBlocks _ _ (by decide) ok.2.1 (fun H g => ind (bad P sk (w ∘ inr) (P.matrix H seed) g c)) fun H H' q z => by
      rw [show P.matrix H' seed = P.matrix H seed from funext fun j => q 1 _ _ _ _ (by decide) (ok.1.1 j)]
  refine Rat.le_trans (le_of_eq (a.trans ((avg_congr fun z => b _ _).trans (tail fun c => avg fun g => avg fun H => ind (bad P sk (w ∘ inr) (P.matrix H seed) g c))))) ?_
  exact Rat.le_trans (le_of_eq ((avg_comm _).trans ((avg_congr fun g => avg_comm _).trans (avg_comm _)))) (avg_le_const fun H => good _)
/-- This failure bound holds for every key seed (given by `a` and `b`) and every
salt and message `w`. The probability is over the hash function `H`. -/
theorem whole_mean {n : ℕ} (ok : CountersFit P) (hn : n + 1 < 2 ^ 56) (φ : (Fin n → Block) → P.Sk) (D : (Fin n → Block) → ℚ) (D0 : ∀ x, 0 ≤ D x) (aD : avg D ≤ δ) (s : (Pr fun x => ∃ A m, D x < P.failureProb (φ x) A m) ≤ share) (a : Bytes40) (b w : SaltAndMessage lm → Bit) :
    (Pr fun H => Lost P H (first40 (hashStream H 4 (n + 1) a b 0)) (φ fun j => hashStream H 4 (n + 1) a b j.succ) w) ≤ δ + share := by
  have x := fresh 4 (n + 1) a b (by decide) hn (fun H x => ind (Lost P H (first40 (x 0)) (φ fun j => x j.succ) w)) fun H H' q z => by
    obtain ⟨i1, i2, -⟩ := scheme_eq_of_hash_agree ok fun d j a u v x y => q d j a u v (by omega) y
    rw [Lost, Lost, i1, i2, show P.masks H' _ = P.masks H _ from funext fun j => q 2 _ _ _ _ (by decide) (Nat.lt_trans j.2 ok.2.1)]
  have y (δ : ℚ) (δ0 : 0 ≤ δ) (seed sk) : (Pr fun H => Lost P H seed sk w) ≤ δ + ind (∃ A m, δ < P.failureProb sk A m) := by
    by_cases v : ∃ A m, δ < P.failureProb sk A m
    · rw [ind_pos v]; exact Rat.le_trans (avg_le_const fun _ => ind_le_one _) (Rat.le_trans (le_of_eq (Rat.zero_add 1).symm) (Rat.add_le_add_right.2 δ0))
    · rw [ind_neg v, Rat.add_zero]; exact oneKey ok _ _ _ fun A => Rat.not_lt.1 fun l => v ⟨A, _, l⟩
  refine Rat.le_trans (le_of_eq x) (Rat.le_trans (avg_le fun x => y _ (D0 fun j => x j.succ) _ _) (Rat.le_trans (le_of_eq (tail fun x => D x + ind (∃ A m, D x < P.failureProb (φ x) A m))) ?_))
  rw [avg_add]; exact Rat.le_trans (Rat.add_le_add_left.2 s) (Rat.add_le_add_right.2 aD)
/-- Each other message has the same first 768 bits of the tag with probability at most 2^-768. -/
theorem shared {n : ℕ} (ok : CountersFit P) (hn : n + 1 < 2 ^ 56) (a : Bytes40) (b w : SaltAndMessage lm → Bit) : (Pr fun H => Shared P H (first40 (hashStream H 4 (n + 1) a b 0)) w) ≤ ((2 : ℚ) ^ 768)⁻¹ * (Nat.card (Fin lm → Bit) : ℚ) := by
  have x := fresh 4 (n + 1) a b (by decide) hn (fun H x => ind (Shared P H (first40 (x 0)) w)) fun H H' q z => by
    simp only [Shared, (scheme_eq_of_hash_agree ok fun d j a u v x => q d j a u v (by omega)).2.1]
  refine Rat.le_trans (le_of_eq x) (avg_le_const fun x => ?_)
  rw [avg_unchained P.chainLength]
  simp only [Shared, fun H => (real_scheme_unchained P H).1]
  refine union _ (fun _ => id) fun μ => ?_
  by_cases e : μ = w ∘ inr
  · exact avg_le_const fun _ => Rat.le_trans (le_of_eq (ind_neg fun y => y.1 e)) (cast_card_bits 768 ▸ card_inv_nonneg)
  · refine Rat.le_trans (avg_le fun H => ind_le And.right) (Pr_tag_eq_le (Sum.elim (streamLabel 5 0 (first40 (x 0))) w) (fun H => tag (H (Sum.elim (streamLabel 5 0 (first40 (x 0))) (Sum.elim (w ∘ inl) μ))))
      fun H z => ?_)
    rw [Function.update_of_ne]
    exact fun y => e (congrArg (· ∘ inr) (Sum.elim_eq_iff.1 y).2 :)
/-- Unless the message is decoded wrongly (`Lost`) or another message has the same tag (`Shared`),
decapsulation returns the sender's shared key. -/
theorem agrees {dig H seed sk w} (z : Bytes40) (q : ¬ (Lost P H seed sk w ∨ Shared P H seed w)) : P.decaps dig H seed sk z False (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) =
    P.sharedKey dig H seed (P.publicKey (P.matrix H seed) sk) (first40 (P.coins H seed w 0)) (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) := by
  rw [Encryption.decaps, opens q, ite_eq_left ⟨id, rfl⟩]; rfl
/-- The same, with Relabel applied by both parties. -/
theorem agrees' [P.RelabelPositions] {dig : P.Digest} {H seed sk w s pk} (z : Bytes40) (q : ¬ (Lost P H seed sk w ∨ Shared P H seed w)) : P.decaps dig H seed sk z False (dig.relabel s pk (dig.relabel s pk (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w))) =
    P.sharedKey dig H seed (P.publicKey (P.matrix H seed) sk) (first40 (P.coins H seed w 0)) (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) := by
  rw [turn_turn]; exact agrees z q
end ShannonKEM.Transform
