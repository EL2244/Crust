import PerfectCorrectness.Definitions
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Repetition

/-!
# A faulty scheme for one bit, with its coins in view (Remark 7.5(a))

We restrict the given scheme to two plaintexts, and take the receiver's coins as the secret key.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

variable {L : Level} [L.IsStandard]

/-- Encrypt a bit by repeating it throughout the plaintext. -/
theorem FaultyEncryptionExists.one_bit (h : FaultyEncryptionExists L) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), PTime enc p ∧ PTime enc c ∧
      Encryption.IsEfficient E ∧ (∀ᶠ n in atTop, (E n).Correct (1 / 4)) ∧ L fun n => (E n).Hides := by
  obtain ⟨p, s, m, c, E, hm, efficient, correct, hides⟩ := h
  have hm := hm.ptime
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  refine ⟨p, s, c, fun n => ⟨(E n).gen, fun pk x => (E n).enc pk fun _ => x, fun sk y => ((E n).dec sk y).map (· 0)⟩,
    (PSample.pure hk.fst).length, (efficient.enc.call₂ (x' := fun _ _ => 0) .self hk.fst (by ptime)).length,
    ⟨efficient.gen, by efficient [efficient.enc.call₂], by efficient [efficient.dec.call₂]⟩,
    correct.mono fun n correct x => ?_, Level.imp hides (by monotonic) (.of_forall fun n S ε h x x' => h _ _)⟩
  exact (correct fun _ => x).trans' (Law.ex_mono _ fun k => Law.pr_mono _ fun y wrong right => wrong (by simp [right]))

/-- Independent copies make the error negligible. -/
theorem FaultyEncryptionExists.encryptionExists (h : FaultyEncryptionExists L) : EncryptionExists L := by
  obtain ⟨p, s, c, E, hp, hc, efficient, correct, hides⟩ := h.one_bit
  exact .of_noticeable efficient (.const 4) (correct.mono fun n h => ⟨by norm_num, h.mono (by norm_num)⟩) hides

/-- A faulty encryption scheme gives a one-way function (Impagliazzo and Luby). -/
theorem FaultyEncryptionExists.oneWayFunctionExists (h : FaultyEncryptionExists L) : OneWayFunctionExists L :=
  h.encryptionExists.oneWayFunctionExists

/-- An encryption scheme for one bit, as three deterministic algorithms that run in polynomial time. -/
structure BitScheme where
  (senderCoins receiverCoins keySize textSize : ℕ → ℕ)
  publicKey : ∀ l, Str (receiverCoins l) → Str (keySize l)
  encrypt : ∀ l, Str (keySize l) × F2 → Str (senderCoins l) → Str (textSize l)
  decrypt : ∀ l, Str (receiverCoins l) → Str (textSize l) → F2
  ptime_lengths : PTime enc senderCoins ∧ PTime enc receiverCoins ∧ PTime enc keySize ∧ PTime enc textSize
  efficient_publicKey : Efficient publicKey
  efficient_encrypt : Efficient fun l => Function.uncurry (encrypt l)
  efficient_decrypt : Efficient fun l => Function.uncurry (decrypt l)

namespace BitScheme
variable (E : BitScheme) (l : ℕ) (x : F2)

/-- The public key and the ciphertext. -/
def view (r : Str (E.senderCoins l) × Str (E.receiverCoins l)) : Str (E.keySize l) × Str (E.textSize l) :=
  (E.publicKey l r.2, E.encrypt l (E.publicKey l r.2, x) r.1)

/-- The paper's `B_x`: with these coins the receiver gets the wrong bit. -/
def Fails (r : Str (E.senderCoins l)) (r' : Str (E.receiverCoins l)) : Prop :=
  E.decrypt l r' (E.encrypt l (E.publicKey l r', x) r) ≠ x

end BitScheme

/-- The given scheme in this form. -/
theorem FaultyEncryptionExists.exists_bitScheme (h : FaultyEncryptionExists L) : ∃ E : BitScheme,
    (∀ᶠ l in atTop, ∀ x, ((unif (_ × _)).pr fun r => E.Fails l x r.1 r.2) ≤ 1 / 4) ∧
    L fun l S ε => ∀ x x', law (E.view l x) ≈[S, ε] law (E.view l x') := by
  obtain ⟨p, s, c, E, hp, hc, efficient, correct, hides⟩ := h.one_bit
  obtain ⟨r', keys, hr', hkeys, gen_eq⟩ := samplable_iff.1 efficient.gen
  obtain ⟨r, encrypt, hr, hencrypt, enc_eq⟩ := PSample.common (e := enc) (X := fun n => Str (p n) × F2)
    (Z := fun n _ => Str (c n)) (f := fun n p => (E n).enc p.1 p.2) (ppt_iff.1 efficient.enc) (by ptime)
  replace enc_eq (n pk x) : (E n).enc pk x = law (encrypt n (pk, x)) := enc_eq n (pk, x)
  let B : BitScheme := ⟨r, r', p, c, fun n ρ => (keys n ρ).1, encrypt, fun n ρ y => ((E n).dec (keys n ρ).2 y).getD 0,
    ⟨hr, hr', hp, hc⟩, by efficient, by efficient, by efficient [efficient.dec.call₂]⟩
  have view (n x) : law (B.view n x) = (E n).view fun _ => x := by
    simp only [Encryption.view, gen_eq, enc_eq]
    exact law_prod' _
  refine ⟨B, correct.mono fun n correct x => (correct x).trans' ?_, by simp only [view]; exact hides⟩
  simp only [Encryption.error, gen_eq, enc_eq, ← unif_prod_unif, Law.pr_prod']
  exact (unif _).ex_mono fun ρ' => (unif _).pr_mono fun ρ wrong right => wrong (congrArg (Option.getD · 0) right)

end PerfectCorrectness
