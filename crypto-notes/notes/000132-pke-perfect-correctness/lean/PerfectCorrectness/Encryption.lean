import PerfectCorrectness.Copies
import PerfectCorrectness.Encryption.LongPlaintexts
import PerfectCorrectness.Encryption.OneBit
import PerfectCorrectness.OneKey

/-!
# Encryption that never fails (Proposition 8.6)

The new scheme encrypts a bit with many copies of the old one and decrypts by majority. Each party takes the coins of all its
copies from one key. The paper treats encryption as an interactive protocol with two messages; here we work on the three
algorithms themselves.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

namespace BitScheme
variable (E : BitScheme) {κ : ℕ → ℕ} (c : SafeCoins κ E.Fails)

/-- The paper's `Π_{λ,h}`. The secret key is the one key `k'` from which the receiver takes all its coins. -/
def byMajority (n : ℕ) : Encryption (Fin (c.copies n) → Str (E.keySize (κ n))) (Str (κ n)) F2
    (Fin (c.copies n) → Str (E.textSize (κ n))) where
  gen := law fun k' => (fun i => E.publicKey (κ n) (c.receiver.coins n k' i), k')
  enc pk x := law fun k i => E.encrypt (κ n) (pk i, x) (c.sender.coins n k i)
  dec k' y := some (majority fun i => E.decrypt (κ n) (c.receiver.coins n k' i) (y i))

/-- **Part (a).** The new scheme runs in polynomial time. -/
theorem byMajority_efficient (hκ : PTime enc κ) : Encryption.IsEfficient (E.byMajority c) := by
  have hN := c.ptime_copies
  constructor <;> dsimp only [byMajority, majority] <;>
    efficient [c.sender.efficient.call, c.receiver.efficient.call, E.efficient_publicKey.call, E.efficient_encrypt.call₂,
      E.efficient_decrypt.call₂]

/-- **Part (b).** Whatever the two keys are, the receiver gets the right bit. -/
theorem byMajority_correct (n : ℕ) : (E.byMajority c n).Correct 0 := fun x =>
  (unif _).ex_le_const fun k' => le_of_eq <| (unif _).pr_eq_zero fun k =>
    not_not.2 (congrArg some (c.majority_right x k k' fun _ => not_not.1))

/-- **Part (c).** The new scheme hides the bit if one copy does. -/
theorem byMajority_hides (hκ : PTime enc κ)
    (hides : Polynomially fun n S ε => ∀ x x', law (E.view (κ n) x) ≈[S, ε] law (E.view (κ n) x')) :
    Polynomially fun n => (E.byMajority c n).Hides := by
  obtain ⟨hm, hm', hp, hc⟩ := E.ptime_lengths
  have efficient : Efficient fun l => Function.uncurry (E.view l) := by
    unfold view
    efficient [E.efficient_publicKey.call, E.efficient_encrypt.call₂]
  have regroup (n x) : ((E.byMajority c n).view fun _ => x) =
      (c.views n (E.view (κ n) x)).map fun v => (fun i => (v i).1, fun i => (v i).2) := by
    rw [SafeCoins.views, law_prod']
    rfl
  refine (c.views_hide efficient hκ hm hm' (by ptime) (by ptime) (fun _ _ _ => True) (by simpa using hides)).imp ?_
  refine .of_forall fun n S ε close x x' => ?_
  rw [regroup, regroup]
  exact (close x x' trivial).map_proj (by fun_prop)

end BitScheme

/-- **A hard function removes the errors of an encryption scheme.** -/
theorem FaultyEncryptionExists.perfect {L : Level} [L.IsStandard] (h : FaultyEncryptionExists L)
    (hard : ∀ b, Nonempty (Parameters L b)) : PerfectEncryptionExists := by
  obtain ⟨E, rare, hides⟩ := h.exists_bitScheme
  obtain ⟨hm, hm', hp, hc⟩ := E.ptime_lengths
  -- Failures are rare and easy to recognize, so there are coins with which they are always a minority.
  obtain ⟨b, safe⟩ := (exists_safeCoins h.oneWayFunctionExists E.Fails hm hm' (by ptime)
    (by unfold BitScheme.Fails; ptime [E.efficient_publicKey.call, E.efficient_encrypt.call₂, E.efficient_decrypt.call₂])
    rare).exists
  obtain ⟨p⟩ := hard b
  obtain ⟨c⟩ := safe p
  have hκ := p.ptime_keyLength
  have hN := c.ptime_copies
  replace hp := hp.pull _ hκ
  replace hc := hc.pull _ hκ
  exact (PerfectKEMExists.of_one_bit (E.byMajority_efficient c hκ) (E.byMajority_correct c)
    (E.byMajority_hides c hκ (p.secure hides (by monotonic)))).perfectEncryptionExists

end PerfectCorrectness
