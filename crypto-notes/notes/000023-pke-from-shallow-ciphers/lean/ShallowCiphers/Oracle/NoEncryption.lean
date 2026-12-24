import ShallowCiphers.Background.Basic
import ShallowCiphers.Definitions.Oracle
import Shared.Cryptography.ExtraGates.Rules

/-! # Without key agreement there is no encryption

Bob sends a public key, and Alice replies with an encryption of a random bit. An eavesdropper on this protocol is an
attacker on the scheme. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

section
variable {m : ℕ} (publicKey : Str m → Str m) (enc : Str m × F2 × Str m → Str m) (dec : Str m × Str m → F2)

/-- Alice speaks first, so she begins with an empty message. The bit that she sends is her first coin. -/
def sendABit : Protocol (Str (m + 1)) (Str (m + 1)) (Str (m + 1)) F2 where
  secretA := unif _
  secretB := unif _
  messages := 3
  sayA a seen := if seen.length = 0 then 0 else Fin.cons 0 (enc (Fin.tail (seen.getD 1 0), a 0, Fin.tail a))
  sayB b _ := Fin.cons 0 (publicKey (Fin.tail b))
  keyA a _ := a 0
  keyB b seen := dec (Fin.tail b, Fin.tail (seen.getD 2 0))

namespace sendABit

/-- The three messages, as a function of the public key and the ciphertext. -/
def messages (p : Str m × Str m) : Fin 3 → Str (m + 1) := ![0, Fin.cons 0 p.1, Fin.cons 0 p.2]

theorem isProj_messages : IsProj (messages (m := m)) :=
  .vecCons (.const _) (.vecCons (.cons (.const _) IsProj.id.fst) (.vecCons (.cons (.const _) IsProj.id.snd) (.const _)))

/-- The secret key, the bit and the coins of the encryption are uniform. -/
theorem pr_coins (E : Str m × F2 × Str m → Prop) : (unif _).pr E =
    (unif (Str (m + 1))).ex fun a => (unif (Str (m + 1))).pr fun b => E (Fin.tail b, a 0, Fin.tail a) := by
  let secrets : Str (m + 1) × Str (m + 1) →+ Str m × F2 × Str m :=
    .mk' (fun p => (Fin.tail p.2, p.1 0, Fin.tail p.1)) fun _ _ => rfl
  rw [← law_of_surjective secrets fun (k, b, r) => ⟨(Fin.cons b r, Fin.cons 0 k), rfl⟩]
  exact pr_unif_prod fun p => E (secrets p)

theorem error_eq : (sendABit publicKey enc dec).error =
    (1 : ℝ) - (unif (Str m × F2 × Str m)).pr fun (k, b, r) => dec (k, enc (publicKey k, b, r)) = b := by
  rw [← Law.pr_not, pr_coins]
  refine Law.ex_congr _ fun a => Law.pr_congr _ fun b => ?_
  simp [sendABit, Protocol.transcript, Protocol.history, Protocol.next, eq_comm]

theorem pr_missed (eve : (Fin 3 → Str (m + 1)) → F2) :
    (sendABit publicKey enc dec).session.pr (fun (seen, key) => eve seen ≠ key) =
      (1 : ℝ) - (unif _).pr fun (k, b, r) => eve (messages (publicKey k, enc (publicKey k, b, r))) = b := by
  rw [← Law.pr_not, pr_coins]
  refine Law.ex_congr (unif (Str (m + 1))) fun a => Law.pr_congr (unif (Str (m + 1))) fun b => ?_
  refine iff_of_eq (congrArg (eve · ≠ a 0) (funext fun i : Fin 3 => ?_))
  fin_cases i <;> simp [sendABit, messages, Protocol.view, Protocol.history, Protocol.next]

variable {publicKey enc dec}

theorem runs {O : Oracle} (large : 2 ≤ m) (keySize : O.HasCirc publicKey m) (encSize : O.HasCirc enc m)
    (decSize : O.HasCirc dec m) : O.Runs (sendABit publicKey enc dec) := by
  have read (i j : ℕ) : IsProj fun view : Str (m + 1) × (Fin i → Str (m + 1)) => (List.ofFn view.2).getD j 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, apply_dite (Option.getD · (0 : Str (m + 1))),
      Option.getD_some, Option.getD_none]
    fun_prop
  have pad : IsProj fun x : Str m => (Fin.cons 0 x : Str (m + 1)) := by fun_prop
  refine ⟨⟨rfl, rfl⟩, Nat.succ_le_succ large, ⟨fun i _ => ?_, fun i _ => ?_⟩, fun i _ => ?_, fun i _ => ?_⟩ <;>
    refine HasCircWith.mono ?_ m.le_succ <;> simp only [sendABit, List.length_ofFn]
  · exact (encSize.comp_proj ((read i 1).tail.prodMk (by fun_prop))).proj_comp (.ite (i = 0) (.const 0) pad)
  · exact (keySize.comp_proj IsProj.id.fst.tail).proj_comp pad
  · exact IsProj.with (by fun_prop)
  · exact decSize.comp_proj (IsProj.id.fst.tail.prodMk (read i 2).tail)

end sendABit
end

theorem Oracle.BreaksAllProtocols.no_encryption {O : Oracle} (broken : O.BreaksAllProtocols) : ¬O.EncryptionExists := by
  intro encryption
  obtain ⟨c, broken⟩ := broken
  have large : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ (m + 1) ^ c ≤ m ^ (c + 1) ∧ 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 10 := by growth
  obtain ⟨m, ⟨publicKey, enc, dec, keySize, encSize, decSize, correct, secure⟩, broken, two, fits, small⟩ :=
    ((encryption (c + 1)).and_eventually (((tendsto_add_atTop_nat 1).eventually broken).and large)).exists
  obtain ⟨eve, eveSize, wins⟩ := broken _ (sendABit.runs two keySize encSize decSize)
  have fails := secure _ ((eveSize.comp_proj sendABit.isProj_messages).mono fits)
  have wins := (sendABit.pr_missed publicKey enc dec eve).symm.trans_lt wins
  rw [sendABit.error_eq] at wins
  linarith

end ShallowCiphers
