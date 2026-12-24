import WhiteBox.Protocols
import WhiteBox.Protocols.ErrorFree
import WhiteBox.Separation.Break
import WhiteBox.Separation.PublicKeys
import WhiteBox.Separation.Survive

/-!
# Obfuscation gives no black-box proof (Section 8)

We build a one-way function and an obfuscator from a random oracle (`Separation/Oracle`), and give the adversary a helper
with unlimited time. Shown the program of a table cipher, the helper picks a strategy for the eavesdropper that is nearly
the best one against all keys that agree with the program.

A cipher is a bijection at every stage, so no key can steer its encryptions toward one hidden point of the oracle. The
helper chooses with a little noise, and therefore its answer hardly depends on such a point. That makes it useless against
the two primitives, since each of their games is a question about one hidden point.

* **Part (a)** of Theorem 8.2 is `Helper.exists_oracles`, and holds for every insensitive helper. An adversary that consults
  the helper is itself insensitive (`Stable`, Lemma 8.5). So it can neither invert `f` (`OneWay`) nor win the
  indistinguishability game (`Hybrid`, `Advantage`), on average over the oracles (Lemma 8.6). Then one pair of oracles
  defeats all adversaries (`Survive`).
* **Part (b)** is in `Separation/Break`. It defines the helper, shows that it is insensitive and rarely fails (Lemmas 8.4,
  8.7 and 8.8), and concludes that no generator is secure.

Corollary 8.1 also uses `Separation/PublicKeys` and `Protocols/ErrorFree`.
-/

namespace WhiteBox
open Complexity Separation

/-- The oracles of Theorem 8.2. The function `f` is even a pseudorandom generator, and the helper can also answer for any
given oracle `X`. -/
theorem exists_separating_oracles (X : Oracle) : ∃ (Γ : ObfuscationOracle) (B : Oracle), PolyTimeWith B X ∧
    Γ.Withstands B ∧ Γ.IsPseudorandom B ∧ ¬(Setting.oracles Γ.oracle B).HasGenerator := by
  obtain ⟨Γ, B, withstands, pseudorandom, useful⟩ := (Break.helper X).exists_oracles
    (Sum.elim Break.failure fun (z : BitString) _ _ B => if B none z = X z then 0 else 1)
  have holds (z : BitString) : X z = breakOracle B (encode ((none : Option Break.Cell), z)) := by
    by_contra differ
    rw [breakOracle_encode] at differ
    simpa [Ne.symm differ] using useful (.inr z) (Break.helper_holds X z) 0
  exact ⟨Γ, breakOracle B,
    OTime.polyTimeWith (Oracle.reducesTo_of_ptime _ ((PTime.const _).pair PTime.self).encode holds), withstands,
    pseudorandom, Break.no_generator_is_secure fun D => useful (.inl D) (Break.helper_rarely_fails X D)⟩

/-- **Theorem 8.2.** -/
theorem obfuscation_without_key_hiding : ObfuscationWithoutKeyHiding :=
  let ⟨Γ, B, _, withstands, _, noGenerator⟩ := exists_separating_oracles fun _ => false
  ⟨Γ, B, withstands, noGenerator⟩

/-- **Corollary 8.3.** -/
theorem no_black_box_construction : NoBlackBoxConstruction := fun construction => by
  obtain ⟨Γ, B, withstands, noGenerator⟩ := obfuscation_without_key_hiding
  obtain ⟨p, G, secure⟩ := construction Γ
  exact noGenerator ⟨p, G, secure B withstands⟩

/-- **Corollary 8.1 for fully black-box constructions.** The same oracles allow encryption and oblivious transfer. -/
theorem public_keys_without_key_hiding : PublicKeysWithoutKeyHiding := fun X => by
  obtain ⟨Γ, B, answers, withstands, pseudorandom, noGenerator⟩ := exists_separating_oracles X
  obtain ⟨_, _, _, T, transfers, exact, -⟩ := withstands.perfectly_correct_transfer pseudorandom
  exact ⟨Γ, B, answers, withstands, pseudorandom, withstands.hasOneWayFunction,
    withstands.perfectly_correct_encryption pseudorandom, ⟨_, _, _, T, transfers, exact⟩, noGenerator⟩

/-- **Corollary 8.1 for relativizing constructions.** Theorem 5.1 holds relative to every oracle, and error-free
encryption removes the error of its oblivious transfer. -/
theorem no_relativizing_construction : NoRelativizingConstruction := by
  constructor
  · refine fun ⟨O, oneWay, noKeyAgreement⟩ => ⟨O, oneWay, fun ⟨p, G, efficient, secure⟩ => ?_⟩
    obtain ⟨_, _, _, KA, agrees, -⟩ := key_agreement_from_generator _ p G efficient secure
    exact noKeyAgreement ⟨_, _, _, KA, agrees⟩
  · refine fun ⟨O, encryption, noTransfer⟩ => ⟨O, encryption, fun ⟨p, G, efficient, secure⟩ => ?_⟩
    obtain ⟨_, _, _, E, encrypts, exact⟩ := encryption
    exact noTransfer (exists_errorFree_transfer efficient secure encrypts exact)

end WhiteBox
