import WhiteBox.Definitions.Generators
import WhiteBox.Definitions.IdealModel
import WhiteBox.Definitions.Lattice
import WhiteBox.Definitions.Obfuscation
import WhiteBox.Definitions.PublicKey
import WhiteBox.Definitions.Universal

/-!
# The results of the paper

The main theorem needs four files of `Definitions`, which are best read in this order: `Cipher`, `Settings`, `Generators` and
`PublicKey`. Each later heading needs one more. Section 6 is in `Statements/Leakage`.

A statement about every `Setting` holds for uniform adversaries, for circuits, and for uniform adversaries with any oracles.
Lookups may use any of the operations of Section 9.1, of which XOR is one.
-/

namespace WhiteBox
open Complexity Cryptography Filter Generator Matrix

/-! ## The main theorem -/

/-- **Theorem 1.1.** A secure compiler gives public-key encryption and oblivious transfer. -/
def KeyHidingGivesPublicKeys : Prop := ∀ s : Setting, s.HasCompiler → s.HasEncryption ∧ s.HasTransfer

/-- **Theorem 5.1(a).** A secure generator with `L` tables gives key agreement with `2L + 1` messages, which is perfectly
correct if the generator is. -/
def KeyAgreementFromGenerator : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G → IsSecure s G →
    ∃ (r r' m : ℕ → ℕ) (KA : ∀ t, Protocol (Str (r t)) (Str (r' t)) (Str (m t)) F2), IsKeyAgreement s KA ∧
      (∀ t, (KA t).messages = 2 * (p t).L + 1) ∧ ∀ t, (G t).error = 0 → (KA t).error = 0

/-- **Theorem 5.1(b).** It also gives oblivious transfer with `2L + 1` messages, which is perfectly correct if the generator
is. If the access pattern is statistically uniform, then the receiver's bit is statistically hidden. -/
def TransferFromGenerator : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G → IsSecure s G →
    ∃ (r r' m : ℕ → ℕ) (OT : ∀ t, Transfer (r t) (r' t) (m t)), IsTransfer s OT ∧
      (∀ t, (OT t).messages = 2 * (p t).L + 1) ∧ (∀ t μ σ, (G t).error = 0 → ((OT t).run μ σ).error = 0) ∧
      (HasUniformAccess G → ∀ μ, Negligible fun t => statDist ((OT t).senderView μ 0) ((OT t).senderView μ 1))

/-- **Theorem 5.1(c).** A secure compiler gives public-key encryption, which is perfectly correct if the compiler is. -/
def EncryptionFromCompiler : Prop :=
  ∀ (s : Setting) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G → IsSecure s G → (∀ t, (G t).IsCompiler) →
    ∃ (pk sk c : ℕ → ℕ) (E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))), IsEncryption s E ∧
      ∀ t, (G t).error = 0 → (E t).Correct 0

/-! ## Random linear layers make the addresses uniform (`Definitions/Universal`) -/

/-- **Lemma 4.5.** With universal round permutations, the access pattern is close to uniform under all keys at once. -/
def UniversalRoundsSpreadAddresses : Prop :=
  ∀ (p : Params) (μ : Law (Rounds p)), IsUniversal μ →
    (μ.ex fun P => ⨆ T : Tables p, statDist (law (accessPattern P T)) (unif _)) ≤ √(2 ^ ((p.a + p.b) * p.L) / 2 ^ p.n) / 2

/-- **Lemma 4.5, last sentence.** We allow a negligible error in sampling the round permutations. -/
def UniversalRoundsGiveUniformAccess : Prop :=
  ∀ (p : ℕ → Params) (G : ∀ t, Generator (p t)) (μ : ∀ t, Law (Rounds (p t))), (∀ t, IsUniversal (μ t)) →
    (Negligible fun t => statDist (law fun ρ => (G t).round ((G t).pub ρ)) (μ t)) →
    (∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) → HasUniformAccess G

/-- **Three universal distributions (Section 4.3):** uniform permutations, and any fixed permutations `Q` that are followed
by uniform invertible linear maps or by uniform shears. -/
def ExamplesOfUniversalRounds : Prop :=
  ∀ (p : Params) (Q : Permutations p),
    IsUniversal (law fun (P : Permutations p) ℓ x => P ℓ x) ∧
    IsUniversal (law fun (A : Fin (p.L + 1) → GL (Fin p.n) F2) ℓ x => (A ℓ).val *ᵥ Q ℓ x) ∧
    IsUniversal (law fun (B : Fin (p.L + 1) → Matrix (Fin p.a) (Fin (p.n - p.a)) F2) ℓ x => shear (B ℓ) (Q ℓ x))

/-! ## Ideal programs hide the key (`Definitions/IdealModel`) -/

/-- **Theorem 7.1.** An adversary that has the leakage and makes `q` queries is unlikely to find the key, if there are many
tables and the block is long. -/
def IdealProgramsHideTheKey : Prop :=
  ∀ (p : Params) (q : ℕ) (A : Addresses p → Entries p → QueryAlg (IdealQuery p) (Block p) (Key p)),
    1 ≤ q → (∀ c s, (A c s).AtMost q) →
      idealSuccess A ≤
        2 * q * Real.exp (-(p.L - 3) / 64) + q ^ 2 * 2 ^ (p.b + 1) / 2 ^ p.n + 1 / 2 ^ ((2 ^ p.a - 1) * p.b * p.L)

/-- **Hence** the ideal program is secure if the block is long and the number of tables is more than logarithmic. -/
def IdealProgramsAreSecure : Prop :=
  ∀ p : ℕ → Params, Tendsto (fun t : ℕ => (p t).L / Real.log t) atTop atTop →
    (∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) →
      (Negligible fun t => statDist (idealAccess (p t)) (unif _)) ∧
      ∀ (d : ℕ) (A : ∀ t, Addresses (p t) → Entries (p t) → QueryAlg _ _ (Key (p t))),
        (∀ t c s, (A t c s).AtMost (t ^ d + d)) → Negligible fun t => idealSuccess (A t)

/-- **After Section 7.** Relative to some oracle `O` there is a secure compiler whose program is exact and can be inverted by
anyone. The main theorem applies to it. The oracle in the proof is an ideal compiler with one list of round permutations for
each `t`. Adversaries run in polynomial time, but they may have any further oracle `B` that is fixed before `O`. It can stand
for unlimited time between their queries to `O` (`UnlimitedTimeIsAnOracle`). -/
def IdealCompilersExist : Prop :=
  ∀ p : ℕ → Params, Params.IsEfficient p → Tendsto (fun t : ℕ => (p t).L / Real.log t) atTop atTop →
    (∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) → ∀ B : Oracle,
      ∃ (O : Oracle) (G : ∀ t, Generator (p t)), IsEfficient (.oracles O B) G ∧ IsSecure (.oracles O B) G ∧
        HasUniformAccess G ∧ (∀ t, (G t).IsCompiler ∧ (G t).error = 0) ∧
        ∃ decrypt : ∀ t, Str (G t).length × Block (p t) → Block (p t), EfficientWith O decrypt ∧
          ∀ t W v, decrypt t (W, (G t).program W v) = v

/-! ## A compiler from LWE (`Definitions/Lattice`) -/

/-- There is a secure compiler, with a statistically uniform access pattern, for a cipher whose tables have two entries and
whose lookups use modular addition. -/
def Setting.HasModularCompiler (s : Setting) : Prop :=
  ∃ (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient s G ∧ IsSecure s G ∧ HasUniformAccess G ∧
    ∀ t, (G t).IsCompiler ∧ (p t).a = 1 ∧ (p t).b = wordLength t ∧ (p t).n' = 0 ∧ ∀ ℓ, ((p t).op ℓ).IsModular

/-- **Theorem 9.1.** Search LWE with a slightly superpolynomial modulus gives such a compiler. -/
def CompilerFromLWE : Prop := ∀ s : Setting, SearchLWE s gaussianNoise → s.HasModularCompiler

/-- The shape of the noise does not matter. -/
def CompilerFromLWEWithAnyNoise : Prop :=
  ∀ (s : Setting) (χ : ℕ → Law ℤ), IsSmallNoise χ → SearchLWE s χ → s.HasModularCompiler

/-! ## Black-box separations (`Definitions/Obfuscation`) -/

/-- **Theorem 8.2.** The oracle `Break` is useless against the one-way function and the obfuscator, even to an adversary that
has unlimited time between its polynomially many queries. But with it, every generator that is built from the two can be
broken in polynomial time. -/
def ObfuscationWithoutKeyHiding : Prop :=
  ∃ (Γ : ObfuscationOracle) (Break : Oracle), Γ.Withstands Break ∧ ¬(Setting.oracles Γ.oracle Break).HasGenerator

/-- **Corollary 8.3.** There is no fully black-box construction of a secure generator from one-way functions and obfuscation.

Such a construction gives a generator for every `Γ`, such that any oracle `B` that helps to break the generator also helps
to break `Γ`. We rule this out even if the generator depends on `Γ` in any way, and the reduction depends on the adversary
and has unlimited time between its polynomially many queries. As in the paper, the reduction is a machine without advice. -/
def NoBlackBoxConstruction : Prop :=
  ¬∀ Γ : ObfuscationOracle, ∃ (p : ℕ → Params) (G : ∀ t, Generator (p t)),
    ∀ B : Oracle, Γ.Withstands B → IsEfficient (.oracles Γ.oracle B) G ∧ IsSecure (.oracles Γ.oracle B) G

/-- There is an encryption scheme that never errs. -/
def Setting.HasErrorFreeEncryption (s : Setting) : Prop :=
  ∃ (pk sk c : ℕ → ℕ) (E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))), IsEncryption s E ∧ ∀ t, (E t).Correct 0

/-- There is an oblivious transfer that never errs. -/
def Setting.HasErrorFreeTransfer (s : Setting) : Prop :=
  ∃ (a b m : ℕ → ℕ) (T : ∀ t, Transfer (a t) (b t) (m t)), IsTransfer s T ∧ ∀ t μ σ, ((T t).run μ σ).error = 0

/-- **Corollary 8.1 for fully black-box constructions, and the same for oblivious transfer (Section 8.2).** The oracles of
Theorem 8.2 can be chosen so that one-way functions, encryption and oblivious transfer are built from `Γ` and stay secure in
spite of `Break`. A fully black-box construction from any of the three would give a secure generator, and there is none.
`Break` can also answer for any oracle `X` that is fixed in advance, which can stand for unlimited time between queries. -/
def PublicKeysWithoutKeyHiding : Prop :=
  ∀ X : Oracle, ∃ (Γ : ObfuscationOracle) (Break : Oracle), let s := Setting.oracles Γ.oracle Break
    PolyTimeWith Break X ∧ Γ.Withstands Break ∧ Γ.IsPseudorandom Break ∧
      s.HasOneWayFunction ∧ s.HasErrorFreeEncryption ∧ s.HasErrorFreeTransfer ∧ ¬s.HasGenerator

/-- There is no relativizing construction of `Q` from `P`: relative to some oracle, `P` exists and `Q` does not. -/
def Separated (P Q : Setting → Prop) : Prop := ∃ O : Oracle, P (.relativeTo O) ∧ ¬Q (.relativeTo O)

/-- Relative to some oracle there is a one-way function but no key agreement. This is a published theorem, which is not
proved here: Impagliazzo and Rudich, STOC 1989. Their keys are long strings, which can be agreed on bit by bit. -/
def ImpagliazzoRudich : Prop := Separated Setting.HasOneWayFunction Setting.HasKeyAgreement

/-- Relative to some oracle there is public-key encryption but no oblivious transfer, even for semi-honest parties. This is
a published theorem, which is not proved here: Gertner, Kannan, Malkin, Reingold and Viswanathan, FOCS 2000, Theorem 4.
Both primitives are free of errors by their definitions. -/
def EncryptionWithoutTransfer : Prop := Separated Setting.HasErrorFreeEncryption Setting.HasErrorFreeTransfer

/-- **Corollary 8.1 for relativizing constructions.** This is the only statement that uses those two theorems. The
generators that it excludes may have a negligible error. -/
def NoRelativizingConstruction : Prop :=
  (ImpagliazzoRudich → Separated Setting.HasOneWayFunction Setting.HasGenerator) ∧
    (EncryptionWithoutTransfer → Separated Setting.HasErrorFreeEncryption Setting.HasGenerator)

end WhiteBox
