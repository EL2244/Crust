import Shared.Cryptography.Definitions.Algorithms

/-!
# Deniable encryption

The definitions of Section 5.1 of the paper, which are those of Canetti, Park and Poburinnaya.

From the shared library: `Str n` is the type of strings of `n` bits, and a `Law` is a probability distribution. `Efficient`,
`Samplable` and `PPT` are about Turing machines that get the security parameter in unary and run in polynomial time.
Two ensembles are `Indistinguishable` if circuits of polynomial size tell them apart with negligible advantage.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography

/-- A three-message protocol that sends a plaintext of `ℓ` bits from Alice to Bob, with its two faking algorithms, at one value
of the security parameter. The first argument of each algorithm is the common reference string. -/
structure Protocol (ℓ : ℕ) where
  /-- The lengths of the reference string, of the parties' randomness and of the three messages. -/
  (crs sender receiver first second third : ℕ)
  /-- The trusted party draws the reference string. -/
  setup : Law (Str crs)
  /-- Alice computes the first message from her randomness. -/
  message₁ : Str crs → Str sender → Str first
  /-- Bob answers it, using his randomness. -/
  message₂ : Str crs → Str receiver → Str first → Str second
  /-- Alice answers that, using her randomness and the plaintext. -/
  message₃ : Str crs → Str sender → Str ℓ → Str second → Str third
  /-- Bob recovers the plaintext from his randomness and the transcript. -/
  decrypt : Str crs → Str receiver → Str first × Str second × Str third → Str ℓ
  /-- Alice makes fake randomness from her real randomness, the plaintext that she claims, and the transcript. -/
  fakeSender : Str crs → Str sender → Str ℓ → Str first × Str second × Str third → Law (Str sender)
  /-- Bob makes fake randomness from the plaintext that he claims and the transcript. Anyone could do it for him, since it
  takes neither his randomness nor the true plaintext. This is *public receiver deniability*. -/
  fakeReceiver : Str crs → Str ℓ → Str first × Str second × Str third → Law (Str receiver)

/-- What a coerced party does. With `none` it reveals its real randomness, and with `some m` it fakes randomness for `m`. -/
abbrev Lie (ℓ : ℕ) : Type := Option (Str ℓ)

namespace Protocol
variable {ℓ : ℕ} (P : Protocol ℓ)

abbrev Transcript : Type := Str P.first × Str P.second × Str P.third

/-- The messages that are exchanged when Alice has the randomness `s` and the plaintext `m`, and Bob has the randomness `r`. -/
def transcript (crs : Str P.crs) (s : Str P.sender) (r : Str P.receiver) (m : Str ℓ) : P.Transcript :=
  let μ₁ := P.message₁ crs s
  let μ₂ := P.message₂ crs r μ₁
  (μ₁, μ₂, P.message₃ crs s m μ₂)

/-- The probability that the reference string and the randomness are such that some plaintext would be decrypted wrongly. -/
def error : ℝ :=
  (P.setup.prod (unif (Str P.sender × Str P.receiver))).pr fun (crs, s, r) =>
    ∃ m, P.decrypt crs r (P.transcript crs s r m) ≠ m

/-- What the coercer gets from one execution: the transcript, and the randomness that each party hands over. -/
abbrev Evidence : Type := P.Transcript × Str P.sender × Str P.receiver

/-- Alice sends `m` to Bob. Then both are coerced; she responds as `α` says, and he as `β` says. -/
def coerce (crs : Str P.crs) (m : Str ℓ) (α β : Lie ℓ) : Law P.Evidence := do
  let s ← unif (Str P.sender)
  let r ← unif (Str P.receiver)
  let tr := P.transcript crs s r m
  let s' ← α.elim (pure s) fun m' => P.fakeSender crs s m' tr
  let r' ← β.elim (pure r) fun m' => P.fakeReceiver crs m' tr
  pure (tr, s', r')

/-- The coercer's view. -/
def view (m : Str ℓ) (α β : Lie ℓ) : Law (Str P.crs × P.Evidence) := do
  let crs ← P.setup
  let evidence ← P.coerce crs m α β
  pure (crs, evidence)

end Protocol

/-! ## The properties of a protocol, as the security parameter `n` grows -/

variable {ℓ : ℕ → ℕ} (P : ∀ n, Protocol (ℓ n))

/-- The parties use polynomially many random bits, and all seven algorithms run in polynomial time. -/
structure IsEfficient : Prop where
  coins : PolyTime fun n => ((P n).sender, (P n).receiver)
  setup : Samplable fun n => (P n).setup
  message₁ : Efficient fun n ((crs, s) : _ × _) => (P n).message₁ crs s
  message₂ : Efficient fun n ((crs, r, μ₁) : _ × _ × _) => (P n).message₂ crs r μ₁
  message₃ : Efficient fun n ((crs, s, m, μ₂) : _ × _ × _ × _) => (P n).message₃ crs s m μ₂
  decrypt : Efficient fun n ((crs, r, tr) : _ × _ × _) => (P n).decrypt crs r tr
  fakeSender : PPT fun n ((crs, s, m, tr) : _ × _ × _ × _) => (P n).fakeSender crs s m tr
  fakeReceiver : PPT fun n ((crs, m, tr) : _ × _ × _) => (P n).fakeReceiver crs m tr

/-- Except with negligible probability, Bob would decrypt every plaintext correctly. -/
def Correct : Prop := Negligible fun n => (P n).error

/-- Parties who sent `m₀` and tell the truth look like parties who sent `m₁` and both claim `m₀`. -/
def Bideniable : Prop :=
  ∀ m₀ m₁ : ∀ n, Str (ℓ n),
    Indistinguishable (fun n => (P n).view (m₀ n) none none) fun n => (P n).view (m₁ n) (some (m₀ n)) (some (m₀ n))

/-- When Alice claims `m₀` and Bob claims `m₁`, the coercer cannot tell which of them, if either, is truthful. -/
def OffTheRecord : Prop :=
  ∀ m₀ m₁ m₂ : ∀ n, Str (ℓ n),
    let bobLies n := (P n).view (m₀ n) none (some (m₁ n))
    let aliceLies n := (P n).view (m₁ n) (some (m₀ n)) none
    let bothLie n := (P n).view (m₂ n) (some (m₀ n)) (some (m₁ n))
    Indistinguishable bobLies aliceLies ∧ Indistinguishable aliceLies bothLie

/-- Definition 5.1. -/
def FullyDeniable : Prop := Correct P ∧ Bideniable P ∧ OffTheRecord P

/-- The coercer learns nothing but the two claims: a simulator that is told only what each party claims can make the evidence
by itself. This is to hold for any polynomial number `t` of executions under one reference string, and a circuit of
polynomial size may look at that string before it chooses the plaintexts and the lies. -/
def RevealsOnlyClaims : Prop :=
  ∃ simulator : ∀ n, Str (P n).crs × Str (ℓ n) × Str (ℓ n) → Law (P n).Evidence, PPT simulator ∧
    ∀ (t : ℕ → ℕ) (choose : ∀ n, Str (P n).crs → Fin (t n) → Str (ℓ n) × Lie (ℓ n) × Lie (ℓ n)),
      PolyTime t → (∃ c, ∀ n, HasCirc (choose n) (n ^ c + c)) →
      Indistinguishable
        (fun n => do
          let crs ← (P n).setup
          let evidence ← Law.pi fun i => let (m, α, β) := choose n crs i; (P n).coerce crs m α β
          pure (crs, evidence))
        (fun n => do
          let crs ← (P n).setup
          let evidence ← Law.pi fun i => let (m, α, β) := choose n crs i; simulator n (crs, α.getD m, β.getD m)
          pure (crs, evidence))

end Deniable
