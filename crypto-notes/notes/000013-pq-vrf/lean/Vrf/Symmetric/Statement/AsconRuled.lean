import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Statement.AsconQuantum
/-! # Uniqueness and correctness of the schemes that hide against quantum queries

The claims are on withKey and noKey of Statement/AsconQuantum.lean, with any salt and coins, so each scheme of Runs and Digests is
unique, unbiasable and correct. A running transcript has too many values for a sum over all of them, so its gaps are bounded by the
attacker's work. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Fintype
variable {Q : Type} {R : Q → Type}

/-- For any users, a proof that is given is right. With the effort e and n requests, an attacker finds an input with no proof
with chance at most b e n. -/
structure Served (S : Scheme Q R) (E : Env Q R) (b : Effort → ℕ → ℝ) : Prop where
  errs : ∀ U A, (S.system U).chance E (Scheme.errs U) A = 0
  gaps : ∀ U due A (e : Effort) n, (∀ k, e.Fits Sum.isLeft (A k)) → Sends Sum.isLeft A n → (S.system U).chance E (Scheme.gaps U due) A ≤ b e n

namespace AsconVrf
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
  (C : (form In G c z co sa).X.Chain (rel In G.K)) (dg : C.D → z.D) (n₀ : C.counters = z.counters)
/-- A claim on the VRF with a key for its coins, and on the VRF with none. -/
def BothKeys (P : Scheme _ (Two (Two (Ans direct In) (Hashes In G c z co sa)) fun _ : (PK × In) × Block => Cipher.Dg) → Prop) : Prop :=
  P ((withKey In G c z co sa C dg n₀).scheme.hashed Cipher.Dg) ∧ P ((noKey In G c z co sa C dg n₀).scheme.hashed Cipher.Dg)
/-- **Under any key,** at each set among which lean.price chooses: digests where the first digest or the salt names the statement,
and a running transcript with any salt. -/
def RuledAnyKey : Prop := ∀ (In : Type) (G : Gadget) (c b : ℕ) (z : Sizes) co sa, let L := form In G c z co sa
  L.toForm.Page b → L.toForm.Ground b → (∃ y ∈ Count.sets, L.Shaped y) →
  let E := withOuter In (hashWorld In G c z); let T := (hashFrame In (Hashes In G c z co sa)).truth.hashed Cipher.Dg
  let μ := unif Cipher.Dg; let C := digests (S := L.S) L.R L.X
  (z.binds ∨ sa.Room (2 ^ 256) → AnyKey ((withKey In G c z co sa C id rfl).scheme.hashed _).toVerifier E T μ (hashedErr (nv L.S L.R) true) ∧
    AnyKey ((noKey In G c z co sa C id rfl).scheme.hashed _).toVerifier E T μ (hashedErr (nv L.S L.R) true)) ∧
  ∀ e, let C := running (S := L.S) L.R L.X e
    AnyKey ((withKey In G c z co sa C e rfl).scheme.hashed _).toVerifier E T μ (hashedErr (nv L.S L.R) false) ∧
    AnyKey ((noKey In G c z co sa C e rfl).scheme.hashed _).toVerifier E T μ (hashedErr (nv L.S L.R) false)
/-- All counters fail at one transcript or digest. -/
def stuck : ℝ := (1 - valid G z fun _ => True) ^ z.counters
/-- **Correctness,** where each request costs the prover's np calls. With digests it also holds against any number of calls. -/
def RuledCorrect : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) co sa, G.Exact → let L := form In G c z co sa
  let E := withOuter In (hashWorld In G c z); let b (e : Effort) (n : ℕ) := e.work (n * np L.S L.R z + 1) * stuck G z
  (BothKeys In G c z co sa (digests (S := L.S) L.R L.X) id rfl fun S => Served S E b ∧ Correct S E (card z.D * stuck G z)) ∧
  ∀ e, BothKeys In G c z co sa (running (S := L.S) L.R L.X e) e rfl (Served · E b)
/-- With no key for the coins and a hashed salt, the schemes are those of HashedAnyKey. -/
def RuledCases : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) co, let L := lean In G c z co 0
  (noKey In G c z co .hashed (digests (S := L.S) L.R L.X) id rfl).scheme.hashed Cipher.Dg = hashedBy In G c z co id ∧
  ∀ e, (noKey In G c z co .hashed (running (S := L.S) L.R L.X e) e rfl).scheme.hashed Cipher.Dg = scripted In G c z co e
/-- The bound on wrong outputs is 1.04 W/2^128 up to the work W = 2^100. At the sizes of lean.py a gap has the
chance W/2^1300. -/
def RuledFigures : Prop :=
  (∀ (nv : ℕ) digests (e : Effort) (m : ℕ), let W := e.work ((m + 2) * (nv + 2)); W ≤ 2 ^ 100 → hashedErr nv digests e m ≤ 1.04 * W / 2 ^ 128) ∧
  ∀ (G : Gadget) (z : Sizes) (b : ℕ), 109 ≤ b → b ≤ 128 → card G.Chal = 2 ^ b → z.counters = 2 ^ 32 → z.num = 2 ^ (b - 64) / 9 →
    z.den = 2 ^ 64 → stuck G z ≤ 1 / 2 ^ 1300
end AsconVrf
end Vrf.Symmetric
