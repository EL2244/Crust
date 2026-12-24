import Vrf.Symmetric.Ruled.Witness.Instances
/-! # The claims read in full, also with no key for the coins -/
noncomputable section
namespace Vrf.Symmetric.Ruled.Witness
open Classical Vrf.Core Vole Qrom AsconVrf Fintype
open Common hiding beside right

/-- A scheme is served just if no proof is wrong and gaps are bounded. -/
theorem served {Q : Type} {R : Q → Type} (S : Scheme Q R) (E : Env Q R) (b) : Served S E b ↔
    (∀ U A, (S.system U).chance E (Scheme.errs U) A = 0) ∧ ∀ U due A (e : Effort) n, (∀ k, e.Fits Sum.isLeft (A k)) → Sends Sum.isLeft A n →
      (S.system U).chance E (Scheme.gaps U due) A ≤ b e n := ⟨fun s => ⟨s.errs, s.gaps⟩, fun s => ⟨s.1, s.2⟩⟩
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent) (sa : Salting (St In) z.Sent z.Salt)
/-- With a key for the coins and with none, both chains are served, and the chain of digests is correct at the rate r. -/
theorem correctReads (x : G.Exact) : let L := form In G c z co sa; let E := withOuter In (hashWorld In G c z)
    let b (e : Effort) (n : ℕ) := e.work (n * np L.S L.R z + 1) * (1 - valid G z fun _ => True) ^ z.counters
    let C := Vole.digests (S := L.S) L.R L.X; let r := card z.D * (1 - valid G z fun _ => True) ^ z.counters
    (let S := (withKey In G c z co sa C id rfl).scheme.hashed Cipher.Dg; Served S E b ∧ Correct S E r) ∧
    (let S := (noKey In G c z co sa C id rfl).scheme.hashed Cipher.Dg; Served S E b ∧ Correct S E r) ∧
    ∀ e, let C := running (S := L.S) L.R L.X e; Served ((withKey In G c z co sa C e rfl).scheme.hashed Cipher.Dg) E b ∧
      Served ((noKey In G c z co sa C e rfl).scheme.hashed Cipher.Dg) E b :=
  have k := correct In G c z co sa x
  ⟨k.1.1, k.1.2, k.2⟩
/-- Uniqueness under any key with no key for the coins, and the cases with a hashed salt. -/
theorem noKeyReads (b : ℕ) : let L := form In G c z co sa; let E := withOuter In (hashWorld In G c z)
    let T := (hashFrame In (Hashes In G c z co sa)).truth.hashed Cipher.Dg; let μ := unif Cipher.Dg; let v := nv L.S L.R
    (L.toForm.Page b → L.toForm.Ground b → (∃ y ∈ Count.sets, L.Shaped y) →
      (z.binds ∨ sa.Room (2 ^ 256) →
        AnyKey ((noKey In G c z co sa (Vole.digests (S := L.S) L.R L.X) id rfl).scheme.hashed _).toVerifier E T μ (hashedErr v true)) ∧
      ∀ e, AnyKey ((noKey In G c z co sa (running (S := L.S) L.R L.X e) e rfl).scheme.hashed _).toVerifier E T μ (hashedErr v false)) ∧
    let L := lean In G c z co 0
    (noKey In G c z co .hashed (Vole.digests (S := L.S) L.R L.X) id rfl).scheme.hashed Cipher.Dg = hashedBy In G c z co id ∧
      ∀ e, (noKey In G c z co .hashed (running (S := L.S) L.R L.X e) e rfl).scheme.hashed Cipher.Dg = scripted In G c z co e :=
  ⟨fun p g s => have k := anyKey In G c b z co sa p g s; ⟨fun r => (k.1 r).2, fun e => (k.2 e).2⟩, cases In G c z co⟩
end Vrf.Symmetric.Ruled.Witness
