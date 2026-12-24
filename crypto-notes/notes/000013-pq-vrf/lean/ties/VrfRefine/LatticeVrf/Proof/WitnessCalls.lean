import VrfRefine.LatticeVrf.Proof.Games
import VrfRefine.LatticeVrf.Proof.WitnessModel
/-! # Slices for the model's strings, and strings that calls return -/
noncomputable section
namespace VrfRefine.LatticeVrf.Witness
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice Vrf.Lattice.Witness Aeneas.Std.WP
open Common (Bytes)
theorem slice_of (b : Bytes) (h : b.length ≤ 323328) : ∃ s : Slice U8, bytes s.val = b :=
  let ⟨s, e, _⟩ := onBytes_fits (α := Unit) b (by have := usize_big; omega); ⟨s, e⟩
theorem key_slice : ∃ pk : Slice U8, bytes pk.val = zeroKey cat1 :=
  slice_of _ (List.length_replicate.trans_le (by decide +kernel))
theorem proof_slice (body : Bytes) (h : body.length = cat1.body) : ∃ π : Slice U8, bytes π.val = body ++ flatClaim cat1 1 :=
  slice_of _ (by rw [List.length_append, h, flatClaim, List.length_replicate]; decide)
theorem gives {α β : Type} {r : Result α} {p : PMF β} {f : α → β} {b} (h : r ⦃ a => p = .pure (f a) ⦄) (e : p = .pure b) : r ⦃ a => f a = b ⦄ :=
  spec_mono h fun _ h => pure_inj (h.symm.trans e)
theorem bound {α β : Type} {m : Result α} {f : α → Result β} {p} (h : (m >>= f) ⦃ p ⦄) : ∃ a, m = ok a ∧ f a ⦃ p ⦄ := by
  cases m <;> simp_all
theorem key_bytes [Ext] [Cache] {seed b} (h : publicKey seed = ok b) : ∃ s : Slice U8, b = bytes s.val := by
  have : publicKey seed ⦃ r => r = b ⦄ := h ▸ (spec_ok _).2 rfl
  unfold publicKey at this
  obtain ⟨k, -, this⟩ := bound this
  exact ⟨k.public.bytes.deref, by simpa [keys.SecretKey.public_key, keys.PublicKey.as_bytes, eq_comm] using this⟩
theorem proof_bytes [Ext] [Cache] {seed x rnd b} (h : proves seed x rnd = ok (some b)) : ∃ s : Slice U8, b = bytes s.val := by
  have : proves seed x rnd ⦃ r => r = some b ⦄ := h ▸ (spec_ok _).2 rfl
  unfold proves at this
  obtain ⟨k, -, this⟩ := bound this
  obtain ⟨_ | _, -, this⟩ := bound this
  · obtain ⟨v, -, this⟩ := bound this
    exact ⟨v.deref, by simpa [eq_comm] using this⟩
  · simp at this
theorem padded_body : ∃ body : Bytes, body.length = cat1.body ∧ ∀ K : Head cat1,
    (decode cat1.tables K body).2 = 1 ∧ (decode cat1.tables K body).1.1 = fun _ => 0 :=
  ⟨toLE 852 _, List.length_ofFn, fun K => decode_padded sized_cat1 K (le_toLE padded_fits)⟩
/-- The zero key and a proof with the claim of ones parse, and a refusal names its step. -/
theorem refusal {X : Ext} {D : Cache} {g} (hX : Computes X g) (hD : Cached X D) {pk π : Slice U8} (x) {body} (ek : bytes pk.val = zeroKey cat1)
    (ep : bytes π.val = body ++ flatClaim cat1 1) (l : body.length = cat1.body)
    (m : Common.fixed g (verify cat1 (bytes pk.val) (input x) (bytes π.val)) = .pure none) {e}
    (he : ∀ K : Head cat1, e = if (decode cat1.tables K body).2 = 0 then error.Error.ChallengeMismatch else .BodyEncoding) :
    ∃ k p, keys.PublicKey.from_bytes pk = ok (.Ok k) ∧ verify.Proof.from_bytes π = ok (.Ok p) ∧ verify.PublicKey.verify k x p = ok (.Err e) := by
  obtain ⟨k | _, h1, hk⟩ := spec_imp_exists (parses_keys X D g hX hD pk)
  swap; · exact absurd (ek ▸ blankProofs.1.1) hk.1
  obtain ⟨p | _, h2, hp⟩ := spec_imp_exists (parses_proofs π)
  swap; · exact absurd (ep ▸ (parts _ _ l).2.symm ▸ blankProofs.1.2.2.1) hp.1
  obtain ⟨r, h3, hr⟩ := spec_imp_exists (refuses X D g hX hD pk x π k p _ h1 h2 (run_shared g))
  have v := gives (f := id) (verifies_model X D g hX hD pk x π) m
  simp only [verifies, checks, h1, h2, h3, bind_tc_ok] at v
  rcases r with y | e'
  · simp [function.Output.as_bytes] at v
  · rw [ep, show (_ : Bytes).take 852 = _ from (parts _ _ l).1] at hr
    exact ⟨k, p, h1, h2, h3.trans (by rw [hr e' rfl, he])⟩
end VrfRefine.LatticeVrf.Witness
