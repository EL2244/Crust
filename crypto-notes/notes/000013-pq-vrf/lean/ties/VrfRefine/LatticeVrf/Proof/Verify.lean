import VrfRefine.LatticeVrf.Proof.Run
import VrfRefine.LatticeVrf.Proof.Keys
import VrfRefine.LatticeVrf.Proof.Decode
import VrfRefine.LatticeVrf.Proof.Message
/-! # Verify -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP Classical
theorem proof_from_bytes_spec (π : Slice U8) : verify.Proof.from_bytes π ⦃ r => match r with
    | .Ok p => bytes p.body.val = (bytes π.val).take 852 ∧ IsClaim p.claim ((bytes π.val).drop 852)
    | .Err e => ¬ ClaimOk cat1 ((bytes π.val).drop 852) ∧
        e = if 852 < π.val.length ∧ π.val.length ≤ 951 then .UnclearClaim else .ProofLength ⦄ := by
  unfold verify.Proof.from_bytes
  have hB : params.BODY_BYTES.val = 852 := by simp [params.BODY_BYTES]
  dsimp only
  split
  · rename_i h
    have h : π.val.length < 852 := by scalar_tac
    simp only [spec_ok]
    exact ⟨fun c => by have := c.1; simp at this; omega, by rw [if_neg (by omega)]⟩
  · rename_i h
    have h : 852 ≤ π.val.length := by scalar_tac
    step as ⟨s, back, hs, hback⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    step as ⟨s3, hs3⟩
    step with claim_from_bytes_spec s3 as ⟨r, hr⟩
    have e3 : bytes s3.val = (bytes π.val).drop 852 := by rw [hs3, hB, bytes_drop]
    have l3 : s3.val.length = π.val.length - 852 := by rw [hs3, hB, List.length_drop]
    cases r with
    | Ok c =>
      simp only [spec_ok]
      refine ⟨?_, e3 ▸ hr⟩
      rw [hback, hs2]
      rw [Array.from_slice_val _ _ (by simp [hs1, hB]; omega), hs1, hB, ← bytes_take]; simp [List.slice]
    | Err e =>
      simp only [spec_ok]
      exact ⟨e3 ▸ hr.1, hr.2.trans (if_congr (by omega) rfl rfl)⟩
theorem to_bytes_spec (p : verify.Proof) {b} (h : IsClaim p.claim b) : p.to_bytes ⦃ v => bytes v.val = bytes p.body.val ++ b ⦄ := by
  unfold verify.Proof.to_bytes claim.Claim.as_bytes
  have := h.facts.2.1
  have : p.claim.bytes.val.length = b.length := by rw [← h.bytes, bytes_length]
  step as ⟨s, hs⟩; step as ⟨v, hv⟩
  have : v.val.length = 852 := by rw [hv, hs, to_slice_val]; exact p.body.property
  have := usize_big
  step with extend_spec v p.claim.bytes.deref (by rw [deref_val]; omega) as ⟨w, hw⟩
  rw [hw, hv, hs, bytes_append, deref_val, h.bytes, to_slice_val]
theorem parses_proofs : ParsesProofs := fun π => spec_mono (proof_from_bytes_spec π) fun r h => by
  cases r with
  | Ok p => exact ⟨h.2.ok, spec_mono (to_bytes_spec p h.2) fun v e => bytes_injective (by rw [e, h.1, List.take_append_drop])⟩
  | Err e => exact h
theorem parses_keys : ParsesKeys := fun X D g ⟨V⟩ hD pk => spec_mono (from_bytes_spec V hD pk) fun r h => by
  cases r with
  | Ok k => exact ⟨h.1, by simpa [keys.PublicKey.as_bytes] using bytes_injective h.2.bytes⟩
  | Err e => exact h

variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem verify_spec {k K K7 pk} (hk : IsKey V k K K7 pk) (x) (p : verify.Proof) {claim} (hc : IsClaim p.claim claim) :
    verify.PublicKey.verify k x p ⦃ r => decides g K K7 pk (input x) (bytes p.body.val) claim =
      (match r with | .Ok y => some (fixed 32 y.val) | .Err _ => none) ∧
      ∀ e, r = .Err e → e = if (decode cat1.tables K (bytes p.body.val)).2 = 0 then .ChallengeMismatch else .BodyEncoding ⦄ := by
  unfold verify.PublicKey.verify decides
  step with decode_spec V hk p.body as ⟨r, y, b, h1, h2, h3, h4⟩
  generalize decode cat1.tables K (bytes p.body.val) = M at *
  split
  · rename_i hb
    have m0 := h4.1 hb
    step with input_new_spec V k pk hk.hash x as ⟨h, hi⟩
    step with first_message_spec V hk hi hc r.c _ h1.ec y h2 as ⟨m, m1, _⟩
    step with challenge_spec V hi m as ⟨ch, hch⟩
    step with answered_spec ch _ hch r.c _ h1.ec as ⟨a, ha⟩
    rw [m1, h3] at ha
    split
    · rename_i ha'
      unfold lattice_vrf.claim.Claim.impl.centres
      step with output_spec V hi p.claim.centres (by rw [hc.centres]; exact hc.facts.2.2.2) as ⟨o, ho⟩
      exact ⟨by rw [if_pos ⟨m0, ha.1 ha'⟩, ho, hc.centres], fun _ e => nomatch e⟩
    · rename_i ha'
      simp only [spec_ok]
      exact ⟨if_neg fun c => ha' (ha.2 c.2), fun _ e => (core.result.Result.Err.inj e).symm⟩
  · rename_i hb
    simp only [spec_ok]
    exact ⟨if_neg fun c => hb (h4.2 c.1), fun _ e => by rw [if_neg fun c => hb (h4.2 c)]; exact (core.result.Result.Err.inj e).symm⟩
theorem checks_spec {k K K7 pk} (hk : IsKey V k K K7 pk) (x π) : checks k x π ⦃ o => o = if ClaimOk cat1 ((bytes π.val).drop 852) then
    decides g K K7 pk (input x) ((bytes π.val).take 852) ((bytes π.val).drop 852) else none ⦄ := by
  unfold checks
  step with proof_from_bytes_spec π as ⟨p, hp⟩
  rcases p with p | e
  · step with verify_spec V hk x p hp.2 as ⟨r, hr, _⟩
    rw [if_pos hp.2.ok, ← hp.1, hr]
    cases r <;> simp [function.Output.as_bytes]
  · simp only [spec_ok]; rw [if_neg hp.1]
omit X D in
theorem verifies_model : Verifies := fun X D g ⟨V⟩ hD pk x π => by
  unfold verifies
  rw [run_verify, show cat1.body = 852 from rfl, show Shared.draw cat1 _ = sharedOf g from rfl]
  step with from_bytes_spec V hD pk as ⟨k, hk⟩
  rcases k with k | e
  · exact spec_mono (checks_spec V hk.2 x π) fun o h => by rw [h]; simp only [hk.1, true_and]
  · simp only [spec_ok]; rw [if_neg fun c => hk.1 c.1]
omit X D in
theorem refuses : Refuses := fun X D g ⟨V⟩ hD pk x π k p A ek ep eA => by
  have hk := from_bytes_spec V hD pk
  have hp := proof_from_bytes_spec π
  rw [ek, spec_ok] at hk
  rw [ep, spec_ok] at hp
  obtain rfl : sharedOf g = A := pure_inj ((run_shared g).symm.trans eA)
  exact spec_mono (verify_spec V hk.2 x p hp.2) fun r h => hp.1 ▸ h.2
omit X D in
theorem num_inj {a b : u256.U256} (h : num a = num b) : a = b := by
  have h1 := a.low.hBounds; have h2 := b.low.hBounds
  simp only [num, UScalarTy.numBits] at h h1 h2
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only at *
  rw [show a1 = b1 from UScalar.eq_of_val_eq (by omega), show a2 = b2 from UScalar.eq_of_val_eq (by omega)]
omit X D in
theorem IsClaim.unique {c c' b} (h : IsClaim c b) (h' : IsClaim c' b) : c = c' := by
  rcases c with ⟨v, w⟩; rcases c' with ⟨v', w'⟩
  have e1 : v = v' := alloc.vec.Vec.ext _ _ (bytes_injective (h.bytes.trans h'.bytes.symm))
  have e2 : w = w' := Aeneas.Std.Array.ext _ _ (List.ext_getElem (w.property.trans w'.property.symm) fun i hi hi' => num_inj (by
    have := congrFun (h.centres.trans h'.centres.symm) ⟨i, hi.trans_eq w.property⟩
    simpa only [value, getElem!_pos, hi, hi', Nat.cast_inj] using this))
  rw [e1, e2]
omit X D in
/-- A proof with an admissible claim is what its bytes parse to. -/
theorem parse_back (p : verify.Proof) {b} (h : IsClaim p.claim b) : p.to_bytes ⦃ v => verify.Proof.from_bytes v.deref = ok (.Ok p) ⦄ :=
  spec_mono (to_bytes_spec p h) fun v hv => by
    obtain ⟨r, e, hr⟩ := spec_imp_exists (proof_from_bytes_spec v.deref)
    have l : (bytes p.body.val).length = 852 := (bytes_length _).trans p.body.property
    rw [deref_val, hv, List.take_left' l, List.drop_left' l] at hr
    cases r with
    | Ok p' =>
      rcases p with ⟨b1, c1⟩; rcases p' with ⟨b2, c2⟩
      rw [e, show b2 = b1 from Aeneas.Std.Array.ext _ _ (bytes_injective hr.1), show c2 = c1 from hr.2.unique h]
    | Err _ => exact absurd h.ok hr.1
end VrfRefine.LatticeVrf
