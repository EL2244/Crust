import VrfRefine.Rotatable.Witness
/-! # Proofs that are verified without an encoding -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole
open Rust (bytes)
open Common (Bytes)
variable {cap : ℕ} {g : Table cap} [X : Ext] {long : Bool} {G : Type} {I : rng.CryptoRng G} {s s' t : G} {b : Bytes} {sk k}

omit X in
theorem unchecked {α β : Type} {π : α} {c : α → Result (core.result.Result β error.Error)} {Q : Option β → Prop}
    (h : spec (checked (ok (.Ok π)) c) Q) : c π ⦃ r => Q (opt r) ⦄ := by
  simp only [checked, bind_tc_ok, opt, Option.elim_some, map_eq_pure_bind] at h
  exact spec_mono (bind_inv h) fun _ h => (spec_ok _).1 h
variable (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (hk : IsSecret g long sk k) (d : Draws I s b s')
include hc hX hk d
/-- The values that the provers return are accepted as they are. -/
theorem unencoded : (∀ π, b.length = 16 * 14 → direct.SecretKey.prove_knowledge I sk s = ok (.Ok π, t) →
      direct.PublicKey.verify_knowledge sk.public π ⦃ r => opt r = some () ⦄) ∧
    (∀ (T : Type) J f (xs : Slice T) π, Reads J f → b.length = 16 * 14 → direct.SecretKey.prove J I sk xs s = ok (.Ok π, t) →
      direct.PublicKey.verify J sk.public xs π ⦃ r => (opt r).map (·.val.map lab) = some (xs.val.map fun x => val g (eval k (f x))) ⦄) ∧
    ∀ new k' r₀ r r' (y y' : Slice keys.Label) π a, IsSecret g long new k' → rotation.Rotator.impl.new sk new = ok (.Ok r₀) → Keeps r₀ r →
      y'.val.map lab = (y.val.map lab).map (relabel k k') → b.length = 16 * (14 + 24 * (2 * y.val.length.log2 + 21)) →
      rotation.Rotator.prove I r y y' s = ok (.Ok π, r', t) → rotation.Rotation.new sk.public new.public = ok (.Ok a) →
      a.verify y y' π ⦃ r => opt r = some () ⦄ := by
  have V := values cap g X long hc hX
  refine ⟨fun π hb e => ?_, fun T J f xs π hJ hb e => ?_, fun new k' r₀ r r' y y' π a hk' e₀ keep rel hb e ea => ?_⟩
  · have := V.key G I s s' b sk k hk hb d
    rw [e, spec_ok] at this
    obtain ⟨v, ev, back⟩ := spec_imp_exists (this π rfl)
    have := honest_key (t := t) hc hX hk v.deref hb d (by simp [e, ev, written, opt])
    rw [back] at this
    exact unchecked (Q := (· = some ())) (this ▸ (spec_ok _).2 rfl)
  · have := V.labels T G J f xs I s s' b sk k hJ hk hb d
    rw [e, spec_ok] at this
    obtain ⟨v, ev, back⟩ := spec_imp_exists (this π rfl)
    have := honest_labels (t := t) hc hX hk v.deref xs hJ hb d (by simp [e, ev, written, opt])
    rw [back] at this
    exact unchecked this
  · have := V.rotation G I s s' b sk new k k' r₀ r y y' hk hk' e₀ keep hb d
    rw [e, spec_ok] at this
    obtain ⟨v, ev, back⟩ := spec_imp_exists (this π rfl)
    have := honest_rotation (t := t) (r' := r') hc hX hk v.deref (builds long) hk' e₀ keep rel hb d (by simp [e, ev, written, opt])
    rw [audit, ea] at this
    have := unchecked (Q := (· = some ())) (exists_imp_spec ⟨_, this, rfl⟩)
    simpa only [hk.pub.size, back, bind_tc_ok] using this
omit hc hX hk d X in
/-- Control: a value with a string too many or too few is not read back. -/
theorem misshapen (π : direct.KeyProof) (h : π.corrections.val.length ≠ 11) :
    ¬ Reread (direct.KeyProof.from_bytes (size long)) direct.KeyProof.to_bytes (.Ok π) := fun r => by
  have ⟨_, _, _⟩ := stringBits_le long
  obtain ⟨v, -, e⟩ := spec_imp_exists (r π rfl)
  have := key_proof_spec (long := long) (P := fun r => ∀ p, r = .Ok p → p.corrections.val.length = 11) v.deref fun s hs =>
    spec_mono (from_bytes_run s (by omega) (by omega) (by omega) _) fun _ h p e => by
      subst e; simpa using congrArg List.length h.2.2.1.1
  rw [e, spec_ok] at this
  exact h (this π rfl)
end VrfRefine.Rotatable.Witness
