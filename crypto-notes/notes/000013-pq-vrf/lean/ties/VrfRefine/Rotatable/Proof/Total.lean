import VrfRefine.Rotatable.Proof.Failures
/-! # Rotations on inputs that do not fit -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

variable {cap : ℕ} {g : Table cap} {long : Bool}
/-- A parsed proof has the shape of its size of key, and of the number of rows that its length names. -/
theorem parsed_shape (π : Slice U8) : rotation.RotationProof.from_bytes (size long) π ⦃ r => ∀ q, r = .Ok q → ∃ e ≤ 5,
    q.shape.witness_bits.val = 2 * stringBits long ∧ q.shape.pads.val = 24 * (2 * (15 + e) + 21) ⦄ := by
  have := keyBits_le long
  have : stringBits long = 128 + 8 * long.toNat + 64 + 320 := rfl
  simp only [rotation.RotationProof.from_bytes, global_simps]
  refine spec_bind (search_spec π) fun n ⟨e, he, hn, _⟩ => spec_bind (shape_spec n (by omega)) fun sh ⟨h1, h2⟩ =>
    spec_bind (from_bytes_shape sh (by cases long <;> simp_all) (by omega) (by omega) π) fun q hq => ?_
  cases q <;> question_mark <;> refine (spec_ok _).2 ?_
  · rintro _ ⟨⟩; exact ⟨e, he, (hq _ rfl).1 ▸ ⟨h1, hn ▸ h2⟩⟩
  · nofun
theorem provesBy_holds : ProvesBy := fun _ _ _ => rfl
theorem total_holds : ForAll Total := fun cap g X long hc hX => by
  refine ⟨fun h G I s s' b old new k k' r₀ r y y' ho hn e₀ keep hb draw =>
    spec_mono (rotator_prove_spec hX hc h y y' ho hn e₀ keep hb draw) fun _ k => ⟨k.1, k.2.2⟩,
    fun G I s old new k k' r₀ r y y' ho hn e₀ keep bad => ?_, fun old new k k' ho hn => ?_, fun old new p p' y y' π hp hp' => ?_,
    fun h old new p p' y y' π hp hp' e he lπ ly => spec_mono ((audits_hold cap g X long hc hX).same h old new p p' y y' π hp hp') fun r hr => ?_⟩
  · have := rotator_plan_spec hX ho hn
    rw [e₀, spec_ok] at this
    obtain ⟨-, -, -, par, rot, -⟩ := this _ rfl
    have er : r.rotation = r₀.rotation := by rw [keep]
    rw [← er] at par rot
    unfold rotation.Rotator.prove
    refine spec_bind (shard_new_spec hX par rot y y') fun x hx => ?_
    cases x with
    | Err _ => question_mark; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
    | Ok x =>
      obtain ⟨a, b, c⟩ := hx.1
      simp only [List.length_map] at a b c
      exact ((bad _ a).elim (· b) (· (c.trans b))).elim
  · simp only [rotation.Rotator.impl.new, keys.SecretKey.public_key, rotation.Rotation.new, keys.PublicKey.key_size, ho.pub.size,
      hn.pub.size, bind_tc_ok]
    cases long <;> simp [size, ascon.KeySize.bits] <;> question_mark <;> exact (spec_ok _).2 rfl
  · unfold checked
    refine spec_bind (rotation_new_spec hX hp hp') fun r hr => ?_
    cases r with
    | Err _ => exact (spec_ok _).2 rfl
    | Ok r =>
    obtain ⟨-, par, rot⟩ := hr
    simp only [opt, Option.elim_some, map_eq_pure_bind, bind_assoc]
    refine spec_bind (parsed_shape π) fun q hq => ?_
    cases q with
    | Err _ => simp only [Option.elim_none, pure, bind_tc_ok]; exact (spec_ok _).2 rfl
    | Ok q =>
    obtain ⟨e, -, hq, -⟩ := hq _ rfl
    simp only [Option.elim_some, rotation.Rotation.verify, bind_assoc, pure, bind_tc_ok]
    refine spec_bind (shard_new_spec hX par rot y y') fun x hx => ?_
    cases x with
    | Err _ => question_mark; exact (spec_ok _).2 rfl
    | Ok x =>
    obtain ⟨t, hx⟩ := hx.2.2 _ rfl
    question_mark
    have := hx.rows.log; have := hx.rows.small
    obtain ⟨s, es, hs, -⟩ := spec_imp_exists (shape_spec (long := long) x.rows.log_len (by omega))
    refine spec_bind (verify_shape _ x q (h := s) (by simp only [rotation.Shard.Insts.Rotatable_vrfVoleRelation.shape,
      rotation.Rotation.key_size, keys.PublicKey.key_size, list.rows.Rows.impl.log_len, bind_tc_ok, hx.rot.odd.size, es]) fun k => ?_) fun r hr => (spec_ok _).2 hr
    rw [k, hs] at hq
    exact absurd hq (by cases long <;> decide)
  · rw [← Option.not_isSome_iff_eq_none, hr, verifyRotation, sized]
    split_ifs with c
    · refine Bool.eq_false_iff.1 (verify_short _ _ _ ?_)
      rw [bytes_length, lπ, shard_length h he g, shard_length h c.2.1 g]
      have := c.2.2.1
      rw [List.length_map] at this ⊢
      exact fun k => ly (this.trans (by rw [span, span] at k; congr 1; omega))
    · nofun
end VrfRefine.Rotatable
