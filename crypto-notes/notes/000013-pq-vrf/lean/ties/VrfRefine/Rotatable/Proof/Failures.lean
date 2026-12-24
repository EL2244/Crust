import VrfRefine.Rotatable.Statement.Failures
import VrfRefine.Rotatable.Proof.Rotates
import VrfRefine.Rotatable.Proof.Direct
/-! # A generator that fails -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Aeneas.Std.WP

theorem err_of {α : Type} {r : core.result.Result α error.Error} (h : opt r = none) : ∃ e, r = .Err e := by
  cases r; exacts [(nomatch h), ⟨_, rfl⟩]
theorem numbers_fail {G : Type} {I : rng.CryptoRng G} {s : G} {m} (h : Fails I s m) (n : Usize) (hn : n.val ≤ 2 ^ 20)
    (hm' : m = 16 * n.val) :
    rng.numbers I s n ⦃ x => ∃ e, x.1 = .Err e ⦄ := by
  unfold rng.numbers
  step as ⟨m, hm⟩; step as ⟨z, _, hz⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (h z.slice (by rw [hm', ← hm]; exact hz)) fun ⟨r, _, _⟩ e => ?_
  obtain ⟨e, rfl⟩ := err_of e
  simp only [uncurry_apply_pair]; question_mark
  exact (spec_ok _).2 ⟨_, rfl⟩
theorem stops_hold : ForAll Stops := fun cap g X long _ hX => by
  refine ⟨fun G I s odd h => ?_, fun G I s s' odd k hk d h => ?_, fun G I s sk k hs h => ?_, fun T G J xs I s sk k hs h => ?_,
    fun G I s old new k k' r₀ r y y' ho hn e₀ keep h => ?_⟩
  · unfold keys.SecretKey.generate
    step with VrfRefine.Rotatable.key_bits_spec as ⟨a, ha⟩; step as ⟨m, hm⟩; step as ⟨z, _, hz⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (h z.slice (by rw [← ha, ← hm]; exact hz)) fun ⟨r, _, _⟩ e => ?_
    obtain ⟨e, rfl⟩ := err_of e
    simp only [uncurry_apply_pair]; question_mark
    exact (spec_ok _).2 rfl
  · unfold keys.SecretKey.generate
    step with VrfRefine.Rotatable.key_bits_spec as ⟨a, ha⟩; step as ⟨m, hm⟩; step as ⟨z, _, hz⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (d z.slice (by rw [hk, ← ha, ← hm]; exact hz)) ?_
    rintro ⟨_, _, o⟩ ⟨rfl, rfl, -⟩
    simp only [uncurry_apply_pair]; question_mark
    step as ⟨u, _, hu⟩
    refine spec_bind (h u.slice (hu.trans (by simp [keys.SEED_BYTES]))) fun ⟨r, _, _⟩ e => ?_
    obtain ⟨e, rfl⟩ := err_of e
    simp only [uncurry_apply_pair]; question_mark
    exact (spec_ok _).2 rfl
  · simp only [direct.SecretKey.prove_knowledge, keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, hs.pub.size]
    refine spec_bind (direct_shape_spec 0#usize (by simp)) fun sh ⟨_, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc => ?_
    refine spec_bind (numbers_fail h c (by omega) (by omega)) ?_
    rintro ⟨_, _⟩ ⟨e, rfl⟩
    simp only [uncurry_apply_pair]; question_mark
    exact (spec_ok _).2 rfl
  · simp only [direct.SecretKey.prove, keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, hs.pub.size, global_simps]
    split
    · exact (spec_ok _).2 rfl
    refine spec_bind (direct_shape_spec _ (by scalar_tac)) fun sh ⟨_, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc => ?_
    refine spec_bind (numbers_fail h c (by omega) (by omega)) ?_
    rintro ⟨_, _⟩ ⟨e, rfl⟩
    simp only [uncurry_apply_pair]; question_mark
    exact (spec_ok _).2 rfl
  · have := rotator_plan_spec hX ho hn
    rw [e₀, spec_ok] at this
    obtain ⟨-, -, -, par, rot, -⟩ := this _ rfl
    have er : r.rotation = r₀.rotation := by rw [keep]
    rw [← er] at par rot
    unfold rotation.Rotator.prove
    refine spec_bind (shard_new_spec hX par rot y y') fun x hx => ?_
    cases x with
    | Err _ => question_mark; exact (spec_ok _).2 ⟨rfl, rfl⟩
    | Ok x =>
      obtain ⟨⟨-, ly, -⟩, -, hx⟩ := hx
      obtain ⟨t, hx⟩ := hx _ rfl
      generalize (y.val.map lab).length.log2 - 15 = e at hx ly
      rw [List.length_map] at ly
      question_mark
      simp only [rotation.Rotation.key_size, keys.PublicKey.key_size, rot.odd.size, list.rows.Rows.impl.log_len, bind_tc_ok]
      have := hx.rows.log; have := hx.rows.small
      step with shape_spec as ⟨sh, h1, h2⟩
      step as ⟨n, hn'⟩
      refine spec_bind (numbers_fail h n (by omega) (by rw [ly, Nat.log2_two_pow]; omega)) ?_
      rintro ⟨_, _⟩ ⟨e, rfl⟩
      simp only [uncurry_apply_pair]; question_mark
      exact (spec_ok _).2 ⟨rfl, rfl⟩
end VrfRefine.Rotatable
