import VrfRefine.Rotatable.Proof.Spelt
import VrfRefine.Rotatable.Proof.Rotates
import Vrf.Transparency.Main.Bytes
/-! # The provers return the values that their bytes give -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
set_option maxRecDepth 8000
variable {cap : ℕ} {g : Table cap} {long : Bool}

theorem eq_of_spec {α : Type} {c : Result α} {a : α} (h : c ⦃ r => r = a ⦄) : c = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
theorem key_reread (g : Table cap) {r} (h : Spelt (lookup (cap := cap) long 0 true) r) :
    Reread (direct.KeyProof.from_bytes (size long)) direct.KeyProof.to_bytes r := fun p e => by
  obtain ⟨x, h⟩ := h p e
  exact spec_mono (reread (numbered (g := g) true (Nat.zero_le _)) h) fun v hv => eq_of_spec
    (key_proof_spec (P := (· = .Ok p)) _ fun s hs => hv.2 s _ hs (deref_val _) ▸ (spec_ok _).2 rfl)
theorem rotation_reread (g : Table cap) (h : Builds long) {e} (he : e ≤ 5) {r} (sp : Spelt (shard (cap := cap) h e) r) :
    Reread (rotation.RotationProof.from_bytes (size long)) rotation.RotationProof.to_bytes r := fun p ep => by
  obtain ⟨x, sp⟩ := sp p ep
  refine spec_mono (reread (shard_numbered h g he) sp) fun v hv => eq_of_spec (rotation_read (P := (· = .Ok p)) _ fun e' _ one s hs => ?_)
  obtain rfl := one e he (by rw [deref_val, hv.1, shard_length h he g])
  exact hv.2 s _ ⟨hs.1, hs.2.trans (pads_sz h e).symm⟩ (deref_val _) ▸ (spec_ok _).2 rfl
theorem chunk_flat (l : List keys.Label) (t : List U8) : (l.flatMap (·.val)).length = 40 * l.length ∧
    ((List.range l.length).map fun i => ((l.flatMap (·.val) ++ t).drop (40 * i)).take 40) = l.map (·.val) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih =>
    have ly : y.val.length = 40 := y.property
    refine ⟨by rw [List.flatMap_cons, List.length_append, ih.1, ly, List.length_cons]; omega, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, ← ih.2, List.flatMap_cons, List.append_assoc]
    refine congrArg₂ _ (List.take_left' ly) (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ly]
theorem labels_reread (g : Table cap) {ys : alloc.vec.Vec keys.Label} {p x} (hn : ys.val.length ≤ 65536)
    (h : Spells (lookup (cap := cap) long ys.val.length false) p x) :
    direct.DirectProof.to_bytes ⟨ys, p⟩ ⦃ v => direct.DirectProof.from_bytes (size long) v.deref = ok (.Ok ⟨ys, p⟩) ⦄ := by
  have ⟨_, _, _⟩ := stringBits_le long
  obtain ⟨u, eu, lu, hu⟩ := spec_imp_exists (reread (numbered (g := g) false hn) h)
  rw [lookup_length g _ hn] at lu
  refine spec_mono (labels_bytes ⟨ys, p⟩ eu (by dsimp only; omega)) fun v hv => ?_
  have ev : v.deref.val = ys.val.flatMap (·.val) ++ u.val := Rust.bytes_injective <| by
    rw [deref_val, hv, Rust.bytes_append]; simp only [bytes, List.map_flatMap]
  obtain ⟨l, chunks⟩ := chunk_flat ys.val u.val
  have c : count long v.deref.val.length = ys.val.length := by rw [count, ev, List.length_append, l, lu]; omega
  obtain ⟨r, er, hr⟩ := spec_imp_exists (direct_proof_spec (long := long) (P := (· = .Ok p)) v.deref fun s b _ hb hs =>
    hu s b (c ▸ hs) (by rw [hb, c, ev, List.drop_left' l]) ▸ (spec_ok _).2 rfl)
  rw [c] at hr
  rcases r with ⟨zs, q⟩ | _
  · obtain ⟨-, ⟨⟩, hl⟩ := hr
    rw [ev, chunks] at hl
    rw [er, alloc.vec.Vec.ext zs ys (map_inj hl fun a _ b _ => Std.Array.ext a b)]
  · rcases hr with hr | ⟨_, ⟨⟩⟩; omega
theorem values_hold : ForAll Values := fun cap g X long hc hX => by
  have ⟨_, _, _⟩ := stringBits_le long
  refine ⟨key_rewrites g, labels_rewrites g, rotation_rewrites g (builds long), secret_rewrites hX, pub_rewrites hX,
    fun G I s s' b sk k h hb d => ?_, fun T G J f xs I s s' b sk k hJ h hb d => ?_, fun G I s s' b old new k k' r₀ r y y' ho hn e₀ keep hb d =>
      spec_mono (rotator_full hX hc (builds long) y y' ho hn e₀ keep hb d) fun _ ⟨⟨_, he, sp⟩, _⟩ => rotation_reread g _ he sp⟩
  · simp only [direct.SecretKey.prove_knowledge, keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, h.pub.size, Std.lift,
      alloc.vec.Vec.deref_mut]
    refine spec_bind (direct_shape_spec 0#usize (by simp)) fun sh ⟨e1, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc' => ?_
    refine spec_bind (numbers_spec I s c (by omega) (by omega) d) ?_
    rintro ⟨_, _⟩ ⟨rfl, co, rfl, hco⟩
    simp only [try_run, bind_tc_ok, Std.uncurry]
    refine spec_bind (zeros_spec _) fun w hw => spec_bind (key_witness_spec hX hc h true (n := 0) nofun w (e1 ▸ hw)) fun w1 h1 => ?_
    refine spec_bind (prove_full hX hc (numbered true (Nat.zero_le _)) (fun t => implements_key hX hc (graded_poly t) h.pub) rfl _
      ((direct ..).fill (keys long) (k.2, nofun) fun _ => k.1) ?_ _ (coins b) (by rw [deref_val, hco, hc', e2])) ?_
    · rw [deref_val]
      refine ⟨h1.1, h1.2.trans (Eq.trans ?_ (numb_at_mod _ _))⟩
      rw [← one_mul (stringBits long)]; rfl
    · rintro (π | e) hr <;> simp only [try_run, bind_tc_ok]
      exacts [(spec_ok _).2 (key_reread g hr.1), (spec_ok _).2 nofun]
  · simp only [direct.SecretKey.prove, direct.DirectProof.MAX_LABELS]
    split
    · exact (spec_ok _).2 nofun
    have hn : xs.val.length ≤ 65536 := by scalar_tac
    simp only [keys.SecretKey.public_key, keys.PublicKey.key_size, bind_tc_ok, h.pub.size]
    refine spec_bind (direct_shape_spec _ (by simpa)) fun sh ⟨e1, e2⟩ => spec_bind (coin_count_spec sh (by omega)) fun c hc' => ?_
    refine spec_bind (numbers_spec I s c (by omega) (by omega) d) ?_
    rintro ⟨_, _⟩ ⟨rfl, co, rfl, hco⟩
    simp only [try_run, bind_tc_ok, Std.uncurry]
    refine spec_bind (labels_spec hX hJ h xs) fun ys hy => ?_
    have ly : xs.val.length = ys.val.length := by simpa using (congrArg List.length hy).symm
    refine spec_bind (lookup_new_spec hX hJ h.pub xs _ (by rw [deref_val, ly])) fun x hx => ?_
    refine spec_bind (witness_spec hX hc h hx hn) fun w hw => ?_
    refine spec_bind (prove_full hX hc (numbered false hn) (fun t => implements_lookup hX hc (graded_poly t) hx hn) rfl _ _
      (by rw [deref_val]; exact hw) _ (coins b) (by rw [deref_val, hco, hc', e2])) ?_
    rintro (π | e) hr <;> simp only [try_run, bind_tc_ok]
    · refine (spec_ok _).2 ?_
      rintro _ ⟨⟩
      obtain ⟨n, sp⟩ := hr.1 π rfl
      exact labels_reread g (ly ▸ hn) (ly ▸ sp)
    · exact (spec_ok _).2 nofun
end VrfRefine.Rotatable
