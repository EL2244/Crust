import VrfRefine.Rotatable.Witness.Pins
import VrfRefine.Rotatable.Proof.Spelt
/-! # The premises of the pins are met -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Rust (bytes unbytes)
open Play
variable {cap : ℕ} [X : Ext] {long odd : Bool}

/-- Keys, labels and proofs, on tables that do not stall. -/
theorem pins_met {g : Table cap} (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (st : ¬ Stalls g) (b : Fin (keyBits long / 8 + 16) → Fin 256)
    (x : Octets) (xs : Slice Octets) (n : xs.val.length ≤ 2 ^ 16) (s : List U8) (hs : s.length = 224) : ∃ k t u y π t' v,
    keys.SecretKey.generate Rotatable.tape (size long) (parity odd) (unbytes (.ofFn b)) = ok (.Ok k, t) ∧ k.public.to_bytes = ok u ∧
    keys.SecretKey.label asIs k x = ok y ∧ direct.SecretKey.prove asIs Rotatable.tape k xs s = ok (.Ok π, t') ∧ π.to_bytes = ok v := by
  generalize hb : unbytes (.ofFn b) = c
  have l : c.length = keyBits long / 8 + 16 := by simp [← hb]
  obtain ⟨⟨r, t⟩, e, -, m⟩ := WP.spec_imp_exists ((evaluates cap g X long hc hX).keygen _ Rotatable.tape c _ _ odd _ _ (by simp [l]) (by simp [l])
    (draws_tape c (n := keyBits long / 8) (by omega)) (draws_tape _ (n := 16) (by simp [l])))
  rcases r with k | _
  swap; · cases m
  obtain ⟨κ, -, hk⟩ := m
  obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists ((verifies cap g X long hc hX).writePub _ _ hk.pub)
  obtain ⟨y, ey, -⟩ := WP.spec_imp_exists ((evaluates cap g X long hc hX).label _ _ _ x k κ reads hk)
  obtain ⟨r, er, p⟩ := WP.spec_imp_exists ((complete cap g X long hc hX).labels _ Rotatable.tape s _ _ k κ u.to_slice xs hk (by simpa using hu)
    (by simp [hs]) (draws_tape s (n := 224) hs.ge) n)
  rcases r with _ | a
  · exact (st p).elim
  obtain ⟨⟨o, t'⟩, e₁, e₂⟩ := of_bind_ok er
  obtain ⟨π, v, eo, ev, -⟩ := written_some e₂
  rcases o with _ | _ <;> cases eo
  exact ⟨k, t, u, y, π, t', v, e, eu, ey, e₁, ev⟩
omit X in
theorem some_of {α β : Type} {r : core.result.Result α error.Error} {k : α → Result (Option β)} {b}
    (e : (opt r).elim (ok none) k = ok (some b)) : ∃ a, r = .Ok a ∧ k a = ok (some b) := by
  rcases r with a | _
  exacts [⟨a, rfl, e⟩, nomatch Result.ok_injective e]
omit X in
theorem checked_some {α β γ : Type} {p : Result (core.result.Result α error.Error)} {c : α → Result (core.result.Result β error.Error)}
    {f : β → γ} {y} (e : Option.map f <$> checked p c = ok (some y)) : ∃ a b, p = ok (.Ok a) ∧ c a = ok (.Ok b) := by
  rw [map_eq_pure_bind] at e
  obtain ⟨_ | b, e, e'⟩ := of_bind_ok e
  · cases Result.ok_injective e'
  obtain ⟨r, er, e⟩ := of_bind_ok e
  obtain ⟨a, rfl, e₁⟩ := some_of e
  rw [map_eq_pure_bind] at e₁
  obtain ⟨_ | _, ec, e₂⟩ := of_bind_ok e₁ <;> cases Result.ok_injective e₂
  exact ⟨a, b, er, ec⟩
variable {g : Table cap} (hc : 2 ^ 25 ≤ cap) (hX : Computes X g)
include hc hX
theorem secret_of (long odd : Bool) : ∃ (sk pk : Octets) (k κ : _), keys.SecretKey.from_bytes (size long) sk = ok (.Ok k) ∧
    IsSecret g long k κ ∧ κ.2.odd = odd ∧ bytes pk.val = writePub κ.2 := by
  have := keyBits_range long
  let sk : Octets := .from (unbytes (.replicate (keyBits long / 8 + 16) (cond odd 1 0))) (by have := Rust.usize_big; simp; omega)
  obtain ⟨r, er, m⟩ := WP.spec_imp_exists ((evaluates cap g X long hc hX).readSecret sk)
  rw [readSecret, Slice.from_val, Rust.bytes_unbytes, if_pos List.length_replicate, val_map] at m
  rcases r with k | _
  swap; · cases m
  obtain ⟨_, ⟨⟩, hk⟩ := m
  obtain ⟨u, -, hu⟩ := WP.spec_imp_exists ((verifies cap g X long hc hX).writePub _ _ hk.pub)
  refine ⟨sk, u.to_slice, k, _, er, hk, ?_, by simpa using hu⟩
  simp only [secret, pub, val_bind, val_map, val_pure, List.drop_replicate, Nat.add_sub_cancel_left]
  cases odd <;> decide
/-- The server's provers return proofs, and the parsers and verifiers accept them. -/
theorem proofs_met (st : ¬ Stalls g) (long : Bool) (x : Octets) : ∃ (sk sk' pk pk' : Octets) (k k' : _) (s : List U8),
    keys.SecretKey.from_bytes (size long) sk = ok (.Ok k) ∧ keys.SecretKey.from_bytes (size long) sk' = ok (.Ok k') ∧
    (∃ π t v u p, direct.SecretKey.prove_knowledge Rotatable.tape k s = ok (.Ok π, t) ∧ direct.KeyProof.to_bytes π = ok v ∧
      keys.PublicKey.from_bytes (size long) pk = ok (.Ok u) ∧ direct.KeyProof.from_bytes (size long) v.deref = ok (.Ok p) ∧
      direct.PublicKey.verify_knowledge u p = ok (.Ok ())) ∧
    (∃ h π t v u p y o, direct.SecretKey.prove asIs Rotatable.tape k (.from [x] h) s = ok (.Ok π, t) ∧ π.to_bytes = ok v ∧
      keys.PublicKey.from_bytes (size long) pk = ok (.Ok u) ∧ direct.DirectProof.from_bytes (size long) v.deref = ok (.Ok p) ∧
      direct.PublicKey.verify asIs u (.from [x] h) p = ok (.Ok y) ∧ verdict long (.labels pk (.from [x] h)) v.deref = ok (some o)) ∧
    ∃ y y' r π r' t v u u', rotation.Rotator.impl.new k k' = ok (.Ok r) ∧ y.val.mapM r.relabel = ok y'.val ∧
      rotation.Rotator.prove Rotatable.tape r y y' s = ok (.Ok π, r', t) ∧ rotation.RotationProof.to_bytes π = ok v ∧
      keys.PublicKey.from_bytes (size long) pk = ok (.Ok u) ∧ keys.PublicKey.from_bytes (size long) pk' = ok (.Ok u') ∧
      audit u u' y y' v.deref = ok (some ()) := by
  obtain ⟨sk, pk, k, κ, e, hk, o, hp⟩ := secret_of hc hX long true
  obtain ⟨sk', pk', k', κ', e', hk', o', hp'⟩ := secret_of hc hX long false
  obtain ⟨s, hs⟩ : ∃ s : List U8, s.length = 2 ^ 15 := ⟨.replicate _ 0#u8, List.length_replicate⟩
  have C := complete cap g X long hc hX
  have part {n} (h : n ≤ 2 ^ 15) : (bytes (s.take n)).length = n := by simp [hs]; omega
  have back {t y α} {w : α → Result (alloc.vec.Vec U8)} {r m} (e : written w r = ok m) (p : Passes g long t y m) :
      ∃ π v, r = .Ok π ∧ w π = ok v ∧ verdict long t v.deref = ok (some y) := by
    rcases m with _ | b
    · exact (st p).elim
    obtain ⟨π, v, eo, ev, ec⟩ := written_some e
    obtain ⟨π', eπ, vd⟩ := p
    obtain rfl : π' = v.deref := Slice.ext _ _ (Rust.bytes_injective (by simpa [eπ] using ec.symm))
    rcases r with _ | _ <;> cases eo
    exact ⟨π, v, rfl, ev, vd⟩
  refine ⟨sk, sk', pk, pk', k, k', s, e, e', ?_, ?_, ?_⟩
  · obtain ⟨m, em, p⟩ := WP.spec_imp_exists (C.key _ Rotatable.tape s _ _ k κ pk hk hp (part (by omega)) (draws_tape s (by omega)))
    obtain ⟨⟨_, t⟩, e₁, e₂⟩ := of_bind_ok em
    obtain ⟨π, v, rfl, ev, vd⟩ := back e₂ p
    obtain ⟨_, eu, vd⟩ := of_bind_ok vd
    obtain ⟨u, rfl, ve⟩ := some_of vd
    obtain ⟨p, _, a, b⟩ := checked_some ve
    exact ⟨π, t, v, u, p, e₁, ev, eu, a, b⟩
  · have h : [x].length ≤ Usize.max := by have := Rust.usize_big; simp; omega
    obtain ⟨m, em, p⟩ := WP.spec_imp_exists (C.labels _ Rotatable.tape s _ _ k κ pk (.from [x] h) hk hp (part (by omega))
      (draws_tape s (by omega)) (by simp))
    obtain ⟨⟨_, t⟩, e₁, e₂⟩ := of_bind_ok em
    obtain ⟨π, v, rfl, ev, vd⟩ := back e₂ p
    obtain ⟨_, eu, vd'⟩ := of_bind_ok vd
    obtain ⟨u, rfl, ve⟩ := some_of vd'
    obtain ⟨p, y, a, b⟩ := checked_some ve
    exact ⟨h, π, t, v, u, p, y, _, e₁, ev, eu, a, b, vd⟩
  · obtain ⟨r, er, m⟩ := relabels (evaluates cap g X long hc hX) hk hk'
    rcases r with r | _
    swap; · exact absurd (o.symm.trans (m.trans o')) (by simp)
    obtain ⟨y, hy⟩ : ∃ y : List keys.Label, y.length = 2 ^ (15 + 0) := ⟨.replicate _ (Array.repeat 40#usize 0#u8), List.length_replicate⟩
    obtain ⟨z, ez, mz⟩ := m.2 y
    have lz : z.length = y.length := by simpa using congrArg List.length mz
    have := Rust.usize_big
    obtain ⟨m, em, p⟩ := WP.spec_imp_exists (C.rotation _ Rotatable.tape s _ _ k k' κ κ' pk pk' r r (.from y (by omega)) (.from z (by omega)) 0
      hk hk' hp hp' er rfl (by simpa only [Slice.from_val] using mz) (by omega) (by rwa [Slice.from_val]) (part (by omega)) (draws_tape s (by omega)))
    obtain ⟨⟨_, r', t⟩, e₁, e₂⟩ := of_bind_ok em
    obtain ⟨π, v, rfl, ev, vd⟩ := back e₂ p
    obtain ⟨_, eu, vd⟩ := of_bind_ok vd
    obtain ⟨u, rfl, ve⟩ := some_of vd
    obtain ⟨_, eu', ve⟩ := of_bind_ok ve
    obtain ⟨u', rfl, vf⟩ := some_of ve
    rw [map_eq_pure_bind] at vf
    obtain ⟨_ | _, a, vf⟩ := of_bind_ok vf
    · cases Result.ok_injective vf
    exact ⟨_, _, r, π, r', t, v, u, u', er, by simpa only [Slice.from_val] using ez, e₁, ev, eu, eu', a⟩
omit hc hX in
/-- Each order within the limits is answered at all coins, and there are orders of both kinds. -/
theorem serving_met (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (D) : (∀ o : Order, ¬ o.2.large D → ∃ r : (Fin (2 ^ 15) → Fin 256) → Option Bytes,
    ∀ s, proof o (unbytes (.ofFn s)) = ok (r s)) ∧ (∃ o : Order, o.2.large D) ∧ ∃ o : Order, ¬ o.2.large D := by
  refine ⟨fun o n => ⟨_, fun s => proof_eq builds (evaluates cap g _ · hc hX) (proves cap g _ · hc hX) (rotates cap g _ · hc hX) o _ ?_⟩,
    ?_, (false, .key (.new _)), id⟩
  · have := takes_le n
    rw [Rust.unbytes_length, List.length_ofFn]; omega
  · obtain ⟨y, hy⟩ : ∃ y : List keys.Label, y.length = 2 ^ 20 + 1 := ⟨.replicate _ (Array.repeat 40#usize 0#u8), List.length_replicate⟩
    have := Rust.usize_big
    exact ⟨(false, .rotation (.new _) (.new _) (.from y (by omega)) (.new _)), by rw [Task.large, Slice.from_val]; omega⟩
omit hc hX in
/-- The parsers refuse the empty string. -/
theorem refusals_met (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (long : Bool) :
    (∃ e, keys.PublicKey.from_bytes (size long) (.new _) = ok (.Err e)) ∧
    (∃ e, keys.SecretKey.from_bytes (size long) (.new _) = ok (.Err e)) ∧ (∃ e, direct.KeyProof.from_bytes (size long) (.new _) = ok (.Err e)) ∧
    (∃ e, direct.DirectProof.from_bytes (size long) (.new _) = ok (.Err e)) ∧
    ∃ e, rotation.RotationProof.from_bytes (size long) (.new _) = ok (.Err e) := by
  have ⟨_, _, _⟩ := stringBits_le long
  have err {α : Type} {m : Result (core.result.Result α error.Error)} (h : m ⦃ r => opt r = none ⦄) : ∃ e, m = ok (.Err e) := by
    obtain ⟨_, e, h⟩ := WP.spec_imp_exists h
    obtain ⟨_, rfl⟩ := err_of h
    exact ⟨_, e⟩
  have no (s : vole.proof.Shape) (b : Slice U8) (l : b.val = []) a a' a'' : vole.proof.Proof.from_bytes s b ⦃ r => opt r = none ⦄ :=
    WP.spec_mono (from_bytes_shape s a a' a'' b) fun | .Err _, _ => rfl | .Ok p, h => absurd (h p rfl).2 (by rw [l]; simp)
  refine ⟨err (WP.spec_mono ((verifies cap g X long hc hX).readPub _) ?_), err (WP.spec_mono ((evaluates cap g X long hc hX).readSecret _) ?_),
    err (key_proof_spec _ fun s hs => no s _ rfl (by omega) (by omega) (by omega)),
    err (WP.spec_mono (direct_proof_spec (P := fun r => opt r = none) _ fun s b hn hb hs => no s b (by simpa using hb) (by omega) (by omega)
      (by omega)) fun | .Err _, _ => rfl | .Ok p, h => nomatch h.2.1),
    err (rotation_read _ fun e he _ s hs => no s _ rfl (by omega) (by omega) (by omega))⟩
  all_goals
    rintro (_ | _) h
    · obtain ⟨_, h, -⟩ := h
      simp [readPub, readSecret] at h
    · rfl
/-- If all answers are 0, no counter passes, and the prover returns an error. -/
theorem error_of (hg : ∀ z, (g z).val = 0) (xs : Slice Octets) (s : List U8) (hs : s.length = 224) : ∃ k κ e t, IsSecret g long k κ ∧
    direct.SecretKey.prove asIs Rotatable.tape k xs s = ok (.Err e, t) := by
  obtain ⟨k, κ, hk, -⟩ := keys_exist hc hX long false
  obtain ⟨⟨m, t⟩, e, p, -⟩ := WP.spec_imp_exists ((proves cap g X long hc hX).labels _ _ asIs _ xs Rotatable.tape s _ _ k κ reads hk
    (by simp [hs]) (draws_tape s (n := 224) hs.ge))
  have stuck (co s w) : val g ((lookup (cap := cap) long xs.val.length false).prove co s w) = none := by
    by_contra n
    obtain ⟨b, h⟩ := Option.ne_none_iff_exists'.1 n
    simp only [Form.prove, Ops.prove_eq, val_bind, val_map, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨y, hy, -⟩, -⟩ := h
    obtain ⟨a, b, -⟩ := Ops.val_search g _ hy
    simp only [val_map, val_H, out, hg] at a
    split at a
    · exact b ((Option.some.inj a).symm.trans ((chal_zero _).2 (by decide)))
    · cases a
  replace p : m = none := by
    simp only [proveLabels, val_bind, val_map] at p
    rw [p]; split
    exacts [congrArg (Option.map _) (stuck ..), rfl]
  obtain ⟨⟨r, t'⟩, e₁, e₃⟩ := of_bind_ok e
  obtain ⟨m', e₂, e₄⟩ := of_bind_ok e₃
  obtain rfl : m' = none := (Prod.mk.inj (Result.ok_injective e₄)).1.trans p
  rcases r with π | e
  · rw [written, opt, Option.elim_some, map_eq_pure_bind] at e₂
    obtain ⟨_, -, e₂⟩ := of_bind_ok e₂
    cases Result.ok_injective e₂
  · exact ⟨k, κ, e, t', hk, e₁⟩
omit hX X in
theorem error_met (xs : Slice Octets) (s : List U8) (hs : s.length = 224) : ∃ (g : Table cap) (X : Ext) (k κ e t : _), Computes X g ∧
    IsSecret g long k κ ∧ direct.SecretKey.prove asIs Rotatable.tape k xs s = ok (.Err e, t) :=
  have ⟨k, κ, e, t, h⟩ := error_of (X := served_by _) hc (served_computes (flat hc 0)) (fun _ => rfl) xs s hs
  ⟨_, _, k, κ, e, t, served_computes _, h⟩
end VrfRefine.Rotatable.Witness
