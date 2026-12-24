import VrfRefine.Rotatable.Witness.Hiding
/-! # The parties of the games return what the translated calls return, for all outside calls -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency.Bytes Common
open Rust (bytes unbytes)
open Play
variable {cap : ℕ} [X : Ext] {long odd : Bool}

theorem keygen_pin : ∃ f, (vrf (cap := cap) long odd).keygen = f <$> sample (unif (Fin (keyBits long / 8 + 16) → Fin 256)) ∧
    ∀ b k t u, keys.SecretKey.generate Rotatable.tape (size long) (parity odd) (unbytes (.ofFn b)) = ok (.Ok k, t) →
      k.public.to_bytes = ok u → f b = (u.to_slice, some k) :=
  ⟨_, rfl, fun b k t u e e' => by simp only [e, e', bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, keys.SecretKey.public_key, got_ok,
    Option.getD_some]⟩
theorem eval_pin (pk k x y) (e : keys.SecretKey.label asIs k x = ok y) : (vrf (cap := cap) long odd).eval pk (some k) x = pure (some (lab y)) := by
  simp only [Option.bind_some, e, map_ok, got_ok]; rfl
theorem prove_pin (pk k x a t) (h : (a.1.1 ++ x :: a.1.2.1).length ≤ Usize.max) :
    (∀ π v, direct.SecretKey.prove asIs Rotatable.tape k (.from _ h) a.1.2.2 = ok (.Ok π, t) → π.to_bytes = ok v →
      (vrf (cap := cap) long odd).prove pk (some k) x a = pure ((some (a.1.1, a.1.2.1, v.deref), ()), some k)) ∧
    ∀ e, direct.SecretKey.prove asIs Rotatable.tape k (.from _ h) a.1.2.2 = ok (.Err e, t) →
      (vrf (cap := cap) long odd).prove pk (some k) x a = pure ((none, ()), some k) :=
  ⟨fun π v e e' => by simp only [Option.bind_some, dif_pos h, e, e', bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, got_ok],
    fun _ e => by simp only [Option.bind_some, dif_pos h, e, bind_tc_ok, uncurry_apply_pair, opt, Option.elim_none, got_ok]⟩
theorem verify_pin (pk x) (π : Among) (h : (π.1 ++ x :: π.2.1).length ≤ Usize.max) (o)
    (e : verdict long (.labels pk (.from _ h)) π.2.2 = ok o) :
    (vrf (cap := cap) long odd).verify pk x π = pure (o.bind (·[π.1.length]?)) := by
  simp only [dif_pos h, e, got_ok]
/-- The verdict is that of the parsers and the verifiers. -/
theorem verdict_pin (pk pk' π k k') (e : keys.PublicKey.from_bytes (size long) pk = ok (.Ok k))
    (e' : keys.PublicKey.from_bytes (size long) pk' = ok (.Ok k')) :
    (∀ p r, direct.KeyProof.from_bytes (size long) π = ok (.Ok p) → direct.PublicKey.verify_knowledge k p = ok r →
      verdict long (.key pk) π = ok ((opt r).map fun _ => [])) ∧
    (∀ xs p r, direct.DirectProof.from_bytes (size long) π = ok (.Ok p) → direct.PublicKey.verify asIs k xs p = ok r →
      verdict long (.labels pk xs) π = ok ((opt r).map (·.val.map lab))) ∧
    ∀ y y' o, audit k k' y y' π = ok o → verdict long (.rotation pk pk' y y') π = ok (o.map fun _ => []) := by
  refine ⟨fun p r a b => ?_, fun xs p r a b => ?_, fun y y' o a => ?_⟩ <;>
    simp only [verdict, parsed, checked, bind_tc_ok, opt, Option.elim_some, map_ok, *]
/-- The server's proof is the bytes that the provers write. -/
theorem proof_pin (sk sk' s k k') (e : keys.SecretKey.from_bytes (size long) sk = ok (.Ok k))
    (e' : keys.SecretKey.from_bytes (size long) sk' = ok (.Ok k')) :
    (∀ π t v, direct.SecretKey.prove_knowledge Rotatable.tape k s = ok (.Ok π, t) → direct.KeyProof.to_bytes π = ok v →
      proof (long, .key sk) s = ok (some (bytes v.val))) ∧
    (∀ xs π t v, direct.SecretKey.prove asIs Rotatable.tape k xs s = ok (.Ok π, t) → π.to_bytes = ok v →
      proof (long, .labels sk xs) s = ok (some (bytes v.val))) ∧
    ∀ y y' r π r' t v, rotation.Rotator.impl.new k k' = ok (.Ok r) → y.val.mapM r.relabel = ok y'.val →
      rotation.Rotator.prove Rotatable.tape r y y' s = ok (.Ok π, r', t) → rotation.RotationProof.to_bytes π = ok v →
      proof (long, .rotation sk sk' y y') s = ok (some (bytes v.val)) := by
  refine ⟨fun π t v a b => ?_, fun xs π t v a b => ?_, fun y y' r π r' t v a b c d => ?_⟩ <;>
    simp only [proof, opened, written, bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, map_ok, if_true, Function.comp_apply, *]
/-- An error of a parser is a refusal. -/
theorem refusal_pin (pk pk' π k e xs y y') : (keys.PublicKey.from_bytes (size long) pk = ok (.Err e) → verdict long (.key pk) π = ok none ∧
      verdict long (.labels pk xs) π = ok none ∧ verdict long (.rotation pk pk' y y') π = ok none) ∧
    (keys.PublicKey.from_bytes (size long) pk = ok (.Ok k) →
      (direct.KeyProof.from_bytes (size long) π = ok (.Err e) → verdict long (.key pk) π = ok none) ∧
      (direct.DirectProof.from_bytes (size long) π = ok (.Err e) → verdict long (.labels pk xs) π = ok none) ∧
      (keys.PublicKey.from_bytes (size long) pk' = ok (.Err e) → verdict long (.rotation pk pk' y y') π = ok none)) ∧
    ∀ k', (rotation.Rotation.new k k' = ok (.Err e) → audit k k' y y' π = ok none) ∧ ∀ r, rotation.Rotation.new k k' = ok (.Ok r) →
      (rotation.RotationProof.from_bytes k.size π = ok (.Err e) → audit k k' y y' π = ok none) ∧
      ∀ p o, rotation.RotationProof.from_bytes k.size π = ok (.Ok p) → r.verify y y' p = ok o → audit k k' y y' π = ok (opt o) := by
  refine ⟨fun a => ⟨?_, ?_, ?_⟩, fun a => ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩, fun k' => ⟨fun a => ?_, fun r a => ⟨fun b => ?_, fun p o b c => ?_⟩⟩⟩ <;>
    simp only [verdict, parsed, audit, checked, bind_tc_ok, opt, Option.elim_some, Option.elim_none, map_ok, Option.map_none, *]
/-- An error of a parser or a prover gives no proof, and so do false rows. -/
theorem silence_pin (sk sk' s k e xs y y') : (keys.SecretKey.from_bytes (size long) sk = ok (.Err e) → proof (long, .key sk) s = ok none ∧
      proof (long, .labels sk xs) s = ok none ∧ proof (long, .rotation sk sk' y y') s = ok none) ∧
    (keys.SecretKey.from_bytes (size long) sk = ok (.Ok k) →
      (∀ t, direct.SecretKey.prove_knowledge Rotatable.tape k s = ok (.Err e, t) → proof (long, .key sk) s = ok none) ∧
      (∀ t, direct.SecretKey.prove asIs Rotatable.tape k xs s = ok (.Err e, t) → proof (long, .labels sk xs) s = ok none) ∧
      (keys.SecretKey.from_bytes (size long) sk' = ok (.Err e) → proof (long, .rotation sk sk' y y') s = ok none) ∧
      ∀ k', keys.SecretKey.from_bytes (size long) sk' = ok (.Ok k') →
        (rotation.Rotator.impl.new k k' = ok (.Err e) → proof (long, .rotation sk sk' y y') s = ok none) ∧
        ∀ r z, rotation.Rotator.impl.new k k' = ok (.Ok r) → y.val.mapM r.relabel = ok z →
          (z ≠ y'.val → proof (long, .rotation sk sk' y y') s = ok none) ∧
          ∀ t, rotation.Rotator.prove Rotatable.tape r y y' s = ok (.Err e, t) → proof (long, .rotation sk sk' y y') s = ok none) := by
  refine ⟨fun a => ⟨?_, ?_, ?_⟩, fun a => ⟨fun t b => ?_, fun t b => ?_, fun b => ?_, fun k' b => ⟨fun c => ?_,
    fun r z c d => ⟨fun n => ?_, fun ⟨_, _⟩ n => ?_⟩⟩⟩⟩ <;>
    simp only [proof, opened, written, bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, Option.elim_none, if_false, ite_self, *]
/-- The server passes a hash call on, refuses a large order, and answers any other with that proof, at uniform coins. -/
theorem serving_pin (D) : (∀ a, serving (cap := cap) D X (pure a) = pure a) ∧
    (∀ (β : Type) (l : PMF β) k, serving (cap := cap) D X (sample l >>= k) = sample l >>= fun b => serving D X (k b)) ∧
    (∀ z k, serving D X (call (R := Two (Ans cap) fun _ => Option Bytes) (.inl z) >>= k) = call z >>= fun v => serving D X (k v)) ∧
    ∀ o k, (o.2.large D → serving D X (call (R := Two (Ans cap) fun _ => Option Bytes) (.inr o) >>= k) = serving D X (k none)) ∧
      ∀ r : (Fin (2 ^ 15) → Fin 256) → Option Bytes, ¬ o.2.large D → (∀ s, proof o (unbytes (.ofFn s)) = ok (r s)) →
        serving D X (call (R := Two (Ans cap) fun _ => Option Bytes) (.inr o) >>= k) =
          sample (unif (Fin (2 ^ 15) → Fin 256)) >>= fun s => serving D X (k (r s)) := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => ?_, fun _ _ => ⟨fun n => ?_, fun r n e => ?_⟩⟩ <;> rw [serving, via_bind, via_call]
  · rfl
  · simp only [if_pos n, pure_bind]; rfl
  · simp only [if_neg n, e, got_ok, bind_map_left]; rfl
end VrfRefine.Rotatable.Witness
