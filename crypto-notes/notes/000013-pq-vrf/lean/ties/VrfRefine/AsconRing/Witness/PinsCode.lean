import VrfRefine.AsconRing.Proof.GamesCodeRing
/-! # Pins: the scheme of the games is what the translated calls return, for all outside calls -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Result Rust Classical ascon_ring_vrf Common
variable (X : Ext) (u : params.Suite)
/-- The strings l parse to the keys of s. -/
def Parsed (l : List strings.PK) (s : Slice keys.PublicKey) : Prop :=
  List.Forall₂ (fun b k => keys.PublicKey.from_bytes (arr 40#usize b) = ok k) l s.val
theorem onRing_eq {α l s r} (h : Parsed l s) (e : ring.Ring.new s = ok r) (x m k) : onRing (α := α) X u l x m k =
    (unwrap r).bind fun r => (got (k ⟨u, r, x, m⟩)).bind unwrap := by
  have a {l : List strings.PK} {v} (h : List.Forall₂ (fun b k => keys.PublicKey.from_bytes (arr 40#usize b) = ok k) l v) :
      l.mapM (fun b => keys.PublicKey.from_bytes (arr 40#usize b)) = ok v := by
    induction h with
    | nil => rfl
    | cons j _ ih => rw [List.mapM_cons, j, ih, bind_tc_ok, bind_tc_ok]; rfl
  have b : Slice.from s.val s.property = s := Slice.ext _ _ (Slice.from_val ..)
  simp only [onRing, a h, bind_tc_ok, dif_pos s.property, b, e]
  cases r
  exacts [rfl, by rw [got_ok]; rfl]
/-- The verifier: on a ring that loads, the output that the crate returns, and nothing on an error or a panic. -/
theorem verify_pins {l s} (h : Parsed l s) (x m π) :
    (∀ r, ring.Ring.new s = ok (.Ok r) → (∀ y, verifyBytes ⟨u, r, x, m⟩ π = ok (.Ok y) → (code X u).verify l x m π = some (out y)) ∧
      (∀ e, verifyBytes ⟨u, r, x, m⟩ π = ok (.Err e) → (code X u).verify l x m π = none) ∧
      ∀ e, verifyBytes ⟨u, r, x, m⟩ π = fail e → (code X u).verify l x m π = none) ∧
    ∀ e, ring.Ring.new s = ok (.Err e) → (code X u).verify l x m π = none := by
  refine ⟨fun r e => ⟨fun y v => ?_, fun y v => ?_, fun y v => ?_⟩, fun _ e => ?_⟩ <;>
    simp only [code, onRing_eq X u h e, unwrap, Option.bind_some, Option.bind_none]
  · rw [v, got_ok]; rfl
  · rw [v, got_ok]; rfl
  · rw [v, got_fail]; rfl
  · rfl
/-- The prover: the bytes that the crate returns on uniform coins, and the empty string on an error. -/
theorem prove_pins {l s} (h : Parsed l s) (x m) {b k} (hk : keys.SecretKey.from_bytes (arr 20#usize b) = ok k) :
    (∀ r (f : (Fin 60 → Fin 256) → core.result.Result (Std.Array U8 4428#usize) error.Error), ring.Ring.new s = ok (.Ok r) →
      (∀ c, proveBytes k ⟨u, r, x, m⟩ (arr 60#usize c) = ok (f c)) →
      (code X u).prove b l x m () = (unif (Fin 60 → Fin 256)).map fun c =>
        (some (match f c with | .Ok π => π.to_slice | .Err _ => empty), ())) ∧
    ∀ e, ring.Ring.new s = ok (.Err e) → (code X u).prove b l x m () = .pure (some empty, ()) := by
  refine ⟨fun r f e v => ?_, fun _ e => ?_⟩ <;> simp only [code, onRing_eq X u h e, unwrap, Option.bind_some, Option.bind_none]
  · refine congrArg (PMF.map · _) (funext fun c => ?_)
    rw [secret, hk, bind_tc_ok, v c, got_ok]
    cases f c <;> rfl
  · exact PMF.map_const ..
/-- Keys and outputs: the secret key is uniform, and the public key and the output are the bytes that the crate returns. -/
theorem key_pins : (∀ f : strings.SK → Std.Array U8 40#usize, (∀ b, ∃ k p, keys.SecretKey.from_bytes (arr 20#usize b) = ok k ∧
      k.public_key = ok p ∧ keys.PublicKey.to_bytes p = ok (f b)) →
      (code X u).keygen = (unif (Fin 20 → Fin 256)).map fun b => (Rust.fixed 40 (f b).val, b)) ∧
    ∀ b k x, keys.SecretKey.from_bytes (arr 20#usize b) = ok k →
      (∀ y, k.evaluate x = ok y → (code X u).eval b x = some (out y)) ∧ ∀ e, k.evaluate x = fail e → (code X u).eval b x = none := by
  refine ⟨fun f h => congrArg (PMF.map · _) (funext fun b => ?_), fun b k x e => ⟨fun y v => ?_, fun y v => ?_⟩⟩
  · obtain ⟨k, p, e₁, e₂, e₃⟩ := h b
    rw [secret, e₁, bind_tc_ok, e₂, bind_tc_ok, e₃, got_ok]; rfl
  · dsimp only [code]; rw [secret, e, bind_tc_ok, v, got_ok]; rfl
  · dsimp only [code]; rw [secret, e, bind_tc_ok, v, got_fail]; rfl
end VrfRefine.AsconRing
