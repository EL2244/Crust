import VrfRefine.AsconRingRaw.Main
import VrfRefine.AsconRingRaw.Witness
/-! # Pins: the claims read the code and the oracle -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash (crate)
variable {L : ℕ}
/-- Each claim is played with the code, in a family that holds the crate at SHAKE128. -/
theorem always_reads (hL : 9624 ≤ L) : ∃ X : (Bytes → Fin L → Fin 256) → Ext, X (shake L) = crate ∧
    ∀ P, Always P → ∀ κ, P κ fun G => code (X G) .Shake :=
  let ⟨X, f, e, _⟩ := family_met hL; ⟨X, e, fun _ h κ => h κ L hL X f⟩
/-- For all outside calls, the code's steps are what the translated calls return. -/
theorem code_reads (X : Ext) (u) (l : List strings.PK) (x m : Slice U8) (v : Slice keys.PublicKey) (r)
    (e : (l.mapM fun b => keys.PublicKey.from_bytes (arr 40#usize b)) = ok v.val) (e' : ring.Ring.new v = ok (.Ok r)) :
    (∀ π o, verifyBytes ⟨u, r, x, m⟩ π = ok o → (code X u).verify l x m π = (unwrap o).map out) ∧
    (∀ s k (f : (Fin 60 → Fin 256) → _), AsconRing.secret s = ok k → (∀ c, proveBytes k ⟨u, r, x, m⟩ (arr 60#usize c) = ok (f c)) →
      (code X u).prove s l x m () = (unif _).map fun c => (some ((unwrap (f c)).elim empty (·.to_slice)), ())) ∧
    (∀ s (k : keys.SecretKey) y, AsconRing.secret s = ok k → k.evaluate x = ok y → (code X u).eval s x = some (out y)) ∧
    ∀ f : strings.SK → Array U8 40#usize, (∀ s, ∃ (k : keys.SecretKey) (p : keys.PublicKey), AsconRing.secret s = ok k ∧ k.public_key = ok p ∧
      keys.PublicKey.to_bytes p = ok (f s)) →
      (code X u).keygen = (unif (Fin 20 → Fin 256)).map fun s => (Rust.fixed 40 (f s).val, s) := by
  have on {α} (k : proof.Statement → Result (core.result.Result α error.Error)) (o) (h : k ⟨u, r, x, m⟩ = ok o) : onRing X u l x m k = unwrap o := by
    simp only [onRing, e, bind_tc_ok, dif_pos v.property]
    rw [show Slice.from v.val v.property = v from (Slice.eq_iff ..).2 (by simp), e', bind_tc_ok]
    dsimp only; rw [h, got_ok]; rfl
  refine ⟨fun π o h => congrArg (Option.map out) (on (verifyBytes · π) o h), fun s k f h h' => ?_, fun s k y h h' => ?_, fun f h => ?_⟩
  · refine congrArg (PMF.map · _) (funext fun c => ?_)
    rw [on _ (f c) (by rw [h, bind_tc_ok]; exact h' c)]; rfl
  · show Option.map out (got _) = _
    rw [h, bind_tc_ok, h', got_ok]; rfl
  · refine congrArg (PMF.map · _) (funext fun s => ?_)
    obtain ⟨k, p, a, b, c⟩ := h s
    rw [a, bind_tc_ok, b, bind_tc_ok, c, got_ok]; rfl
/-- A player with a call of each kind and a request keeps the limits. -/
theorem asks_met {C : Type} {RC : C → Type} (c : C) : Asks (L := L) (RC := RC) (fun _ : Unit =>
    .ask (.inl [5]) fun _ => .ask (.inl [0]) fun _ => .ask (.inl [7]) fun _ => .ask (.inr c) fun _ => .ret ()) 1 1 1 1 := fun _ => by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩⟩
end VrfRefine.AsconRingRaw
