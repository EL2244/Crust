import VrfRefine.Rotatable.Witness
/-! # A generator that returns an error -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency.Bytes
open Common (Bytes)

/-- A generator that reads a tape, and returns an error if the tape is too short. -/
def short : rng.CryptoRng Bytes where
  fill s buf := if buf.val.length ≤ s.length then tape.fill s buf else ok (.Err (.Randomness .UnexpectedEof), s, buf)
theorem short_draws (b s : Bytes) : Draws short (b ++ s) b s := fun buf h => by
  simp only [short, h, List.length_append, Nat.le_add_right, if_true]
  exact draws b s buf h
/-- It fails exactly when it is asked for more than it has. -/
theorem short_fails (s : Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) : Fails short s n ↔ s.length < n := by
  refine ⟨fun h => not_le.1 fun c => ?_, fun h buf e => ?_⟩
  · have := h (.from (.replicate n 0#u8) (by have := Rust.usize_big; simp; omega)) (by simp)
    simp only [short, tape, Slice.from_val, List.length_replicate, c, if_true, dif_pos] at this
    cases (spec_ok _).1 this
  · simp only [short, if_neg (show ¬ buf.val.length ≤ s.length by omega)]
    exact (spec_ok _).2 rfl
/-- A tape that ends after the key gives no key pair, and a tape of 223 bytes gives no proof. -/
theorem stopped {cap : ℕ} {g : Table cap} [X : Ext] (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (long odd : Bool) :
    keys.SecretKey.generate short (size long) (parity odd) (.replicate (keyBits long / 8) 0) ⦃ r _ => opt r = none ⦄ ∧
    ∃ sk k, IsSecret g long sk k ∧ direct.SecretKey.prove_knowledge short sk (.replicate 223 0) ⦃ r _ => opt r = none ⦄ := by
  obtain ⟨sk, k, hk, -⟩ := keys_exist hc hX long odd
  exact ⟨(stops cap g X long hc hX).second _ short _ [] odd _ List.length_replicate (List.append_nil _ ▸ short_draws _ [])
    ((short_fails _ (by omega)).2 (by simp)),
    sk, k, hk, (stops cap g X long hc hX).key _ short _ sk k hk ((short_fails _ (by omega)).2 (by rw [List.length_replicate]; omega))⟩
end VrfRefine.Rotatable.Witness
