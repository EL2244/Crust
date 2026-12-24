import VrfRefine.AsconVrfHash.Main
import VrfRefine.AsconVrf.Statement.Sets
import VrfRefine.Primitives.Main
import Fips204.Witness.Keccak
/-! # Known answers, and an altered call that fails the claim -/
namespace VrfRefine.AsconVrfHash.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak ascon_vrf_hash Vrf.Symmetric.Coded
open Common (Bytes)
open AsconVrf (text Computes shake bits)

theorem byte_eq (x : Bytes) {i : ℕ} (h : i < 136) : (shake256 x i).val = Twin.hN x 1 / 256 ^ i % 256 :=
  shake256_form ▸ Twin.sponge_eq 136 (by omega) _ (by decide) x 1 i (by omega)
/-- The point of the seed 0, 1, .., 15 starts as in Python's hashlib, and the ciphers give the examples of FIPS 197. -/
theorem known_answers :
    (∀ a, text a = (List.range 16).map (.ofNat 256) → oracle.key_point a ⦃ r => (bytes r.val).take 4 = [181, 25, 157, 206] ⦄) ∧
    (oracle.aes128 0x0f0e0d0c0b0a09080706050403020100#u128 >>= (oracle.encrypt128 · 0xffeeddccbbaa99887766554433221100#u128))
      ⦃ y => y.val = 0x5ac5b47080b7cdd830047b6ad8e0c469 ⦄ ∧
    (oracle.aes256 (arr _ fun i => .ofNat 256 i) >>= (oracle.encrypt256 · 0xffeeddccbbaa99887766554433221100#u128))
      ⦃ y => y.val = 0x8960494b9049fceabf456751cab7a28e ⦄ := by
  refine ⟨fun a e => spec_mono (digests_refine.point a) fun r h => ?_,
    spec_bind (ciphers_refine.with128 _) fun c h => spec_mono (h.1 _) fun y h => ?_,
    spec_bind (ciphers_refine.with256 _) fun c h => spec_mono (h.1 _) fun y h => ?_⟩
  · rw [h, e]
    refine List.ext_getElem (by simp [Refine.Mldsa.read]) fun i h1 h2 => Fin.ext ?_
    have hi : i < 4 := by simpa using h2
    simp only [Refine.Mldsa.read, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
    refine (byte_eq _ (by omega)).trans ?_
    interval_cases i <;> decide +kernel +revert
  · exact congrArg BitVec.toNat (h.trans Primitives.aes_vectors.1)
  · refine congrArg BitVec.toNat (h.trans (.trans ?_ Primitives.aes_vectors.2))
    rw [bytes_arr]; congr 1
/-- A module that draws the first matrix under the byte of the second does not compute the tables. -/
theorem tag_matters (s) : IsEmpty (@Computes { crate with oracle_first_matrix := oracle.second_matrix } s (fips s)) := ⟨fun c => by
  obtain ⟨r, e, h⟩ := spec_imp_exists (digests_refine.second (.new _))
  have h' : oracle.second_matrix (.new _) ⦃ _ ⦄ := c.first (.new _)
  rw [e, spec_ok] at h'
  have t (u) : string (u, text (.new _)) = [tag u] := rfl
  have f (x) : shake (fips s) .first x = start 256 (shake256 (string (.first, x))) := rfl
  have := congrFun ((h.bits (n := 256) (by simp)).symm.trans (h'.trans (f _))) ⟨1, by decide⟩
  simp only [start] at this
  rw [t, t, byte_eq _ (by omega), byte_eq _ (by omega)] at this
  revert this; decide +kernel⟩
/-- The tables of the three sets are alike, so the crate has one function for all sets. -/
theorem fips_alike (s s') : AsconVrf.Alike (fips s) (fips s') := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
/-- The joined module is the translated one, call by call. -/
theorem crate_reads : let C := crate
    C.oracle_key_point = oracle.key_point ∧ C.oracle_first_matrix = oracle.first_matrix ∧
    C.oracle_second_matrix = oracle.second_matrix ∧ C.oracle_input_point = oracle.input_point ∧ C.oracle_output = oracle.output ∧
    C.oracle_salt = oracle.salt ∧ C.oracle_coins = oracle.coins ∧ C.oracle_first_message = oracle.first_message ∧
    C.oracle_second_message = oracle.second_message ∧ C.oracle_third_message = oracle.third_message ∧
    C.oracle_challenge = oracle.challenge ∧ C.oracle_digest = oracle.digest ∧ C.oracle_aes128 = oracle.aes128 ∧
    C.oracle_encrypt128 = oracle.encrypt128 ∧ C.oracle_encrypt128_all = oracle.encrypt128_all ∧ C.oracle_aes256 = oracle.aes256 ∧
    C.oracle_encrypt256 = oracle.encrypt256 ∧ C.oracle_encrypt256_counters = oracle.encrypt256_counters ∧
    C.oracle_keystream = oracle.keystream :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end VrfRefine.AsconVrfHash.Witness
