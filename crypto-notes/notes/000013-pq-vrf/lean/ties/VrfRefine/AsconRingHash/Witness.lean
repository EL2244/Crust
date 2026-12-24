import VrfRefine.AsconRingHash.Proof.Joins
/-! # Controls: calls with another string do not compute the tables -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open ascon_ring_hash Fips204.Keccak

theorem first_bits : ∃ t < 8, sb (shake128 [5]) t ≠ sb (shake128 [6]) t := by
  simp only [shake128_form, sponge_fun, absorb, keccakF_fun]; decide +kernel
/-- The key's point under the domain of inputs. -/
theorem domain_matters (u fill) :
    ¬ Computes { crate with oracle_key_point := oracle.input_point (.new _) } u (tables shake128 u fill) := fun h => by
  obtain ⟨a, e, ha⟩ := spec_imp_exists (input_point_spec (.new _))
  have := h.key
  rw [show ascon_ring_vrf.Ext.oracle_key_point (self := _) = _ from e, spec_ok, state_of ha] at this
  obtain ⟨t, ht, ne⟩ := first_bits
  have := congrFun₂ this 0 (t : ZMod 64)
  simp only [tables, block, bit, ZMod.val_natCast, Nat.mod_eq_of_lt (show t < 64 by omega), Fin.val_zero, mul_zero, zero_add,
    lead_bit (n := 40) _ (show t < 8 * 40 by omega)] at this
  revert this ne
  show sb (shake128 [5]) t ≠ sb (shake128 [6]) t → (if sb (shake128 [6]) t then 1 else 0) = (if sb (shake128 [5]) t then 1 else 0 : ZMod 2) → False
  cases sb (shake128 [5]) t <;> cases sb (shake128 [6]) t <;> decide
end VrfRefine.AsconRingHash
