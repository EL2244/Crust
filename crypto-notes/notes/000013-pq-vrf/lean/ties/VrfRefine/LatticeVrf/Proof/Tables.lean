import VrfRefine.LatticeVrf.Proof.Abs
import Vrf.Lattice.Proof.Tables
/-! # The crate's tables are the model's -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Vrf.Lattice.Exec in
theorem c_table : IsTable tables.C_TABLE.val cat1.tables.c ∧ cat1.tables.c.length = 17 := by
  rw [← tables1]; unfold tables.C_TABLE
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
open Vrf.Lattice.Exec in
theorem z_table : IsTable tables.Z_TABLE.val cat1.tables.z ∧ cat1.tables.z.length = 381 := by
  rw [← tables1]; unfold tables.Z_TABLE
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
/-- t lists the nonzero thresholds of Gauss(ν). -/
def IsTails (t : List U128) (ν : ℝ) : Prop := (∀ x ∈ t, x.val < 2 ^ 127) ∧ ∀ i, threshold cat1 ν (i + 1) = (nats t).getD i 0
open Vrf.Lattice.Exec in
theorem c_tails : IsTails tables.C_TAILS.val (cat1.var / (4 * cat1.κ)) := by
  have e : nats tables.C_TAILS.val = gc1 := by unfold tables.C_TAILS; decide +kernel
  exact ⟨by unfold tables.C_TAILS; decide +kernel, e ▸ lists.1.2.1⟩
open Vrf.Lattice.Exec in
theorem z_tails : IsTails tables.Z_TAILS.val cat1.var := by
  have e : nats tables.Z_TAILS.val = gz1 := by unfold tables.Z_TAILS; decide +kernel
  exact ⟨by unfold tables.Z_TAILS; decide +kernel, e ▸ lists.1.2.2⟩
end VrfRefine.LatticeVrf
