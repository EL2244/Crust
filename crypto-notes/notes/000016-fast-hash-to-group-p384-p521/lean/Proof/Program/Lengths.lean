import Proof.Program.Names
import Gen.Counts
/-! # Lengths, presence and openness of functions, by evaluation -/
namespace HashToGroup.Program
open Code

theorem lengths : ∀ B ∈ [B384, B521, B384Lanes, B521Lanes],
    let wide := if B.L = 48 then 72 else 98
    ∀ g ∈ [(2 * B.L, ["derive_a", "derive_a_serial", "derive_b", "derive_c", "derive_ac", "derive_c_gcd", "derive_d",
        "fourth_root_written", "fourth_root_shared", "fourth_root_forward", "fourth_root_inverse_in_power", "total_twice",
        "total_twice_serial", "two_symbols", "sixth_root", "sixth_root_inverse_in_power", "swiftec"], 1),
      (B.L, ["total_branch"], 1), (4 * B.L, ["derive_b_x2", "fourth_root_forward_x2"], 2),
      (wide, ["sswu_encode", "sswu_encode_inverse_in_power"], 1),
      (2 * wide, ["sswu_hash", "sswu_hash_serial", "sswu_hash_forward", "sswu_hash_inverse_in_power"], 1)],
    ∀ f ∈ g.2.1, ∀ s ∈ [("_projective", 3 * B.n), ("_affine", 2 * B.L), ("_x_only", 2 * B.n)],
      ∀ l ∈ B.lengths (f ++ s.1), l = (g.1, g.2.2 * s.2) := by
  unfold Build.lengths
  by_names

theorem entries : (∀ B ∈ [B384, B384Lanes], ∀ e ∈ counts384, (B.lengths e.1).isSome) ∧
    (∀ B ∈ [B521, B521Lanes], ∀ e ∈ counts521, (B.lengths e.1).isSome) ∧ counts384.length = 41 ∧ counts521.length = 40 := by
  unfold Build.lengths
  by_names

theorem open_routines : (∀ B ∈ [B384, B521, B384Lanes, B521Lanes], B.Leaves B.bound) ∧
    R384.Leaves (inRuns384.map (R384.libName ·.1)) ∧ R521.Leaves (inRuns521.map (R521.libName ·.1)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Build.Leaves]
  refine ⟨⟨⟨?_, nodup_of coded384 ?_, ?_⟩, ⟨?_, nodup_of coded521 ?_, ?_⟩, ⟨?_, nodup_of coded384Lanes ?_, ?_⟩, ?_,
    nodup_of coded521Lanes ?_, ?_⟩, ⟨?_, nodup_of coded384Runs ?_, ?_⟩, ?_, nodup_of coded521Runs ?_, ?_⟩ <;> decide +kernel

theorem fit : Fit B384 R384 Field.code portable384 inRuns384 ∧ Fit B521 R521 Field.code portable521 inRuns521 := by
  simp only [Fit, Build.fits, idxOf_eq coded384, idxOf_eq coded521, idxOf_eq coded384Runs, idxOf_eq coded521Runs]
  decide +kernel

end HashToGroup.Program
