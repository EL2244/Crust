import Vrf.Math.Numeric.Tails
import Vrf.Lattice.Exec.Statement
/-! # The lists of Exec/Tables are the tables of SPEC.md -/
namespace Vrf.Lattice.Exec
open Finset Numeric

/-- The floors that the list `l` shows, with `a` at the centre, where the table is raised. -/
def shown (l : List ℕ) (C a i : ℕ) : ℕ := if i = C then a else l.getD i 0 - 1
/-- The number whose floor SPEC.md takes. -/
noncomputable def share (ν : ℝ) (C i : ℕ) : ℝ := (2 ^ 16 - 2 * C - 1) * Real.exp (-((i : ℝ) - C) ^ 2 / (2 * ν)) /
  ∑ k ∈ range (2 * C + 1), Real.exp (-((k : ℝ) - C) ^ 2 / (2 * ν))
instance {ν : ℝ} {C i : ℕ} {a : Ex} [h : Reads ((2 ^ 16 - 2 * C - 1) * Real.exp (-((i : ℝ) - C) ^ 2 / (2 * ν)) /
  ∑ k ∈ range (2 * C + 1), Real.exp (-((k : ℝ) - C) ^ 2 / (2 * ν))) a] : Reads (share ν C i) a := h
theorem table_eq {ν : ℝ} {C : ℕ} (a : ℕ) {l : List ℕ}
    (lo : ∀ i < 2 * C + 1, shown l C a i ≤ share ν C i) (hi : ∀ i < 2 * C + 1, share ν C i < shown l C a i + 1)
    (e : l = (List.range (2 * C + 1)).map fun i => if i = C then 1 + shown l C a i +
      (2 ^ 16 - ∑ k ∈ range (2 * C + 1), (1 + shown l C a k)) else 1 + shown l C a i) : l = gaussTable ν C := by
  have h (i) (m : i < 2 * C + 1) := natFloor_of ⟨lo i m, hi i m⟩
  unfold share at h
  refine e.trans (List.map_congr_left fun i hi => ?_)
  simp only [h i (List.mem_range.1 hi), sum_congr rfl fun k hk => congrArg (1 + ·) (h k (mem_range.1 hk))]
theorem threshold_eq (P : Params) {ν : ℝ} (a d : ℕ) {l : List ℕ} (hν : 1 / (2 * ν) = a / d)
    (h : tails 160 (2 ^ (8 * P.coin - 1)) a d l = true) (i : ℕ) : threshold P ν (i + 1) = l.getD i 0 := by
  simpa only [threshold, Nat.cast_pow, Nat.cast_ofNat] using of_tails h hν i

set_option synthInstance.maxSize 4096
theorem tables1 : lits1.F = cat1.tables := congrArg₂ Tables.mk
  (table_eq 10416 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
  (table_eq 682 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
theorem tables3 : lits3.F = cat3.tables := congrArg₂ Tables.mk
  (table_eq 10753 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
  (table_eq 554 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
theorem tables5 : lits5.F = cat5.tables := congrArg₂ Tables.mk
  (table_eq 10967 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
  (table_eq 607 (all_le 31 (by decide +kernel)) (all_lt 31 (by decide +kernel)) (by decide +kernel))
theorem lists : Listed :=
  ⟨⟨tables1, threshold_eq _ 460 1450 (by norm_num [cat1]) (by decide +kernel), threshold_eq _ 1 2900 (by norm_num [cat1]) (by decide +kernel)⟩,
  ⟨tables3, threshold_eq _ 740 2188 (by norm_num [cat3]) (by decide +kernel), threshold_eq _ 1 4376 (by norm_num [cat3]) (by decide +kernel)⟩,
  ⟨tables5, threshold_eq _ 644 1830 (by norm_num [cat5]) (by decide +kernel), threshold_eq _ 1 3660 (by norm_num [cat5]) (by decide +kernel)⟩,
  ⟨tables1, threshold_eq _ 460 1450 (by norm_num [tight, cat1]) (by decide +kernel),
    threshold_eq _ 1 2900 (by norm_num [tight, cat1]) (by decide +kernel)⟩⟩
end Vrf.Lattice.Exec
