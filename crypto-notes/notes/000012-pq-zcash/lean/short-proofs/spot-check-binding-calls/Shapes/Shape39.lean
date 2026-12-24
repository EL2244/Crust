import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape39
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(285, 13), (285, 13), (285, 13), (285, 13), (285, 13), (285, 13), (261, 13), (283, 12), (282,
    12), (261, 13), (129, 13), (57, 11), (10, 15), (73, 10), (28, 19), (30, 20), (50, 13), (28, 20),
    (13, 20), (30, 16), (33, 21), (30, 21), (30, 19), (30, 20), (30, 21), (12, 20), (20, 20), (4,
    30), (14, 20), (18, 17), (13, 20), (14, 18), (14, 20), (14, 20), (18, 20), (1, 61), (3, 59), (3,
    61)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 12 ≤ T ≤ 38. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1)].getD (37 - s) (0, 0)
lemma run0 : ((knapsack 1071).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 12 38 11 27
    (List.replicate 1071 0, List.replicate 1071 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 71836 (nOf shape) (sOf shape) 38 104 (knapsack 1071) 1 128 8 12 38 11 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 20/1, for 0 ≤ T ≤ 9. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(3, 3), (3, 3), (1, 1), (12, 12), (11, 11), (11, 11), (11, 11), (11, 11), (12, 12), (11, 11),
    (4, 4), (13, 13), (10, 10), (15, 15), (15, 15), (15, 15), (15, 15), (16, 16), (15, 15), (11,
    11), (15, 15), (16, 18), (15, 15), (15, 15), (16, 20), (9, 9), (16, 19), (16, 23), (16, 27),
    (16, 52), (16, 27), (16, 27), (16, 27), (16, 27), (16, 27), (16, 27), (16, 27), (16, 27)].getD (37 - s) (0, 0)
lemma run1_0 : (lagrange 8852 16777216).go (tables (nOf shape) (sOf shape) cap1 20 1 4) 1 9 0 38
    ([(1627391, 0, 0), (542631, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 8852 16777216).St)
    ([(1627391, -187070508407, 99270851), (542631, -187982744303, 34185753)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_0 : Done 71836 (nOf shape) (sOf shape) 38 104 (lagrange 8852 16777216) 20 1 4 1 9 0
    ([(1627391, -187070508407, 99270851), (542631, -187982744303, 34185753)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [1627391, 542631]))
lemma job1 : ∃ st, Done 71836 (nOf shape) (sOf shape) 38 104 (lagrange 8852 16777216) 20 1 4 1 9 0 st := ⟨_, job1_0⟩

/-- θ = 8/1, for 10 ≤ T ≤ 11. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(2, 2), (2, 2), (1, 1), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (3, 3), (4, 4),
    (4, 4), (4, 5), (4, 5), (4, 5), (4, 5), (4, 5), (4, 4), (4, 4), (4, 4), (3, 5), (4, 5), (4, 4),
    (3, 4), (3, 3), (3, 4), (3, 73), (3, 120)].getD (37 - s) (0, 0)
lemma run2_0 : (lagrange 15440 16777216).go (tables (nOf shape) (sOf shape) cap2 8 1 16) 10 11 9 29
    ([(5317234, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 15440 16777216).St)
    ([(5317234, -267949869000, 324351274)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 71836 (nOf shape) (sOf shape) 38 104 (lagrange 15440 16777216) 8 1 16 10 11 9
    ([(5317234, -267949869000, 324351274)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [5317234]))
lemma job2 : ∃ st, Done 71836 (nOf shape) (sOf shape) 38 104 (lagrange 15440 16777216) 8 1 16 10 11 9 st := ⟨_, job2_0⟩

/-- The shape meets the window condition at level 104, for strings of up to 2^16 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 38 ((1 / 2) ^ 133) ((1 / 2) ^ 104) := by
  refine WindowCondition.shorter (M := 71836) hM fun T hT => ?_
  show Win 71836 (nOf shape) (sOf shape) 38 104 T
  rcases (by omega : T = 0 ∨ (12 ≤ T ∧ T ≤ 38) ∨ (1 ≤ T ∧ T ≤ 9) ∨ (10 ≤ T ∧ T ≤ 11)) with h | h | h | h
  · rw [h]; exact job1_0.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 39 checked calls, all but a 2^-1000 fraction of the maps are binding at level 104. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 38 × (Z M (nOf shape) (sOf shape) 38 → X) =>
      ¬ Binding (maps 38 e.1) e.2 104) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 104 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape39
