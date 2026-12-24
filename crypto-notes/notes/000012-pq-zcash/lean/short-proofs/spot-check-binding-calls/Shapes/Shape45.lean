import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape45
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(204, 11), (204, 11), (204, 11), (204, 11), (212, 12), (211, 12), (211, 12), (211, 12), (214,
    12), (211, 12), (213, 12), (127, 11), (54, 10), (15, 12), (68, 10), (30, 16), (42, 11), (42,
    11), (22, 18), (30, 16), (42, 11), (34, 17), (42, 17), (30, 18), (27, 17), (30, 18), (13, 17),
    (37, 16), (27, 18), (16, 17), (22, 16), (12, 20), (27, 18), (13, 18), (16, 21), (5, 34), (16,
    17), (13, 18), (2, 62), (16, 17), (10, 24), (11, 18), (1, 94), (8, 32)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 13 ≤ T ≤ 44. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (43 - s) (0, 0)
lemma run0 : ((knapsack 1072).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 13 44 12 32
    (List.replicate 1072 0, List.replicate 1072 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 71836 (nOf shape) (sOf shape) 44 128 (knapsack 1072) 1 128 8 13 44 12 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 14/1, for 0 ≤ T ≤ 11. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(7, 7), (1, 1), (9, 9), (8, 8), (11, 11), (2, 2), (10, 10), (11, 11), (5, 5), (11, 11), (10,
    10), (13, 13), (9, 9), (12, 12), (11, 11), (13, 13), (13, 14), (10, 10), (13, 13), (13, 13),
    (13, 13), (13, 15), (13, 14), (13, 15), (13, 13), (12, 12), (13, 15), (13, 15), (13, 13), (13,
    17), (10, 10), (13, 16), (13, 20), (13, 22), (13, 22), (13, 22), (13, 22), (13, 22), (13, 22),
    (13, 22), (12, 21), (12, 21), (12, 21), (12, 21)].getD (43 - s) (0, 0)
lemma run1_0 : (lagrange 7700 16777216).go (tables (nOf shape) (sOf shape) cap1 14 1 4) 1 11 0 44
    ([(1408414, 0, 0), (469616, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 7700 16777216).St)
    ([(1408414, -166960176598, 132390916), (469616, -163673119088, 44143904)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_0 : Done 71836 (nOf shape) (sOf shape) 44 128 (lagrange 7700 16777216) 14 1 4 1 11 0
    ([(1408414, -166960176598, 132390916), (469616, -163673119088, 44143904)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [1408414, 469616]))
lemma job1 : ∃ st, Done 71836 (nOf shape) (sOf shape) 44 128 (lagrange 7700 16777216) 14 1 4 1 11 0 st := ⟨_, job1_0⟩

/-- θ = 4/1, for 12 ≤ T ≤ 12. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(2, 2), (1, 1), (2, 3), (2, 3), (2, 3), (2, 2), (2, 3), (2, 3), (2, 2), (2, 3), (2, 3), (2, 3),
    (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3),
    (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 2), (2, 3), (2, 64)].getD (43 - s) (0, 0)
lemma run2_0 : (lagrange 10320 16777216).go (tables (nOf shape) (sOf shape) cap2 4 1 16) 12 12 11 33
    ([(5018584, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 10320 16777216).St)
    ([(5018584, -176563534112, 471746896)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 71836 (nOf shape) (sOf shape) 44 128 (lagrange 10320 16777216) 4 1 16 12 12 11
    ([(5018584, -176563534112, 471746896)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [5018584]))
lemma job2 : ∃ st, Done 71836 (nOf shape) (sOf shape) 44 128 (lagrange 10320 16777216) 4 1 16 12 12 11 st := ⟨_, job2_0⟩

/-- The shape meets the window condition at level 128, for strings of up to 2^16 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 44 ((1 / 2) ^ 133) ((1 / 2) ^ 128) := by
  refine WindowCondition.shorter (M := 71836) hM fun T hT => ?_
  show Win 71836 (nOf shape) (sOf shape) 44 128 T
  rcases (by omega : T = 0 ∨ (13 ≤ T ∧ T ≤ 44) ∨ (1 ≤ T ∧ T ≤ 11) ∨ (12 ≤ T ∧ T ≤ 12)) with h | h | h | h
  · rw [h]; exact job1_0.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 45 checked calls, all but a 2^-1000 fraction of the maps are binding at level 128. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 44 × (Z M (nOf shape) (sOf shape) 44 → X) =>
      ¬ Binding (maps 44 e.1) e.2 128) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 128 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape45
