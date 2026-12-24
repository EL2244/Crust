import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape34
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(361, 12), (361, 12), (361, 12), (361, 12), (361, 12), (361, 12), (361, 12), (361, 12), (361,
    12), (175, 12), (63, 10), (40, 16), (9, 20), (73, 10), (28, 20), (28, 21), (35, 16), (32, 19),
    (14, 20), (20, 20), (30, 21), (28, 23), (8, 20), (23, 20), (4, 34), (15, 20), (14, 21), (10,
    21), (14, 22), (10, 21), (14, 21), (1, 66), (1, 66)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 11 ≤ T ≤ 33. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (32 - s) (0, 0)
lemma run0 : ((knapsack 1070).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 11 33 10 23
    (List.replicate 1070 0, List.replicate 1070 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 71836 (nOf shape) (sOf shape) 33 84 (knapsack 1070) 1 128 8 11 33 10 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 17/1, for 0 ≤ T ≤ 10. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (12, 12), (10, 10), (12, 12), (10, 10), (12, 12), (12, 12), (4, 4), (15, 15),
    (8, 8), (16, 16), (16, 16), (14, 14), (12, 12), (17, 17), (17, 17), (16, 16), (16, 16), (17,
    22), (9, 9), (17, 18), (17, 21), (92, 140), (17, 146), (17, 79), (17, 32), (17, 32), (17, 32),
    (17, 32), (17, 32), (17, 32), (17, 32)].getD (32 - s) (0, 0)
lemma run1_0 : (lagrange 6244 16777216).go (tables (nOf shape) (sOf shape) cap1 17 1 4) 1 10 0 33
    ([(1724235, 0, 0), (406426, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 6244 16777216).St)
    ([(1724235, -118979169275, 113799510), (406426, -135012548604, 26824116)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_0 : Done 71836 (nOf shape) (sOf shape) 33 84 (lagrange 6244 16777216) 17 1 4 1 10 0
    ([(1724235, -118979169275, 113799510), (406426, -135012548604, 26824116)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [1724235, 406426]))
lemma job1 : ∃ st, Done 71836 (nOf shape) (sOf shape) 33 84 (lagrange 6244 16777216) 17 1 4 1 10 0 st := ⟨_, job1_0⟩

/-- The shape meets the window condition at level 84, for strings of up to 2^16 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 33 ((1 / 2) ^ 133) ((1 / 2) ^ 84) := by
  refine WindowCondition.shorter (M := 71836) hM fun T hT => ?_
  show Win 71836 (nOf shape) (sOf shape) 33 84 T
  rcases (by omega : T = 0 ∨ (11 ≤ T ∧ T ≤ 33) ∨ (1 ≤ T ∧ T ≤ 10)) with h | h | h
  · rw [h]; exact job1_0.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 34 checked calls, all but a 2^-1000 fraction of the maps are binding at level 84. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 16 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 33 × (Z M (nOf shape) (sOf shape) 33 → X) =>
      ¬ Binding (maps 33 e.1) e.2 84) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 84 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape34
