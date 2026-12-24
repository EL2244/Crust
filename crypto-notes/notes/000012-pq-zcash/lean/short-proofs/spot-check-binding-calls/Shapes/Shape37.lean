import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape37
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(780, 11), (780, 11), (780, 11), (780, 11), (780, 11), (780, 11), (780, 11), (780, 11), (725,
    11), (548, 10), (465, 11), (371, 10), (95, 10), (70, 9), (48, 13), (7, 18), (55, 12), (39, 15),
    (35, 17), (34, 19), (23, 18), (28, 19), (17, 18), (11, 19), (24, 18), (8, 20), (15, 20), (20,
    20), (15, 20), (15, 19), (15, 19), (13, 27), (15, 20), (1, 49), (1, 50), (1, 49)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 14 ≤ T ≤ 36. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (35 - s) (0, 0)
lemma run0 : ((knapsack 1070).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 14 36 13 23
    (List.replicate 1070 0, List.replicate 1070 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 137372 (nOf shape) (sOf shape) 36 84 (knapsack 1070) 1 128 8 14 36 13 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 17/1, for 0 ≤ T ≤ 11. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (15, 15), (13, 13), (15, 15), (15, 15), (15, 15), (19, 19), (15, 15),
    (8, 8), (21, 21), (11, 11), (17, 17), (23, 23), (20, 20), (25, 25), (25, 25), (27, 27), (29,
    31), (7, 7), (28, 29), (28, 34), (28, 37), (28, 54), (28, 255), (27, 255), (28, 267), (28, 196),
    (28, 136), (28, 64), (28, 64), (28, 64), (28, 64), (28, 64), (28, 64)].getD (35 - s) (0, 0)
lemma run1_0 : (lagrange 6244 16777216).go (tables (nOf shape) (sOf shape) cap1 17 1 4) 1 11 0 36
    ([(1492227, 0, 0), (995641, 0, 0), (209064, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 6244 16777216).St)
    ([(1492227, -77104217737, 74611350), (995641, -115853176180, 49782050), (209064, -133588209320,
    10453200)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_0 : Done 137372 (nOf shape) (sOf shape) 36 84 (lagrange 6244 16777216) 17 1 4 1 11 0
    ([(1492227, -77104217737, 74611350), (995641, -115853176180, 49782050), (209064, -133588209320,
    10453200)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [1492227, 995641, 209064]))
lemma job1 : ∃ st, Done 137372 (nOf shape) (sOf shape) 36 84 (lagrange 6244 16777216) 17 1 4 1 11 0 st := ⟨_, job1_0⟩

/-- θ = 10/1, for 12 ≤ T ≤ 13. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 5), (4, 4), (4, 4), (4, 5),
    (4, 4), (4, 4), (4, 5), (4, 5), (4, 5), (4, 5), (4, 5), (3, 5), (4, 4), (4, 5), (3, 5), (3, 64),
    (2, 174)].getD (35 - s) (0, 0)
lemma run2_0 : (lagrange 3892 16777216).go (tables (nOf shape) (sOf shape) cap2 10 1 4) 12 13 11 25
    ([(1408414, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 3892 16777216).St)
    ([(1408414, -67714529128, 70420700)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 137372 (nOf shape) (sOf shape) 36 84 (lagrange 3892 16777216) 10 1 4 12 13 11
    ([(1408414, -67714529128, 70420700)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [1408414]))
lemma job2 : ∃ st, Done 137372 (nOf shape) (sOf shape) 36 84 (lagrange 3892 16777216) 10 1 4 12 13 11 st := ⟨_, job2_0⟩

/-- The shape meets the window condition at level 84, for strings of up to 2^17 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 17 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 36 ((1 / 2) ^ 133) ((1 / 2) ^ 84) := by
  refine WindowCondition.shorter (M := 137372) hM fun T hT => ?_
  show Win 137372 (nOf shape) (sOf shape) 36 84 T
  rcases (by omega : T = 0 ∨ (14 ≤ T ∧ T ≤ 36) ∨ (1 ≤ T ∧ T ≤ 11) ∨ (12 ≤ T ∧ T ≤ 13)) with h | h | h | h
  · rw [h]; exact job1_0.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 37 checked calls, all but a 2^-1000 fraction of the maps are binding at level 84. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 17 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 36 × (Z M (nOf shape) (sOf shape) 36 → X) =>
      ¬ Binding (maps 36 e.1) e.2 84) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 84 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape37
