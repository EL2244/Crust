import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape49
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(495, 11), (495, 11), (495, 11), (495, 11), (495, 11), (495, 11), (495, 11), (495, 11), (495,
    11), (495, 11), (495, 11), (495, 11), (447, 11), (444, 11), (342, 12), (100, 10), (66, 10), (35,
    18), (35, 18), (39, 16), (23, 18), (60, 9), (28, 18), (35, 18), (47, 13), (31, 17), (26, 18),
    (28, 18), (28, 18), (31, 18), (31, 17), (14, 19), (31, 17), (31, 18), (10, 20), (23, 21), (28,
    20), (2, 31), (7, 20), (14, 20), (21, 19), (5, 37), (17, 18), (19, 18), (21, 20), (1, 60), (2,
    59), (4, 60)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 17 ≤ T ≤ 48. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (47 - s) (0, 0)
lemma run0 : ((knapsack 1072).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 17 48 16 32
    (List.replicate 1072 0, List.replicate 1072 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 137372 (nOf shape) (sOf shape) 48 128 (knapsack 1072) 1 128 8 17 48 16 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 17/1, for 0 ≤ T ≤ 13. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(4, 4), (2, 2), (1, 1), (17, 17), (16, 16), (15, 15), (5, 5), (17, 17), (13, 13), (7, 7), (2,
    2), (19, 19), (18, 18), (10, 10), (20, 20), (20, 20), (13, 13), (20, 20), (20, 20), (19, 19),
    (19, 19), (19, 19), (20, 20), (22, 24), (21, 21), (19, 19), (22, 26), (18, 18), (22, 22), (21,
    21), (21, 21), (22, 27), (22, 30), (22, 41), (22, 43), (22, 196), (22, 121), (22, 44), (22, 44),
    (22, 44), (22, 44), (22, 44), (22, 44), (22, 44), (22, 44), (22, 44), (22, 44), (22, 44)].getD (47 - s) (0, 0)
lemma run1_0 : (lagrange 9236 16777216).go (tables (nOf shape) (sOf shape) cap1 17 1 4) 1 13 0 48
    ([(1368290, 0, 0), (287312, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 9236 16777216).St)
    ([(1368290, -174380917328, 82097400), (287312, -194991573104, 17813344)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_0 : Done 137372 (nOf shape) (sOf shape) 48 128 (lagrange 9236 16777216) 17 1 4 1 13 0
    ([(1368290, -174380917328, 82097400), (287312, -194991573104, 17813344)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [1368290, 287312]))
lemma job1 : ∃ st, Done 137372 (nOf shape) (sOf shape) 48 128 (lagrange 9236 16777216) 17 1 4 1 13 0 st := ⟨_, job1_0⟩

/-- θ = 8/1, for 14 ≤ T ≤ 16. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(3, 3), (2, 2), (1, 1), (5, 6), (5, 6), (5, 6), (4, 4), (5, 6), (5, 5), (4, 4), (2, 2), (5, 6),
    (5, 6), (5, 5), (5, 6), (5, 6), (5, 5), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 6), (5, 7),
    (5, 7), (5, 6), (4, 6), (5, 6), (5, 7), (5, 7), (5, 7), (4, 7), (4, 7), (4, 155), (4, 222)].getD (47 - s) (0, 0)
lemma run2_0 : (lagrange 18512 16777216).go (tables (nOf shape) (sOf shape) cap2 8 1 16) 14 16 13 35
    ([(5018584, 0, 0), (3253094, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 18512 16777216).St)
    ([(5018584, -312579345720, 301115040), (3253094, -320966531688, 195185640)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 137372 (nOf shape) (sOf shape) 48 128 (lagrange 18512 16777216) 8 1 16 14 16 13
    ([(5018584, -312579345720, 301115040), (3253094, -320966531688, 195185640)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [5018584, 3253094]))
lemma job2 : ∃ st, Done 137372 (nOf shape) (sOf shape) 48 128 (lagrange 18512 16777216) 8 1 16 14 16 13 st := ⟨_, job2_0⟩

/-- The shape meets the window condition at level 128, for strings of up to 2^17 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 17 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 48 ((1 / 2) ^ 133) ((1 / 2) ^ 128) := by
  refine WindowCondition.shorter (M := 137372) hM fun T hT => ?_
  show Win 137372 (nOf shape) (sOf shape) 48 128 T
  rcases (by omega : T = 0 ∨ (17 ≤ T ∧ T ≤ 48) ∨ (1 ≤ T ∧ T ≤ 13) ∨ (14 ≤ T ∧ T ≤ 16)) with h | h | h | h
  · rw [h]; exact job1_0.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 49 checked calls, all but a 2^-1000 fraction of the maps are binding at level 128. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 17 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 48 × (Z M (nOf shape) (sOf shape) 48 → X) =>
      ¬ Binding (maps 48 e.1) e.2 128) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 128 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape49
