import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape58
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(1677, 10), (1677, 10), (1677, 10), (1677, 10), (1677, 10), (1677, 10), (1677, 10), (1677, 10),
    (1677, 10), (1677, 10), (1677, 10), (1677, 10), (1677, 10), (1678, 10), (1262, 10), (1001, 10),
    (855, 9), (929, 9), (631, 10), (548, 9), (547, 9), (476, 9), (417, 9), (323, 8), (8, 18), (103,
    6), (31, 20), (39, 17), (31, 20), (10, 19), (64, 8), (31, 20), (32, 20), (31, 20), (40, 16),
    (36, 19), (30, 20), (6, 18), (45, 14), (35, 19), (36, 20), (30, 20), (26, 20), (31, 20), (6,
    20), (30, 20), (10, 20), (19, 21), (5, 20), (10, 20), (19, 19), (4, 28), (15, 21), (20, 19), (2,
    54), (5, 31), (2, 56)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 26 ≤ T ≤ 57. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (56 - s) (0, 0)
lemma run0 : ((knapsack 1072).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 26 57 25 32
    (List.replicate 1072 0, List.replicate 1072 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 530588 (nOf shape) (sOf shape) 57 128 (knapsack 1072) 1 128 8 26 57 25 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 34/1, for 0 ≤ T ≤ 13. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(2, 2), (5, 5), (2, 2), (20, 20), (15, 15), (4, 4), (19, 19), (10, 10), (5, 5), (19, 19), (10,
    10), (30, 30), (6, 6), (31, 31), (26, 26), (30, 30), (36, 36), (35, 35), (43, 43), (6, 6), (30,
    30), (36, 36), (39, 39), (31, 31), (32, 32), (31, 31), (55, 55), (10, 10), (31, 31), (39, 39),
    (31, 31), (68, 68), (8, 8), (69, 106), (69, 114), (69, 120), (69, 124), (69, 124), (70, 128),
    (68, 140), (68, 136), (69, 144), (69, 150), (68, 160), (68, 959), (68, 597), (68, 160), (68,
    160), (68, 160), (68, 160), (68, 160), (68, 160), (68, 160), (68, 160), (68, 160), (68, 160),
    (68, 160)].getD (56 - s) (0, 0)
lemma run1_0 : (lagrange 8970 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 13 22 35
    ([(430835, 0, 0), (78293, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 8970 16777216).St)
    ([(430835, -117137496719, 24557595), (78293, -50099114587, 4462701)] : List (ℕ × ℤ × ℤ)) :=
  Mach.go_add 30 5 ([(430835, -9041426087, 24557595), (78293, -2202303797, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 25 5 ([(430835, -20826814548, 24557595), (78293, -5055692182, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 20 5 ([(430835, -36998177886, 24557595), (78293, -10203705598, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 15 5 ([(430835, -56009579117, 24557595), (78293, -17647098770, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 10 5 ([(430835, -77218922389, 24557595), (78293, -26011752898, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 5 5 ([(430835, -96602969958, 24557595), (78293, -34216093572, 4462701)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <| by decide +kernel
lemma job1_0 : Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 8970 16777216) 34 1 2 1 13 22
    ([(430835, -117137496719, 24557595), (78293, -50099114587, 4462701)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [430835, 78293]))
lemma run1_1 : (lagrange 8970 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 13 12 10
    ([(430835, -117137496719, 24557595), (78293, -50099114587, 4462701)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 8970 16777216).St)
    ([(430835, -155749941484, 24557595), (78293, -112212410357, 4462701)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_1 : Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 8970 16777216) 34 1 2 1 13 12
    ([(430835, -155749941484, 24557595), (78293, -112212410357, 4462701)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_1 job1_0
lemma run1_2 : (lagrange 8970 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 13 0 12
    ([(430835, -155749941484, 24557595), (78293, -112212410357, 4462701)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 8970 16777216).St)
    ([(430835, -173867480236, 24557595), (78293, -192268732733, 4462701)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_2 : Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 8970 16777216) 34 1 2 1 13 0
    ([(430835, -173867480236, 24557595), (78293, -192268732733, 4462701)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_2 job1_1
lemma job1 : ∃ st, Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 8970 16777216) 34 1 2 1 13 0 st := ⟨_, job1_2⟩

/-- θ = 10/1, for 14 ≤ T ≤ 25. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(2, 2), (5, 5), (2, 2), (11, 11), (10, 10), (4, 4), (11, 11), (8, 8), (5, 5), (11, 11), (8, 8),
    (11, 13), (6, 6), (11, 13), (11, 12), (11, 13), (11, 14), (11, 14), (12, 15), (6, 6), (11, 13),
    (11, 14), (11, 14), (11, 13), (11, 13), (11, 13), (11, 16), (8, 8), (11, 13), (11, 14), (11,
    13), (7, 14), (7, 7), (7, 84), (9, 174), (8, 249), (8, 221), (8, 196), (9, 301), (7, 511), (7,
    358), (8, 510), (7, 250), (7, 358)].getD (56 - s) (0, 0)
lemma run2_0 : (lagrange 5652 16777216).go (tables (nOf shape) (sOf shape) cap2 10 1 4) 14 25 15 42
    ([(1449715, 0, 0), (939719, 0, 0), (591781, 0, 0), (351739, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5652 16777216).St)
    ([(1449715, -65657478958, 79734325), (939719, -88931115608, 52891264), (591781, -98039969147,
    33731517), (351739, -98560362698, 20049123)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 5652 16777216) 10 1 4 14 25 15
    ([(1449715, -65657478958, 79734325), (939719, -88931115608, 52891264), (591781, -98039969147,
    33731517), (351739, -98560362698, 20049123)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [1449715, 939719, 591781, 351739]))
lemma run2_1 : (lagrange 5652 16777216).go (tables (nOf shape) (sOf shape) cap2 10 1 4) 14 25 13 2
    ([(1449715, -65657478958, 79734325), (939719, -88931115608, 52891264), (591781, -98039969147,
    33731517), (351739, -98560362698, 20049123)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5652 16777216).St)
    ([(1449715, -34470881682, 79734325), (939719, -72752680620, 52891264), (591781, -92100653623,
    33731517), (351739, -99685003150, 20049123)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_1 : Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 5652 16777216) 10 1 4 14 25 13
    ([(1449715, -34470881682, 79734325), (939719, -72752680620, 52891264), (591781, -92100653623,
    33731517), (351739, -99685003150, 20049123)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_1 job2_0
lemma job2 : ∃ st, Done 530588 (nOf shape) (sOf shape) 57 128 (lagrange 5652 16777216) 10 1 4 14 25 13 st := ⟨_, job2_1⟩

/-- The shape meets the window condition at level 128, for strings of up to 2^19 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 57 ((1 / 2) ^ 133) ((1 / 2) ^ 128) := by
  refine WindowCondition.shorter (M := 530588) hM fun T hT => ?_
  show Win 530588 (nOf shape) (sOf shape) 57 128 T
  rcases (by omega : T = 0 ∨ (26 ≤ T ∧ T ≤ 57) ∨ (1 ≤ T ∧ T ≤ 13) ∨ (14 ≤ T ∧ T ≤ 25)) with h | h | h | h
  · rw [h]; exact job1_2.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 58 checked calls, all but a 2^-1000 fraction of the maps are binding at level 128. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 57 × (Z M (nOf shape) (sOf shape) 57 → X) =>
      ¬ Binding (maps 57 e.1) e.2 128) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 128 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape58
