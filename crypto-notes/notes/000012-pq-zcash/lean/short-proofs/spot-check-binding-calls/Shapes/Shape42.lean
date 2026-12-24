import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape42
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(2886, 10), (2886, 10), (2886, 10), (2886, 10), (2886, 10), (2886, 10), (2679, 10), (2679, 10),
    (2571, 10), (1706, 10), (1587, 9), (1224, 9), (895, 9), (708, 9), (625, 8), (533, 8), (411, 8),
    (148, 7), (70, 9), (46, 14), (8, 18), (58, 12), (40, 15), (35, 17), (33, 19), (24, 18), (28,
    18), (17, 19), (11, 18), (21, 18), (8, 20), (15, 20), (20, 20), (15, 20), (15, 19), (15, 19),
    (13, 27), (15, 20), (1, 53), (1, 52), (1, 52)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 19 ≤ T ≤ 41. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (40 - s) (0, 0)
lemma run0 : ((knapsack 1070).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 19 41 18 23
    (List.replicate 1070 0, List.replicate 1070 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 530588 (nOf shape) (sOf shape) 41 84 (knapsack 1070) 1 128 8 19 41 18 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 56/1, for 0 ≤ T ≤ 7. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (15, 15), (13, 13), (15, 15), (15, 15), (15, 15), (20, 20), (15, 15),
    (8, 8), (21, 21), (11, 11), (17, 17), (28, 28), (24, 24), (33, 33), (35, 35), (40, 40), (58,
    58), (8, 8), (46, 46), (68, 68), (107, 107), (114, 162), (113, 174), (112, 182), (114, 190),
    (114, 202), (112, 218), (111, 230), (114, 236), (112, 259), (112, 259), (112, 1366), (111, 265),
    (111, 265), (111, 265), (111, 265), (111, 265), (111, 265)].getD (40 - s) (0, 0)
lemma run1_0 : (lagrange 9674 16777216).go (tables (nOf shape) (sOf shape) cap1 56 1 2) 1 7 15 26
    ([(332155, 0, 0), (78293, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 9674 16777216).St)
    ([(332155, -104944870837, 17604215), (78293, -46946942029, 4149529)] : List (ℕ × ℤ × ℤ)) :=
  Mach.go_add 24 2 ([(332155, -422501160, 17272060), (78293, -99588696, 4071236)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 22 2 ([(332155, -3763438136, 17604215), (78293, -900447793, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 20 2 ([(332155, -9633776099, 17604215), (78293, -2302362251, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 18 2 ([(332155, -15894145356, 17604215), (78293, -3804491749, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 16 2 ([(332155, -22889065189, 17604215), (78293, -5557080554, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 14 2 ([(332155, -28585496249, 17604215), (78293, -7009024239, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 12 2 ([(332155, -34373486880, 17604215), (78293, -8410860404, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 10 2 ([(332155, -43431028147, 17604215), (78293, -11015198756, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 8 2 ([(332155, -53865317922, 17604215), (78293, -14421100842, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 6 2 ([(332155, -66093698797, 17604215), (78293, -19305301125, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 4 2 ([(332155, -73792577020, 17604215), (78293, -22008512785, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 2 2 ([(332155, -87463167800, 17604215), (78293, -30692615890, 4149529)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <| by decide +kernel
lemma job1_0 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 9674 16777216) 56 1 2 1 7 15
    ([(332155, -104944870837, 17604215), (78293, -46946942029, 4149529)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [332155, 78293]))
lemma run1_1 : (lagrange 9674 16777216).go (tables (nOf shape) (sOf shape) cap1 56 1 2) 1 7 9 6
    ([(332155, -104944870837, 17604215), (78293, -46946942029, 4149529)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 9674 16777216).St)
    ([(332155, -156705238412, 17604215), (78293, -105526519664, 4149529)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_1 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 9674 16777216) 56 1 2 1 7 9
    ([(332155, -156705238412, 17604215), (78293, -105526519664, 4149529)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_1 job1_0
lemma run1_2 : (lagrange 9674 16777216).go (tables (nOf shape) (sOf shape) cap1 56 1 2) 1 7 0 9
    ([(332155, -156705238412, 17604215), (78293, -105526519664, 4149529)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 9674 16777216).St)
    ([(332155, -202546079065, 17604215), (78293, -204374850483, 4149529)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_2 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 9674 16777216) 56 1 2 1 7 0
    ([(332155, -202546079065, 17604215), (78293, -204374850483, 4149529)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_2 job1_1
lemma job1 : ∃ st, Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 9674 16777216) 56 1 2 1 7 0 st := ⟨_, job1_2⟩

/-- θ = 14/1, for 8 ≤ T ≤ 17. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (12, 12), (11, 11), (12, 12), (12, 12), (12, 12), (14, 14), (12, 12),
    (8, 8), (15, 15), (10, 10), (13, 13), (17, 17), (16, 16), (17, 18), (17, 18), (17, 19), (17,
    21), (8, 8), (17, 20), (17, 22), (13, 25), (12, 222), (11, 227), (10, 301), (13, 403), (12,
    413), (11, 667), (10, 778), (12, 842), (10, 951), (10, 1070)].getD (40 - s) (0, 0)
lemma run2_0 : (lagrange 5236 16777216).go (tables (nOf shape) (sOf shape) cap2 14 1 4) 8 17 9 32
    ([(1368290, 0, 0), (837122, 0, 0), (527172, 0, 0), (313336, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5236 16777216).St)
    ([(1368290, -49753998794, 72519370), (837122, -79282476534, 44367466), (527172, -91096604216,
    27940116), (313336, -93805208176, 16606808)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 5236 16777216) 14 1 4 8 17 9
    ([(1368290, -49753998794, 72519370), (837122, -79282476534, 44367466), (527172, -91096604216,
    27940116), (313336, -93805208176, 16606808)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [1368290, 837122, 527172, 313336]))
lemma run2_1 : (lagrange 5236 16777216).go (tables (nOf shape) (sOf shape) cap2 14 1 4) 8 17 7 2
    ([(1368290, -49753998794, 72519370), (837122, -79282476534, 44367466), (527172, -91096604216,
    27940116), (313336, -93805208176, 16606808)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5236 16777216).St)
    ([(1368290, 5764489306, 72519370), (837122, -51666243474, 44367466), (527172, -79762044656,
    27940116), (313336, -93703453696, 16606808)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_1 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 5236 16777216) 14 1 4 8 17 7
    ([(1368290, 5764489306, 72519370), (837122, -51666243474, 44367466), (527172, -79762044656,
    27940116), (313336, -93703453696, 16606808)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_1 job2_0
lemma job2 : ∃ st, Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 5236 16777216) 14 1 4 8 17 7 st := ⟨_, job2_1⟩

/-- θ = 7/1, for 18 ≤ T ≤ 18. -/
def cap3 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 4), (3, 3), (3, 3), (3, 4),
    (3, 3), (3, 3), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (2, 4), (3, 3), (3, 4), (2, 3), (1,
    106)].getD (40 - s) (0, 0)
lemma run3_0 : (lagrange 11536 16777216).go (tables (nOf shape) (sOf shape) cap3 7 1 16) 18 18 17 24
    ([(5968909, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 11536 16777216).St)
    ([(5968909, -197922570283, 316352177)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job3_0 : Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 11536 16777216) 7 1 16 18 18 17
    ([(5968909, -197922570283, 316352177)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run3_0 (Done.init (lagrange_init _ _ [5968909]))
lemma job3 : ∃ st, Done 530588 (nOf shape) (sOf shape) 41 84 (lagrange 11536 16777216) 7 1 16 18 18 17 st := ⟨_, job3_0⟩

/-- The shape meets the window condition at level 84, for strings of up to 2^19 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 41 ((1 / 2) ^ 133) ((1 / 2) ^ 84) := by
  refine WindowCondition.shorter (M := 530588) hM fun T hT => ?_
  show Win 530588 (nOf shape) (sOf shape) 41 84 T
  rcases (by omega : T = 0 ∨ (19 ≤ T ∧ T ≤ 41) ∨ (1 ≤ T ∧ T ≤ 7) ∨ (8 ≤ T ∧ T ≤ 17) ∨ (18 ≤ T ∧ T ≤ 18)) with h | h | h | h | h
  · rw [h]; exact job1_2.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job3.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 42 checked calls, all but a 2^-1000 fraction of the maps are binding at level 84. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 41 × (Z M (nOf shape) (sOf shape) 41 → X) =>
      ¬ Binding (maps 41 e.1) e.2 84) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 84 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape42
