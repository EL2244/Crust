import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape50
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(2654, 10), (2654, 10), (2654, 10), (2654, 10), (2654, 10), (2654, 10), (2651, 10), (2652, 10),
    (2650, 10), (2673, 10), (2338, 10), (1844, 10), (1456, 9), (1236, 9), (905, 9), (965, 8), (632,
    9), (550, 8), (549, 8), (461, 9), (84, 10), (66, 10), (48, 13), (37, 15), (40, 15), (24, 17),
    (21, 18), (37, 17), (22, 16), (38, 17), (34, 15), (36, 17), (29, 17), (18, 20), (16, 18), (15,
    17), (28, 19), (30, 20), (26, 18), (24, 20), (16, 20), (16, 20), (12, 21), (11, 21), (1, 123),
    (1, 136), (1, 162), (1, 89), (1, 132)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 22 ≤ T ≤ 49. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1)].getD (48 - s) (0, 0)
lemma run0 : ((knapsack 1071).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 22 49 21 28
    (List.replicate 1071 0, List.replicate 1071 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 530588 (nOf shape) (sOf shape) 49 104 (knapsack 1071) 1 128 8 22 49 21 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 48/1, for 0 ≤ T ≤ 9. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (11, 11), (12, 12), (16, 16), (16, 16), (24, 24), (26,
    26), (30, 30), (28, 28), (15, 15), (16, 16), (18, 18), (29, 29), (36, 36), (34, 34), (38, 38),
    (22, 22), (37, 37), (21, 21), (24, 24), (40, 40), (37, 37), (48, 48), (63, 63), (74, 74), (98,
    150), (96, 158), (96, 158), (98, 164), (93, 180), (97, 180), (95, 194), (95, 202), (97, 214),
    (96, 224), (95, 230), (95, 1537), (95, 230), (95, 230), (95, 230), (95, 230), (95, 230), (95,
    230), (95, 230), (95, 230)].getD (48 - s) (0, 0)
lemma run1_0 : (lagrange 10250 16777216).go (tables (nOf shape) (sOf shape) cap1 48 1 2) 1 9 19 30
    ([(332155, 0, 0), (78293, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 10250 16777216).St)
    ([(332155, -111273880970, 53809110), (78293, -43195571628, 12683466)] : List (ℕ × ℤ × ℤ)) :=
  Mach.go_add 28 2 ([(332155, -422501160, 43844460), (78293, -99588696, 10334676)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 26 2 ([(332155, -845002320, 53809110), (78293, -199177392, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 24 2 ([(332155, -3389519748, 53809110), (78293, -799606409, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 22 2 ([(332155, -9069959929, 53809110), (78293, -2201442574, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 20 2 ([(332155, -16276977631, 53809110), (78293, -4204490686, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 18 2 ([(332155, -25027519536, 53809110), (78293, -7009259118, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 16 2 ([(332155, -32425899180, 53809110), (78293, -9162708083, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 14 2 ([(332155, -39006669167, 53809110), (78293, -10865111075, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 12 2 ([(332155, -48415969315, 53809110), (78293, -14119192283, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 10 2 ([(332155, -58285900637, 53809110), (78293, -17723947838, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 8 2 ([(332155, -67130747454, 53809110), (78293, -20677383926, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 6 2 ([(332155, -74960020234, 53809110), (78293, -22930969638, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 4 2 ([(332155, -85124301879, 53809110), (78293, -26784999354, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 2 2 ([(332155, -96787924294, 53809110), (78293, -32274689494, 12683466)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <| by decide +kernel
lemma job1_0 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 10250 16777216) 48 1 2 1 9 19
    ([(332155, -111273880970, 53809110), (78293, -43195571628, 12683466)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [332155, 78293]))
lemma run1_1 : (lagrange 10250 16777216).go (tables (nOf shape) (sOf shape) cap1 48 1 2) 1 9 11 8
    ([(332155, -111273880970, 53809110), (78293, -43195571628, 12683466)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 10250 16777216).St)
    ([(332155, -168809189802, 53809110), (78293, -110282748836, 12683466)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_1 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 10250 16777216) 48 1 2 1 9 11
    ([(332155, -168809189802, 53809110), (78293, -110282748836, 12683466)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_1 job1_0
lemma run1_2 : (lagrange 10250 16777216).go (tables (nOf shape) (sOf shape) cap1 48 1 2) 1 9 5 6
    ([(332155, -168809189802, 53809110), (78293, -110282748836, 12683466)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 10250 16777216).St)
    ([(332155, -191729711312, 53809110), (78293, -166844518557, 12683466)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_2 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 10250 16777216) 48 1 2 1 9 5
    ([(332155, -191729711312, 53809110), (78293, -166844518557, 12683466)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_2 job1_1
lemma run1_3 : (lagrange 10250 16777216).go (tables (nOf shape) (sOf shape) cap1 48 1 2) 1 9 0 5
    ([(332155, -191729711312, 53809110), (78293, -166844518557, 12683466)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 10250 16777216).St)
    ([(332155, -210122960787, 53809110), (78293, -213989068487, 12683466)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_3 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 10250 16777216) 48 1 2 1 9 0
    ([(332155, -210122960787, 53809110), (78293, -213989068487, 12683466)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_3 job1_2
lemma job1 : ∃ st, Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 10250 16777216) 48 1 2 1 9 0 st := ⟨_, job1_3⟩

/-- θ = 12/1, for 10 ≤ T ≤ 21. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (11, 11), (11, 11), (13, 13), (13, 13), (16, 16), (16,
    16), (17, 17), (17, 17), (13, 13), (13, 13), (14, 14), (17, 17), (17, 19), (17, 18), (17, 19),
    (15, 15), (17, 19), (15, 15), (16, 16), (17, 20), (17, 19), (17, 21), (17, 23), (83, 83), (15,
    201), (12, 221), (12, 281), (14, 368), (9, 465), (13, 453), (11, 728), (10, 575), (421, 923),
    (11, 923), (11, 820)].getD (48 - s) (0, 0)
lemma run2_0 : (lagrange 5524 16777216).go (tables (nOf shape) (sOf shape) cap2 12 1 4) 10 21 13 36
    ([(1291438, 0, 0), (745727, 0, 0), (418344, 0, 0), (255944, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5524 16777216).St)
    ([(1291438, -77367203968, 209212956), (745727, -94177981742, 120807774), (418344, -96571786560,
    67771728), (255944, -91730194696, 41462928)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 5524 16777216) 12 1 4 10 21 13
    ([(1291438, -77367203968, 209212956), (745727, -94177981742, 120807774), (418344, -96571786560,
    67771728), (255944, -91730194696, 41462928)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [1291438, 745727, 418344, 255944]))
lemma run2_1 : (lagrange 5524 16777216).go (tables (nOf shape) (sOf shape) cap2 12 1 4) 10 21 9 4
    ([(1291438, -77367203968, 209212956), (745727, -94177981742, 120807774), (418344, -96571786560,
    67771728), (255944, -91730194696, 41462928)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5524 16777216).St)
    ([(1291438, 744806944, 209212956), (745727, -60657108062, 120807774), (418344, -89802032576,
    67771728), (255944, -98230469512, 41462928)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_1 : Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 5524 16777216) 12 1 4 10 21 9
    ([(1291438, 744806944, 209212956), (745727, -60657108062, 120807774), (418344, -89802032576,
    67771728), (255944, -98230469512, 41462928)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_1 job2_0
lemma job2 : ∃ st, Done 530588 (nOf shape) (sOf shape) 49 104 (lagrange 5524 16777216) 12 1 4 10 21 9 st := ⟨_, job2_1⟩

/-- The shape meets the window condition at level 104, for strings of up to 2^19 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 49 ((1 / 2) ^ 133) ((1 / 2) ^ 104) := by
  refine WindowCondition.shorter (M := 530588) hM fun T hT => ?_
  show Win 530588 (nOf shape) (sOf shape) 49 104 T
  rcases (by omega : T = 0 ∨ (22 ≤ T ∧ T ≤ 49) ∨ (1 ≤ T ∧ T ≤ 9) ∨ (10 ≤ T ∧ T ≤ 21)) with h | h | h | h
  · rw [h]; exact job1_3.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 50 checked calls, all but a 2^-1000 fraction of the maps are binding at level 104. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 49 × (Z M (nOf shape) (sOf shape) 49 → X) =>
      ¬ Binding (maps 49 e.1) e.2 104) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 104 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape50
