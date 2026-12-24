import WindowCheck
import CascadeGame
/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/
namespace SpotCheckBinding.CascadeBinding.Shape43
set_option maxRecDepth 100000

/-- Calls and digest bits of each stratum, first stratum first. -/
def shape : List (ℕ × ℕ) :=
  [(1515, 9), (1515, 9), (1515, 9), (1515, 9), (1515, 9), (1516, 9), (1514, 9), (1518, 10), (1590,
    9), (1611, 9), (1296, 9), (1350, 8), (1116, 8), (807, 9), (591, 9), (559, 8), (538, 8), (325,
    9), (105, 7), (41, 15), (46, 14), (8, 17), (53, 12), (31, 19), (30, 20), (31, 20), (3, 18), (45,
    14), (4, 20), (37, 15), (10, 19), (31, 19), (27, 19), (15, 21), (15, 22), (10, 22), (15, 19),
    (5, 26), (4, 30), (5, 31), (6, 32), (1, 58)]
lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=
  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s

/-- θ = 1/128, for 20 ≤ T ≤ 42. -/
def cap0 (s : ℕ) : ℕ × ℕ := [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)].getD (41 - s) (0, 0)
lemma run0 : ((knapsack 1070).go (tables (nOf shape) (sOf shape) cap0 1 128 8) 20 42 19 23
    (List.replicate 1070 0, List.replicate 1070 0)).isSome = true := by decide +kernel
lemma job0 : ∃ st, Done 530588 (nOf shape) (sOf shape) 42 84 (knapsack 1070) 1 128 8 20 42 19 st :=
  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run0
  ⟨st, Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) h (Done.init (knapsack_init _))⟩

/-- θ = 34/1, for 0 ≤ T ≤ 11. -/
def cap1 (s : ℕ) : ℕ × ℕ := [(1, 1), (6, 6), (5, 5), (4, 4), (5, 5), (15, 15), (10, 10), (15, 15), (15, 15), (27, 27), (31,
    31), (10, 10), (37, 37), (4, 4), (45, 45), (3, 3), (31, 31), (30, 30), (31, 31), (52, 52), (8,
    8), (46, 46), (41, 41), (79, 79), (84, 126), (81, 144), (81, 146), (83, 150), (83, 162), (77,
    171), (76, 177), (80, 671), (80, 624), (80, 437), (82, 305), (80, 186), (80, 186), (80, 186),
    (80, 186), (80, 186), (80, 186), (80, 186)].getD (41 - s) (0, 0)
lemma run1_0 : (lagrange 5978 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 11 14 28
    ([(527445, 0, 0), (62131, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5978 16777216).St)
    ([(527445, -95768066872, 30591810), (62131, -43175886864, 3603598)] : List (ℕ × ℤ × ℤ)) :=
  Mach.go_add 23 5 ([(527445, -6999564074, 30591810), (62131, -833300972, 3603598)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 18 5 ([(527445, -24059815497, 30591810), (62131, -4091699136, 3603598)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 13 5 ([(527445, -42103904751, 30591810), (62131, -9109661988, 3603598)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 8 5 ([(527445, -61040069253, 30591810), (62131, -14913545703, 3603598)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <|
  Mach.go_add 3 5 ([(527445, -82503112742, 30591810), (62131, -26563243700, 3603598)] : List (ℕ × ℤ × ℤ)) (by decide +kernel) <| by decide +kernel
lemma job1_0 : Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 5978 16777216) 34 1 2 1 11 14
    ([(527445, -95768066872, 30591810), (62131, -43175886864, 3603598)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_0 (Done.init (lagrange_init _ _ [527445, 62131]))
lemma run1_1 : (lagrange 5978 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 11 7 7
    ([(527445, -95768066872, 30591810), (62131, -43175886864, 3603598)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5978 16777216).St)
    ([(527445, -107642547871, 30591810), (62131, -87901960694, 3603598)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_1 : Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 5978 16777216) 34 1 2 1 11 7
    ([(527445, -107642547871, 30591810), (62131, -87901960694, 3603598)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_1 job1_0
lemma run1_2 : (lagrange 5978 16777216).go (tables (nOf shape) (sOf shape) cap1 34 1 2) 1 11 0 7
    ([(527445, -107642547871, 30591810), (62131, -87901960694, 3603598)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 5978 16777216).St)
    ([(527445, -114324959068, 30591810), (62131, -133668105671, 3603598)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job1_2 : Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 5978 16777216) 34 1 2 1 11 0
    ([(527445, -114324959068, 30591810), (62131, -133668105671, 3603598)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run1_2 job1_1
lemma job1 : ∃ st, Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 5978 16777216) 34 1 2 1 11 0 st := ⟨_, job1_2⟩

/-- θ = 12/1, for 12 ≤ T ≤ 19. -/
def cap2 (s : ℕ) : ℕ × ℕ := [(1, 1), (6, 6), (5, 5), (4, 4), (5, 5), (9, 9), (8, 8), (9, 9), (9, 9), (10, 11), (10, 12), (8,
    8), (10, 12), (4, 4), (10, 13), (3, 3), (10, 12), (10, 11), (10, 12), (10, 13), (7, 7), (10,
    13), (10, 13), (95, 95), (7, 155), (5, 250), (5, 222), (6, 267), (6, 402), (4, 545), (3, 778)].getD (41 - s) (0, 0)
lemma run2_0 : (lagrange 4564 16777216).go (tables (nOf shape) (sOf shape) cap2 12 1 4) 12 19 11 31
    ([(1535986, 0, 0), (1150441, 0, 0), (703842, 0, 0), (512153, 0, 0)] : List (ℕ × ℤ × ℤ)) = some (α := (lagrange 4564 16777216).St)
    ([(1535986, -50818037270, 89087188), (1150441, -66293486673, 66725578), (703842, -78099622768,
    40822836), (512153, -79940138338, 29704874)] : List (ℕ × ℤ × ℤ)) := by decide +kernel
lemma job2_0 : Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 4564 16777216) 12 1 4 12 19 11
    ([(1535986, -50818037270, 89087188), (1150441, -66293486673, 66725578), (703842, -78099622768,
    40822836), (512153, -79940138338, 29704874)] : List (ℕ × ℤ × ℤ)) :=
  Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide) run2_0 (Done.init (lagrange_init _ _ [1535986, 1150441, 703842, 512153]))
lemma job2 : ∃ st, Done 530588 (nOf shape) (sOf shape) 42 84 (lagrange 4564 16777216) 12 1 4 12 19 11 st := ⟨_, job2_0⟩

/-- The shape meets the window condition at level 84, for strings of up to 2^19 + 6,300 bits. -/
theorem window {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    WindowCondition M (nOf shape) (sOf shape) 640 42 ((1 / 2) ^ 133) ((1 / 2) ^ 84) := by
  refine WindowCondition.shorter (M := 530588) hM fun T hT => ?_
  show Win 530588 (nOf shape) (sOf shape) 42 84 T
  rcases (by omega : T = 0 ∨ (20 ≤ T ∧ T ≤ 42) ∨ (1 ≤ T ∧ T ≤ 11) ∨ (12 ≤ T ∧ T ≤ 19)) with h | h | h | h
  · rw [h]; exact job1_2.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact job0.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job1.choose_spec.2.2 T (by omega) hT h.1 h.2
  · exact job2.choose_spec.2.2 T (by omega) hT h.1 h.2

open Classical in
/-- With 43 checked calls, all but a 2^-1000 fraction of the maps are binding at level 84. -/
theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)
    {M : ℕ} (hM : M ≤ 2 ^ 19 + 6300) :
    pr (fun e : EE M (nOf shape) (sOf shape) X 42 × (Z M (nOf shape) (sOf shape) 42 → X) =>
      ¬ Binding (maps 42 e.1) e.2 84) ≤ (1 / 2) ^ 1000 :=
  cascade_binding hX 84 (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)

#print axioms binding
end SpotCheckBinding.CascadeBinding.Shape43
