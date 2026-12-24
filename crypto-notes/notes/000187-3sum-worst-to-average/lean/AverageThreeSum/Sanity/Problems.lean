import AverageThreeSum.Graphs
import AverageThreeSum.Sanity.Solvers
import AverageThreeSum.Wedge

/-!
# The problems are not solved for free, and the theorems apply

An algorithm that guesses without reading its input fails. The hypotheses of the theorems for graphs hold together for
the textbook solver, and a reduction cannot promise more than is possible.
-/

noncomputable section
namespace AverageThreeSum
open Filter
open scoped BigOperators

/-! ## Algorithms that ignore their input -/

section
variable {X J Γ : Type} [AddCommGroup X] [Finite X] [Written X] [Fintype J] [Written J] [AddCommGroup Γ] [Finite Γ]
  {sum : X → J → Γ}

/-- A verdict that does not depend on the instance has no advantage. -/
theorem blind_decision [Written Γ] [Nonempty J] (verdict : Law Bool) :
    (plantedDecision sum).success (fun _ => verdict) = 0 ∧ (decisionWithTarget sum).success (fun _ => verdict) = 0 := by
  simp [Fintype.expect_const]

/-- A guess is the planted solution with probability at most one over the number of candidates. -/
theorem blind_recovery (guess : Law (Option J)) :
    (plantedRecovery sum).success (fun _ => guess) ≤ 1 / Fintype.card J := by
  classical
  simp only [Law.bind_const, Fintype.expect_eq_sum_div_card, Law.pr_eq, ← Law.ex_sum]
  gcongr
  exact guess.ex_le_const fun answer => by cases answer <;> simp

/-- A guess is a solution of a uniform instance with probability at most one over the order of the group. -/
theorem blind_search [Nonempty J] (free : FreeSums sum) (guess : Law (Option J)) :
    (search sum).success (fun _ => guess) ≤ 1 / Nat.card Γ := by
  have candidates : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  refine (free.findsSolution_unif _).trans_le ?_
  refine (mul_le_mul_of_nonneg_left (blind_recovery (sum := sum) guess) density_pos.le).trans_eq ?_
  rw [density]
  field_simp

/-- It is rarely a solution of a planted instance. -/
theorem blind_plantedSearch [Nonempty J] (free : FreeSums sum) (guess : Law (Option J)) :
    (plantedSearch sum).success (fun _ => guess) ^ 2 ≤ (1 + density J Γ) / Fintype.card J := by
  have dense : 0 < 1 + density J Γ := add_pos one_pos density_pos
  rcases (Finset.expect_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg .. :
    0 ≤ (plantedSearch sum).success fun _ => guess).eq_or_lt with zero | pos
  · exact (congrArg (· ^ 2) zero).ge.trans (by rw [zero_pow two_ne_zero]; positivity)
  · have := (free.recovery_of_plantedSearch le_rfl pos le_rfl).trans (blind_recovery guess)
    rwa [div_le_iff₀ dense, one_div_mul_eq_div] at this

/-- A list of guesses contains the planted solution with probability at most its share of the candidates. -/
theorem blind_searchWithTarget [Written Γ] {length : ℕ} (guesses : Law (Fin length → Option J)) :
    (searchWithTarget sum length).success (fun _ => guesses) ≤ length / Fintype.card J := by
  classical
  simp only [Law.ex_const, Fintype.expect_eq_sum_div_card]
  gcongr
  refine (guesses.ex_card_filter Finset.univ fun j list => ∃ i, list i = some j).ge.trans ?_
  refine guesses.ex_le_const fun list => Nat.cast_le.2 ?_
  refine (Finset.card_le_card_of_injOn (t := Finset.univ.image list) some (fun j listed => by simpa using listed)
    (Option.some_injective _).injOn).trans (Finset.card_image_le.trans_eq (by simp))

/-- A guess is rarely the only solution. -/
theorem blind_uniqueSearch (free : FreeSums sum) (sparse : density J Γ ≤ 1 / 2) (guess : Law (Option J)) :
    (uniqueSearch sum).success (fun _ => guess) ≤ 2 / Fintype.card J := by
  rcases le_or_gt ((uniqueSearch sum).success fun _ => guess) 0 with zero | pos
  · exact zero.trans (by positivity)
  · have := (free.recovery_of_uniqueSearch sparse pos le_rfl).trans (blind_recovery guess)
    rw [div_eq_mul_one_div]
    linarith

end

/-- In the worst case, one answer cannot serve two inputs that have no correct answer in common. -/
theorem blind_worstCase {X Y : Type} [Written X] [Written Y] {correct : X → Y → Prop} {x x' : X}
    (apart : ∀ y, correct x y → ¬ correct x' y) (answer : Law Y) :
    (worstCase correct).success (fun _ => answer) ≤ 1 / 2 := by
  have : Nonempty X := ⟨x⟩
  have least := (le_success_worstCase (correct := correct) (A := fun _ => answer)).1 le_rfl
  linarith [least x, least x', answer.pr_mono apart, answer.pr_not (correct x')]

/-- If all weights are zero then every clique is a solution, and if all are one then none is. -/
theorem blind_zeroWeightClique {k N : ℕ} (c : ℕ) (two : 2 ≤ k) (pos : 0 < N) (answer) :
    (zeroWeightClique k c N).success (fun _ => answer) ≤ 1 / 2 := by
  have one : |(1 : ℤ)| ≤ (N ^ c : ℕ) := by exact_mod_cast Nat.pow_pos pos
  refine blind_worstCase (x := fun _ _ _ => ⟨0, by simp⟩) (x' := fun _ _ _ => ⟨1, one⟩) (fun y zeros ones => ?_) answer
  obtain ⟨j, zero⟩ := ones.1 (zeros.2 ⟨fun _ => ⟨0, pos⟩, by simp [integerWeight, cliqueWeight]⟩)
  have : Nonempty (Pair k) := ⟨⟨(⟨0, by omega⟩, ⟨1, two⟩), Nat.zero_lt_one⟩⟩
  simp [integerWeight, cliqueWeight] at zero

/-- The weight of a triangle is the sum of the weights of its three edges. -/
theorem cliqueWeight_three {Γ : Type} [AddCommGroup Γ] {n : ℕ} (w : Pair 3 → Fin n → Fin n → Γ) (u v z : Fin n) :
    cliqueWeight Γ 3 n w ![u, v, z] =
      w ⟨(0, 1), by decide⟩ u v + w ⟨(0, 2), by decide⟩ u z + w ⟨(1, 2), by decide⟩ v z := by
  have pairs : (Finset.univ : Finset (Pair 3)) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
    decide
  rw [cliqueWeight, pairs, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  rfl

theorem blind_allEdgesTriangle {N : ℕ} (c : ℕ) (pos : 0 < N) (answer) :
    (allEdgesTriangle c N).success (fun _ => answer) ≤ 1 / 2 := by
  have one : |(1 : ℤ)| ≤ (N ^ c : ℕ) := by exact_mod_cast Nat.pow_pos pos
  refine blind_worstCase (x := fun _ _ _ => ⟨0, by simp⟩) (x' := fun _ _ _ => ⟨1, one⟩) (fun y zeros ones => ?_) answer
  let u : Fin N := ⟨0, pos⟩
  obtain ⟨z, zero⟩ := (ones u u).1 ((zeros u u).2 ⟨u, by simp [integerWeight, cliqueWeight]⟩)
  simp [integerWeight, cliqueWeight_three] at zero

/-- Three zero vectors add up to zero, and three vectors of ones do not. -/
theorem blind_threeXor {c N : ℕ} (bits : 0 < c) (three : 3 ≤ N) :
    (∀ answer, (threeXor c N).success (fun _ => answer) ≤ 1 / 2) ∧
      ∀ answer, (threeListXor c N).success (fun _ => answer) ≤ 1 / 2 := by
  let first : Fin (c * Nat.clog 2 N) := ⟨0, Nat.mul_pos bits (Nat.clog_pos one_lt_two (by omega))⟩
  have odd : (1 + 1 + 1 : Fin (c * Nat.clog 2 N) → ZMod 2) ≠ 0 := fun zero =>
    absurd (congrFun zero first) (show (1 + 1 + 1 : ZMod 2) ≠ 0 by decide)
  obtain ⟨I⟩ := nonempty_triple three
  constructor
  · refine blind_worstCase (x := 0) (x' := 1) fun y zeros ones => ?_
    obtain ⟨I', zero⟩ := ones.1 (zeros.2 ⟨I, by simp [tripleSum]⟩)
    exact odd ((tripleSum_eq _ I').symm.trans zero)
  · refine blind_worstCase (x := 0) (x' := 1) fun y zeros ones => ?_
    obtain ⟨_, _, _, zero⟩ := ones.1 (zeros.2 ⟨I.val 0, I.val 0, I.val 0, by simp⟩)
    exact odd zero

/-! ## Shortest paths -/

/-- The graph without edges and the complete graph with weights zero have different distances. -/
theorem blind_shortestPaths (c : ℕ) {N : ℕ} (two : 2 ≤ N) (answer) :
    (shortestPaths c N).success (fun _ => answer) ≤ 1 / 2 := by
  refine blind_worstCase (x := fun _ _ => none) (x' := fun _ _ => some ⟨0, by simp⟩) (fun y empty full => ?_) answer
  have stays {u v : Fin N} {d : ℤ} (walk : Walk (W := N ^ c) (fun _ _ => none) u v d) : v = u ∧ d = 0 := by
    cases walk with
    | nil => exact ⟨rfl, rfl⟩
    | step _ edge => cases edge
  have free {u v : Fin N} {d : ℤ} (walk : Walk (W := N ^ c) (fun _ _ => some ⟨0, by simp⟩) u v d) : d = 0 := by
    induction walk with
    | nil => rfl
    | step _ edge zero => cases edge; simpa using zero
  have empty := empty (fun _ _ walk => (stays walk).2.ge) ⟨0, by omega⟩ ⟨1, two⟩
  have full := full (fun _ _ walk => (free walk).ge) ⟨0, by omega⟩ ⟨1, two⟩
  generalize y ⟨0, by omega⟩ ⟨1, two⟩ = distance at empty full
  cases distance with
  | none => exact full _ (.step .nil rfl)
  | some d => cases (stays empty.1).1

/-- An algorithm without coins that has any success in the worst case is right on every input. -/
theorem correct_of_success {X Y : Type} [Written X] [Written Y] {correct : X → Y → Prop} {f : X → Y}
    (h : 0 < (worstCase correct).success fun x => .pure (f x)) (x : X) : correct x (f x) := by
  have : Nonempty X := ⟨x⟩
  have := h.trans_le ((le_success_worstCase (correct := correct) (A := fun x => .pure (f x))).1 le_rfl x)
  by_contra wrong
  simp [Law.pr, Law.pure, wrong] at this

/-- Two algorithms without coins that are always right give the same table on a graph without negative cycles. -/
theorem distances_unique {c N : ℕ} {f g : (shortestPaths c N).Input → (shortestPaths c N).Output}
    (hf : 0 < (shortestPaths c N).success fun G => .pure (f G))
    (hg : 0 < (shortestPaths c N).success fun G => .pure (g G))
    (G : WeightedDigraph (N ^ c) N) (cycles : ∀ u d, Walk G u u d → 0 ≤ d) : f G = g G := by
  funext u v
  have hf := correct_of_success hf G cycles u v
  have hg := correct_of_success hg G cycles u v
  generalize f G u v = a, g G u v = b at hf hg
  exact match a, b, hf, hg with
    | none, none, _, _ => rfl
    | none, some _, ha, hb => (ha _ hb.1).elim
    | some _, none, ha, hb => (hb _ ha.1).elim
    | some _, some _, ha, hb => congrArg some (Subtype.ext (ha.unique hb))

/-- The edges `0 → 1`, `1 → 2` and `0 → 2` have the weights `3`, `-2` and `2`. -/
def detour : WeightedDigraph (3 ^ 1) 3 :=
  ![![none, some ⟨3, by decide⟩, some ⟨2, by decide⟩], ![none, none, some ⟨-2, by decide⟩], ![none, none, none]]

/-- The detour over the negative edge is shorter, and there is no way back. -/
theorem distances_example {f : (shortestPaths 1 3).Input → (shortestPaths 1 3).Output}
    (hf : 0 < (shortestPaths 1 3).success fun G => .pure (f G)) :
    f detour 0 2 = some ⟨1, by decide⟩ ∧ f detour 2 0 = none := by
  let height : Fin 3 → ℤ := ![0, 3, 1]
  have edges : ∀ z v, ∀ w ∈ detour z v, height v ≤ height z + w ∧ z < v := by decide
  have walks {u v : Fin 3} {d : ℤ} (walk : Walk detour u v d) : height v ≤ height u + d ∧ u ≤ v := by
    induction walk with
    | nil => simp
    | step _ edge ih => exact ⟨by linarith [ih.1, (edges _ _ _ edge).1], ih.2.trans (edges _ _ _ edge).2.le⟩
  have correct := correct_of_success hf detour fun u d walk => by linarith [(walks walk).1]
  have there := correct 0 2
  have back := correct 2 0
  have short : Walk detour 0 2 1 :=
    .step (w := ⟨-2, by decide⟩) (z := 1) (.step (w := ⟨3, by decide⟩) (z := 0) .nil rfl) rfl
  generalize f detour 0 2 = a, f detour 2 0 = b at there back
  constructor
  · cases a with
    | none => exact (there _ short).elim
    | some d =>
      exact congrArg some (Subtype.ext (there.unique ⟨short, fun _ walk => by simpa [height] using (walks walk).1⟩))
  · cases b with
    | none => rfl
    | some d => exact absurd (walks back.1).2 (by decide)

/-- The table has to be written, so the exponent of shortest paths is at least 2. -/
theorem Solvable.two_le {cost : Cost} {c : ℕ} {τ : ℝ} (h : Solvable cost (shortestPaths c) τ) : 2 ≤ τ := by
  obtain ⟨A, cheap, -⟩ := h
  obtain ⟨N, writes, two⟩ := (cheap.output_le.and (eventually_ge_atTop 2)).exists
  have table : N * (N * 1) ≤ ⌊(N : ℝ) ^ τ⌋₊ :=
    le_trans (Nat.mul_le_mul_left N (Nat.mul_le_mul_left N (Nat.le_add_right 1 _))) (writes fun _ _ => none)
  have large : (1 : ℝ) < N := by exact_mod_cast two
  rw [← Real.rpow_le_rpow_left_iff large, Real.rpow_two, sq]
  exact le_trans (by exact_mod_cast (mul_one N ▸ table)) (Nat.floor_le (by positivity))

/-! ## The theorems apply -/

theorem SolvedAbove.weak {k : ℝ} {R : ℕ → Problem} (h : SolvedAbove k R) (cost : Cost) : HasWeakSolver cost R k :=
  let ⟨_, pos, solves⟩ := h
  fun δ (slack : 0 < δ) => (solves cost _ (lt_add_of_pos_right k slack)).less (by growth)

/-- `Triangles` with `α = 0.14`, `ρ = 3` and `ξ = 0`: all its hypotheses hold. -/
theorem triangles_apply (cost : Cost) {τ : ℝ} (lt : 3 < τ) (c : ℕ) :
    Solvable cost (allEdgesTriangle c) τ ∧ Solvable cost (shortestPaths c) τ :=
  triangles cost 0.14 3 0 τ (fun n => max (n ^ 3) 1) (by norm_num) some_thin_products le_rfl
    (by exact_mod_cast orderBetween_pow 3) zero_le_one _ .search
    (by simpa using (random_cliques_solved (k := 3) (by norm_num) .search).weak cost) (by simpa using lt) c

/-- `Cliques` with `α = 0.14` and `ξ = 0`. -/
theorem cliques_apply (cost : Cost) {k : ℕ} (parts : 0 < k) (thirds : 3 ∣ k) {τ : ℝ} (lt : k < τ) (c : ℕ) :
    Solvable cost (zeroWeightClique k c) τ :=
  have three := Nat.le_of_dvd parts thirds
  cliques cost k 0.14 0 τ (fun n => max (n ^ k) 1) parts thirds (by norm_num) some_thin_products (orderBetween_pow k)
    (sub_nonneg.2 (by exact_mod_cast (by omega : 2 ≤ k))) _ .plantedRecovery
    (by simpa using (random_cliques_solved (k := k) (by omega) .plantedRecovery).weak cost) (by simpa using lt) c

/-- `Reduces` can fail: the textbook solver for random lists does not give a sublinear algorithm for 3SUM. -/
theorem not_reduces (cost : Cost) {τ ϑ x ι : ℝ} (sublinear : τ < 1) (slow : 2 < ϑ) (weak : 0 < x) (pos : 0 < ι) :
    ¬ Reduces cost (threeSum 1) τ randomThreeSum ϑ x ι := fun h => by
  obtain ⟨a, above, below⟩ := exists_between slow
  have member : threeSum ∈ [threeSum, threeListSum] := by simp
  have solver := (threeSum_quadratic cost above threeSum member 4).solvable.finds member (by linarith) below
  exact sublinear.not_ge (Solvable.one_le (Q := threeSum) (h.solvable pos (solver.less (by growth))) member)

end AverageThreeSum
