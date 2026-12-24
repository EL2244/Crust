import BraidConjugacy.Tubes.Complete
import BraidConjugacy.Tubes.StepTime

/-!
# The recursion takes polynomial time

This is Section 18.5 of the paper. The call for a tube whose orbit has `q` members multiplies the number of words by `q`
and their length by less than `2q`, but it divides the number of strands by at least `q`. Each level of the recursion
has at most `n²` calls. Only one call for each tube contributes to the answer, which therefore has `O(n)` factors.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

theorem sum_map_sorted {β : Type} [Coded β] [DecidableEq β] (s : Finset β) (f : β → ℕ) :
    ((sorted s).map f).sum = ∑ b ∈ s, f b := by
  rw [← List.sum_toFinset f (nodup_sorted s)]
  congr 1; ext; simp

/-! ## The calls are few, and their inputs are short -/

namespace Problem

variable {I : Problem} {T : Frame} {A A' : Finset ℕ} {N : ℕ}

/-- A bound on the size of a problem that passes to the contents of its tubes. -/
structure Fits (N : ℕ) (I : Problem) : Prop where
  count : I.2.length * I.1 ≤ N
  length : ∀ f ∈ I.2, (f.1.length + f.2.length) * I.1 ^ 2 ≤ N

/-- A round trip has at most `2q - 1 ≤ q²` factors, which the loss of strands pays for. -/
theorem Fits.contents (fits : I.Fits N) (h : I.Permutes T) (hA : A ∈ T.tubes) : (I.contents A A').Fits N := by
  have few := h.card_orbit_mul_le hA
  have path (B) : ((I.path A B).1.length + (I.path A B).2.length) * I.1 ^ 2 + N ≤ #(I.orbit A) * N := by
    obtain ⟨fs, ⟨lt, mem⟩, e⟩ := isProduct_path I A B
    rw [← e]
    refine le_trans ?_ (Nat.mul_le_mul_right N (Nat.succ_le_of_lt lt))
    clear lt e
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have := fits.length f (mem f List.mem_cons_self)
      have ih := ih fun g hg => mem g (List.mem_cons_of_mem _ hg)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_eq_add_one] at ih ⊢
      linarith
  refine ⟨le_trans ?_ fits.count, forall_mem_contents.2 fun B _ f hf => ?_⟩
  · refine le_of_eq_of_le ?_ (Nat.mul_le_mul_left _ few)
    simp [Problem.contents, length_sorted]; ring
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add (length_deleteWord_le ..) (length_deleteWord_le ..))).trans ?_
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (card_pos.2 ⟨A, self_mem_orbit I A⟩) 2)
  calc _ = ((I.roundTrip A B f).1.length + (I.roundTrip A B f).2.length) * (#(I.orbit A) * #A) ^ 2 := by
        simp only [Problem.contents]; ring
    _ ≤ ((I.roundTrip A B f).1.length + (I.roundTrip A B f).2.length) * I.1 ^ 2 := by gcongr
    _ ≤ _ := by
      have square : 2 * #(I.orbit A) ≤ #(I.orbit A) ^ 2 + 1 := by simpa using two_mul_le_add_sq #(I.orbit A) 1
      simp only [roundTrip, List.length_append, invRev_length]
      linarith [path B, path (braid f.1 • B), fits.length f hf, Nat.mul_le_mul_right N square]

end Problem

namespace OuterAlgorithm

variable (O : OuterAlgorithm) {α : Type} [Coded α] {budget : Option ℕ} {I J : Problem} {p : PowerWord}

theorem strands_le_of_calls (h : Calls O.children I J) : J.1 ≤ I.1 := by
  induction h with
  | refl => rfl
  | tail _ mem ih =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
    exact (card_lt_of_mem_comparisons hk).le.trans ih

/-- All calls have inputs of polynomial size. -/
theorem smallIf_calls {I : α → Problem} (hI : PTime enc I) : SmallIf enc fun a => Calls O.children (I a) := by
  let N (a : α) : ℕ := (I a).2.length * (I a).1 + ((I a).2.map fun f => f.1.length + f.2.length).sum * (I a).1 ^ 2
  have hN : PBound enc N := by polytime
  have word := smallIf_word hI.fst.pbound hN
  obtain ⟨b, hb, le⟩ := (SmallIf.le hI.fst.pbound).prod (.list hN (word.prod word))
  refine ⟨_, hb.add hI.size, fun a J calls => ?_⟩
  have fits : J.Fits (N a) := by
    induction calls with
    | refl =>
      exact ⟨Nat.le_add_right .., fun f hf => le_add_left <| Nat.mul_le_mul_right _ <|
        List.le_sum_of_mem (List.mem_map.2 ⟨f, hf, rfl⟩)⟩
    | tail _ mem ih =>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
      exact ih.contents (mem_comparisons.1 hk).1.1 (mem_comparisons.1 hk).2.1
  obtain rfl | ⟨K, -, mem⟩ := calls.cases_tail
  · exact Nat.le_add_left ..
  obtain ⟨pos, valid⟩ : 0 < J.1 ∧ J.Valid := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
    obtain ⟨-, tube, -, card⟩ := mem_comparisons.1 hk
    exact ⟨(Frame.tube_nonempty tube).card_pos, Problem.valid_contents card⟩
  have strands := O.strands_le_of_calls calls
  refine le_add_right (le a J ⟨strands, (Nat.le_mul_of_pos_right _ pos).trans fits.count, fun f hf => ?_⟩)
  have := (Nat.le_mul_of_pos_right _ (pow_pos pos 2)).trans (fits.length f hf)
  exact ⟨⟨by omega, (valid f hf).1.mono le_rfl strands⟩, by omega, (valid f hf).2.mono le_rfl strands⟩

/-- The squares of the numbers of strands do not increase in total. -/
theorem sum_sq_children_le (I : Problem) : ((O.children I).map fun J => max J.1 1 ^ 2).sum ≤ max I.1 1 ^ 2 := by
  rw [children, comparisons]
  split_ifs with h
  swap
  · exact Nat.zero_le _
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, sum_map_sorted]
  calc _ ≤ ∑ A ∈ (O.frame I).tubes, ∑ A' ∈ (O.frame' I).tubes, #A * #A' :=
        sum_le_sum fun A hA => le_trans (sum_le_sum fun A' hA' => by
          rw [(mem_filter.1 hA').2, ← sq]
          exact Nat.pow_le_pow_left (max_le le_rfl (Frame.tube_nonempty hA).card_pos) 2)
          (sum_le_sum_of_subset (filter_subset _ _))
    _ = I.1 ^ 2 := by rw [← sum_mul_sum, h.1.valid.sum_card_tubes, h.2.1.sum_card_tubes, sq]
    _ ≤ _ := Nat.pow_le_pow_left (le_max_left ..) 2

/-! ## The answers are short -/

/-- The factors that one call contributes to the answer. -/
def ownFactors (budget : Option ℕ) (I : Problem) (R : TubePairs) : PowerWord :=
  (O.choose budget I R).elim [] fun c => I.assemble (O.frame I) c fun _ => []

/-- The tubes at all depths form a tree with `n` leaves, and each contributes a bounded number of factors. -/
theorem length_solve_le (h : O.solve budget I = some p) : p.length + 6 ≤ 6 * max I.1 1 := by
  refine solve_induction h (fun I _ => by simp) fun I R c inner _ hc ih => ?_
  obtain ⟨splits, -, mem⟩ := works_of_choose hc
  have each (B) (hB : B ∈ (O.frame I).tubes) : (inner (I.comparedFor c B)).length + 2 + 4 ≤ 6 * #B :=
    (ih _ (mem B hB)).trans <| Nat.mul_le_mul_left 6 <|
      max_le (splits.1.card_representative hB).le (Frame.tube_nonempty hB).card_pos
  have total := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, splits.1.valid.sum_card_tubes, sum_const_nat (m := 4) fun _ _ => rfl] at total
  have length : (I.assemble (O.frame I) c inner).length =
      ∑ B ∈ (O.frame I).tubes, ((inner (I.comparedFor c B)).length + 2) + 2 := by
    rw [Frame.tubes, sum_image fun b h b' h' e => Prod.ext_iff.2 (Frame.block_eq (mem_blocks.1 h) (mem_blocks.1 h') e)]
    simp [Problem.assemble, ← sum_map_sorted]
    ring
  have := splits.one_lt
  omega

/-- Each factor of an answer is the contribution of one call, shifted to the strands of its tube. -/
theorem mem_solve (h : O.solve budget I = some p) : ∀ f ∈ p, ∃ J R k, Calls O.children I J ∧
    List.Sublist R (O.comparisons J) ∧ k ≤ I.1 ∧ f ∈ (O.ownFactors budget J R).map (shiftPower k) := by
  refine solve_induction h (fun _ _ _ h => nomatch h) fun I R c inner sub hc ih f hf => ?_
  obtain ⟨splits, -, mem⟩ := works_of_choose hc
  have : f ∈ O.ownFactors budget I R ∨ ∃ b ∈ blocks (O.frame I).2,
      f ∈ (inner (I.comparedFor c (braid (O.frame I).1 • Ico b.1 b.2))).map (shiftPower b.1) := by
    simp only [ownFactors, hc, Option.elim, Problem.assemble, List.mem_cons, List.mem_flatMap, List.mem_append,
      mem_sorted] at hf ⊢
    obtain e | e | ⟨b, hb, (e | e) | e⟩ := hf
    exacts [.inl (.inl e), .inl (.inr (.inl e)), .inl (.inr (.inr ⟨b, hb, .inl (.inl e)⟩)), .inr ⟨b, hb, e⟩,
      .inl (.inr (.inr ⟨b, hb, .inr e⟩))]
  obtain own | ⟨b, hb, shifted⟩ := this
  · exact ⟨I, R, 0, .refl, sub, Nat.zero_le _, List.mem_map.2 ⟨f, own, by simp [shiftPower, shiftWord]⟩⟩
  obtain ⟨f₁, inside, rfl⟩ := List.mem_map.1 shifted
  have tube : braid (O.frame I).1 • Ico b.1 b.2 ∈ (O.frame I).tubes := mem_image_of_mem _ hb
  obtain ⟨J, R', k, calls, sub', le : k ≤ #(I.representative _), deeper⟩ := ih _ (mem _ tube) f₁ inside
  obtain ⟨f₂, own, rfl⟩ := List.mem_map.1 deeper
  rw [splits.1.card_representative tube, card_smul_strands, Nat.card_Ico] at le
  exact ⟨J, R', b.1 + k, .head (List.mem_map.2 ⟨_, sub.subset (mem _ tube), rfl⟩) calls, sub',
    by have := (mem_blocks.1 hb).lt; have := splits.1.valid.le_last _ (mem_blocks.1 hb).hi_mem; omega,
    List.mem_map.2 ⟨f₂, own, by simp [shiftPower, shiftWord, Nat.add_assoc]⟩⟩

/-- All calls have answers of polynomial size. -/
theorem smallIf_answers :
    SmallIf enc fun (x : Option ℕ × Problem) y => ∃ J, Calls O.children x.2 J ∧ O.solve x.1 J = y := by
  have calls := O.smallIf_calls (I := fun x : Option ℕ × Problem => x.2) (by polytime)
  have factors := smallIf_mem <| smallIf_image
    ((SmallIf.mem (l := fun x => [x.1]) (by polytime)).prod <| calls.prod <|
      (smallIf_sublist (smallIf_image calls O.polyTime_comparisons)).prod (.le (n := fun x => x.2.1) (by polytime)))
    (g := fun y => (O.ownFactors y.1 y.2.1 y.2.2.1).map (shiftPower y.2.2.2))
    (by unfold ownFactors Problem.assemble shiftPower; polytime [O.polyTime_choose, O.frame_polyTime])
  refine (smallIf_mem <| smallIf_image (.list (n := fun x => 6 * x.2.1) (by polytime) factors)
    (g := fun p : PowerWord => [none, some p]) (by polytime)).mono ?_
  rintro x (_ | p) ⟨J, hJ, e⟩
  · exact ⟨_, ⟨[], ⟨Nat.zero_le _, fun _ h => nomatch h⟩, rfl⟩, by simp⟩
  have le := O.strands_le_of_calls hJ
  refine ⟨_, ⟨p, ⟨by have := O.length_solve_le e; omega, fun f hf => ?_⟩, rfl⟩, by simp⟩
  obtain ⟨K, R, k, hK, sub, hk, mem⟩ := O.mem_solve e f hf
  exact ⟨_, ⟨(x.1, K, R, k), ⟨by simp, hJ.trans hK, ⟨_, ⟨K, hJ.trans hK, rfl⟩, sub⟩, hk.trans le⟩, rfl⟩, mem⟩

/-! ## The time -/

/-- A table of calls and their answers. -/
abbrev Answers : Type := List ((Option ℕ × Problem) × Option PowerWord)

/-- The answer for the pair of tubes `k` in the call `x`, read from a table. -/
def lookUp (x : Option ℕ × Problem) (table : Answers) (k : Finset ℕ × Finset ℕ) : Option PowerWord :=
  if k ∈ O.comparisons x.2 then (table.find? (·.1 = (x.1, x.2.contents k.1 k.2))).bind (·.2) else none

theorem solve_eq_step (x : Option ℕ × Problem) (l : List (Option ℕ × Problem))
    (all : ∀ J ∈ O.children x.2, (x.1, J) ∈ l) :
    O.solve x.1 x.2 = O.step x.1 x.2 (O.lookUp x (l.map fun y => (y, O.solve y.1 y.2))) := by
  rw [solve]
  unfold lookUp
  refine congrArg _ (funext fun k => dite_congr rfl (fun hk => ?_) fun _ => rfl)
  generalize found : List.find? _ _ = o
  cases o
  · exact (List.find?_eq_none.1 found _ (List.mem_map_of_mem (all _ (List.mem_map_of_mem hk)))
      (decide_eq_true rfl)).elim
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    obtain rfl : y = (x.1, x.2.contents k.1 k.2) := of_decide_eq_true (List.find?_some found :)
    rfl

theorem polyTime_step : PolyTime fun y : (Option ℕ × Problem) × Answers => O.step y.1.1 y.1.2 (O.lookUp y.1 y.2) := by
  have : PolyTime fun y : (Option ℕ × Problem) × Answers × Finset ℕ × Finset ℕ => O.lookUp y.1 y.2.1 y.2.2 := by
    unfold lookUp; polytime [O.polyTime_comparisons]
  unfold step Problem.assemble shiftPower
  polytime [O.polyTime_choose, O.frame_polyTime, O.polyTime_comparisons]

/-- **The algorithm takes polynomial time**, in its input and its budget. -/
theorem polyTime_solve : PolyTime fun x : Option ℕ × Problem => O.solve x.1 x.2 := by
  let children (x : Option ℕ × Problem) := (O.children x.2).map fun J => (x.1, J)
  have calls {x y} (h : Calls children x y) : y.1 = x.1 ∧ Calls O.children x.2 y.2 := by
    induction h with
    | refl => exact ⟨rfl, .refl⟩
    | tail _ mem ih => obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 mem; exact ⟨ih.1, ih.2.tail hJ⟩
  have arguments : SmallIf enc (Calls children) :=
    ((SmallIf.mem (l := fun x => [x.1]) (by polytime)).prod (O.smallIf_calls (I := (·.2)) (by polytime))).mono
      fun x y h => ⟨by simp [(calls h).1], (calls h).2⟩
  exact polyTime_of_recursion (children := children) (combine := fun x table => O.step x.1 x.2 (O.lookUp x table))
    (depth := fun x => x.2.1) (weight := fun x => max x.2.1 1 ^ 2)
    (eq := fun x l all => O.solve_eq_step x l (List.forall_mem_map.1 all))
    (deeper := fun x => List.forall_mem_map.2 (List.forall_mem_map.2 fun _ => card_lt_of_mem_comparisons))
    (pos := fun _ => pow_pos (by omega) 2)
    (lighter := fun x => by simpa only [children, List.map_map, Function.comp_def] using O.sum_sq_children_le x.2)
    (arguments := arguments)
    (results := O.smallIf_answers.mono fun x _ ⟨y, h, e⟩ => ⟨y.2, (calls h).2, (calls h).1 ▸ e⟩)
    (by simp only [children, OuterAlgorithm.children]; polytime [O.polyTime_comparisons]) O.polyTime_step
    (by polytime) (by polytime)

end OuterAlgorithm

end BraidConjugacy
