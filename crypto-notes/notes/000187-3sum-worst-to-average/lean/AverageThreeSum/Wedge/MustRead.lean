import AverageThreeSum.Weakening
import AverageThreeSum.Wedge.Fresh
import AverageThreeSum.Wedge.Reading

/-!
# An algorithm for 3SUM must read a constant fraction of its list

So neither exponent in (1.1) is below 1. For circuits this is immediate, since the inputs count toward the size. A
program reads at most one entry in each step, and we show that a few entries are not enough.
-/

namespace AverageThreeSum
open Filter Finset Function

variable {n W t : ℕ} {cost : Cost}

private theorem one_le_of_linear {c a : ℝ} (pos : 0 < c) (h : ∀ᶠ n : ℕ in atTop, c * n ≤ ⌊(n : ℝ) ^ a⌋₊ + 3) :
    1 ≤ a := by
  refine not_lt.1 fun lt => ?_
  have sublinear : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a + 3 < c * n := by growth
  obtain ⟨n, large, small⟩ := (h.and sublinear).exists
  linarith [Nat.floor_le (Real.rpow_nonneg n.cast_nonneg a)]

private theorem le_length_list (pos : 0 < W) : n ≤ Written.length (Fin n → Bounded W) :=
  Nat.le_mul_of_pos_right (m := (2 * W).size) n (not_le.1 (mt Nat.size_le.1 (by omega)))

/-! ## Random lists

However cleverly `t` entries are chosen, they contain a solution with probability at most `t³ / (2 W + 1)`. -/

section
variable {next : ℕ → (Fin n → Bounded W) → Fin n}

variable (next) in
/-- The entry that is read at the time `c` is new, and it forms a solution with those from the earlier times `a` and
`b`. -/
private def Completes (a b c : ℕ) (h : Fin n → Bounded W) : Prop :=
  (a < c ∧ b < c ∧ ∀ k < c, next k h ≠ next c h) ∧ (h (next a h) + h (next b h) + h (next c h) : ℤ) = 0

/-- One of the three entries of a solution is the last to be seen. -/
private theorem exists_completes {h : Fin n → Bounded W} {I : Triple n} (zero : integerSum W n h I = 0)
    (seen : ∀ s, ∃ i < t, next i h = I.val s) : ∃ i : Fin t × Fin t × Fin t, Completes next i.1 i.2.1 i.2.2 h := by
  have earliest (s : Fin 3) : ∃ i : Fin t, next i h = I.val s ∧ ∀ k < i.val, next k h ≠ next i h :=
    have ⟨early, found⟩ := Nat.find_spec (seen s)
    ⟨⟨_, early⟩, found, fun k lt same => Nat.find_min (seen s) lt ⟨lt.trans early, same.trans found⟩⟩
  choose time position new using earliest
  have injective : Injective time := fun s s' same => I.injective (by rw [← position, ← position, same])
  have distinct : time 0 ≠ time 1 ∧ time 0 ≠ time 2 ∧ time 1 ≠ time 2 := by simp [injective.eq_iff]
  simp only [integerSum, tripleSum_eq, ← position] at zero
  obtain last | last | last : (time 0 < time 2 ∧ time 1 < time 2) ∨ (time 0 < time 1 ∧ time 2 < time 1) ∨
      (time 1 < time 0 ∧ time 2 < time 0) := by omega
  · exact ⟨(time 0, time 1, time 2), ⟨last.1, last.2, new 2⟩, zero⟩
  · exact ⟨(time 0, time 2, time 1), ⟨last.1, last.2, new 1⟩, by dsimp only; omega⟩
  · exact ⟨(time 1, time 2, time 0), ⟨last.1, last.2, new 0⟩, by dsimp only; omega⟩

private theorem pr_completes_le (adaptive : Adaptive next) (a b c : ℕ) :
    (unif (Fin n → Bounded W)).pr (Completes next a b c) ≤ 1 / Fintype.card (Bounded W) := by
  let New (h : Fin n → Bounded W) : Prop := a < c ∧ b < c ∧ ∀ k < c, next k h ≠ next c h
  -- Changing the new entry does not change which positions are read up to then.
  have same {h} (new : New h) (x : Bounded W) {k : ℕ} (le : k ≤ c) : next k (update h (next c h) x) = next k h :=
    adaptive k _ _ fun i lt => update_of_ne (new.2.2 i (lt.trans_le le)) ..
  -- So wherever that entry lies, only one of its values completes the solution.
  have each (u : Fin n) : ((unif (Fin n → Bounded W)).pr fun h => next c h = u ∧ Completes next a b c h) ≤
      ((unif (Fin n → Bounded W)).pr fun h => next c h = u ∧ New h) / Fintype.card (Bounded W) := by
    refine (Law.pr_congr _ fun _ => and_assoc.symm).trans_le (pr_and_le_div u ?_ ?_)
    · rintro h x ⟨rfl, new⟩
      refine ⟨same new x le_rfl, new.1, new.2.1, fun k lt => ?_⟩
      rw [same new x lt.le, same new x le_rfl]
      exact new.2.2 k lt
    · rintro h x ⟨rfl, new⟩ before after
      rw [same new x new.1.le, same new x new.2.1.le, same new x le_rfl, update_of_ne (new.2.2 a new.1),
        update_of_ne (new.2.2 b new.2.1), update_self] at after
      exact Subtype.ext (by omega)
  rw [Law.pr_eq_sum_fiber _ _ (next c)]
  refine (sum_le_sum fun u _ => each u).trans ?_
  rw [← sum_div, ← Law.pr_eq_sum_fiber]
  exact div_le_div_of_nonneg_right (Law.pr_le_one ..) (Nat.cast_nonneg _)

/-- A union bound over the three times. -/
theorem Adaptive.pr_sees_solution_le (adaptive : Adaptive next) (t : ℕ) :
    ((unif (Fin n → Bounded W)).pr fun h => ∃ I, integerSum W n h I = 0 ∧ ∀ s, ∃ i < t, next i h = I.val s) ≤
      t ^ 3 / (2 * W + 1) :=
  calc _ ≤ (unif (Fin n → Bounded W)).pr fun h => ∃ i : Fin t × Fin t × Fin t, Completes next i.1 i.2.1 i.2.2 h :=
        Law.pr_mono _ fun _ ⟨_, zero, seen⟩ => exists_completes zero seen
    _ ≤ Fintype.card (Fin t × Fin t × Fin t) * (1 / Fintype.card (Bounded W)) :=
        Law.pr_exists_le_card_mul_const _ fun _ => pr_completes_le adaptive ..
    _ = _ := by simp [card_bounded, pow_three, div_eq_mul_inv]

end

/-- We may as well read the three entries of the answer, too. -/
theorem Reads.pr_solves_le [NeZero n] {f : (Fin n → Bounded W) → Option (Triple n)} (reads : Reads t f) :
    ((unif (Fin n → Bounded W)).pr fun h => ∃ I ∈ f h, integerSum W n h I = 0) ≤ (t + 3) ^ 3 / (2 * W + 1) := by
  obtain ⟨next, adaptive, settles⟩ := reads
  let further (i : ℕ) (h : Fin n → Bounded W) : Fin n :=
    if i < t then next i h else (f h).elim 0 (·.val (Fin.ofNat 3 (i - t)))
  have still : Adaptive further := fun i h h' agree => by
    have early (k : ℕ) (lt : k < i) (lt' : k < t) : h' (next k h) = h (next k h) := by
      simpa only [further, ite_eq_left lt'] using agree k lt
    refine ite_congr rfl (fun _ => adaptive i h h' fun k lt => early k lt (by omega)) fun _ => ?_
    rw [settles h h' fun k lt => early k (by omega) lt]
  refine le_trans (Law.pr_mono _ ?_) ((still.pr_sees_solution_le (t + 3)).trans_eq (by simp))
  rintro h ⟨I, (answer : f h = some I), zero⟩
  exact ⟨I, zero, fun s => ⟨t + s, by omega, by simp [further, answer]⟩⟩

/-- The same holds on average over the coins. -/
theorem AlwaysReads.findsSolution_le [NeZero n] {A : (Fin n → Bounded W) → Law (Option (Triple n))}
    (reads : AlwaysReads t A) : findsSolution (integerSum W n) (unif _) A ≤ (t + 3) ^ 3 / (2 * W + 1) := by
  obtain ⟨_, μ, f, reads, same⟩ := reads
  simp only [findsSolution, same, Law.pr_map]
  rw [← Law.pr_prod _ μ fun w => ∃ I ∈ f w.2 w.1, integerSum W n w.1 I = 0, Law.pr_prod']
  exact μ.ex_le_const fun coins => (reads coins).pr_solves_le

/-- **A solver for random lists is not sublinear.** -/
theorem HasSolver.one_le {ϑ p : ℝ} (h : HasSolver cost randomThreeSum ϑ fun _ => p) (pos : 0 < p) : 1 ≤ ϑ := by
  obtain ⟨A, cheap, solves⟩ := h
  obtain ⟨δ, positive, small, le⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ p :=
    ⟨min 1 p, lt_min one_pos pos, min_le_left .., min_le_right ..⟩
  refine one_le_of_linear positive ?_
  filter_upwards [cheap.reads, solves, eventually_gt_atTop 0] with n reads solves nonempty
  generalize ⌊(n : ℝ) ^ ϑ⌋₊ = t at reads
  rcases reads with wires | reads
  · have : (n : ℝ) ≤ t := Nat.cast_le.2 ((le_length_list (pow_pos nonempty 3)).trans wires)
    linarith [mul_le_of_le_one_left n.cast_nonneg small]
  have : NeZero n := ⟨nonempty.ne'⟩
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  calc (δ * n) ^ 3 = δ ^ 3 * (n ^ 3 : ℕ) := by rw [mul_pow, Nat.cast_pow]
    _ ≤ p * (2 * (n ^ 3 : ℕ) + 1) :=
      mul_le_mul ((pow_le_of_le_one positive.le small three_ne_zero).trans le)
        (by linarith [(n ^ 3).cast_nonneg (α := ℝ)]) (Nat.cast_nonneg _) pos.le
    _ ≤ (t + 3) ^ 3 := (le_div_iff₀ (by positivity)).1 (solves.trans (reads _ _ _ entrywise_list).findsSolution_le)

/-! ## The worst case

A list of ones has no solution, but it gets one if any entry is changed to `-2`. -/

/-- A change of one entry goes unnoticed unless that entry is read. -/
theorem Reads.card_noticed_le {Ω : Type} {f : (Fin n → Ω) → Bool} (reads : Reads t f) (h : Fin n → Ω) (x : Ω) :
    #{u | f (update h u x) ≠ f h} ≤ t := by
  obtain ⟨next, -, settles⟩ := reads
  refine (card_le_card (t := (range t).image (next · h)) fun u noticed => ?_).trans
    (card_image_le.trans_eq (card_range t))
  refine by_contra fun unread => (mem_filter.1 noticed).2 (settles _ _ fun i lt => ?_)
  exact update_of_ne (fun eq => unread (mem_image.2 ⟨i, mem_range.2 lt, eq⟩)) ..

/-- If changing any one entry changes the answer, then a third of the entries have to be read. -/
theorem AlwaysReads.length_le {Ω : Type} {A : (Fin n → Ω) → Law Bool} (reads : AlwaysReads t A) (h : Fin n → Ω) (x : Ω)
    (no : 2 / 3 ≤ (A h).pr (· = false)) (yes : ∀ u, 2 / 3 ≤ (A (update h u x)).pr (· = true)) : (n : ℝ) ≤ 3 * t := by
  obtain ⟨_, μ, f, reads, same⟩ := reads
  simp only [same, Law.pr_map] at no yes
  have often (u : Fin n) : 1 / 3 ≤ μ.pr fun coins => f coins (update h u x) ≠ f coins h :=
    calc _ ≤ μ.pr fun coins => f coins (update h u x) = true ∧ f coins h = false := by
          linarith [yes u, μ.le_pr_and (f · (update h u x) = true) (f · h = false)]
      _ ≤ _ := μ.pr_mono fun _ ⟨after, before⟩ => by simp [after, before]
  have total := sum_le_sum (s := univ) fun u _ => often u
  rw [← μ.ex_card_filter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  linarith [total.trans (μ.ex_le_const (c := t) fun coins => Nat.cast_le.2 ((reads coins).card_noticed_le h x))]

/-- The lower bound for any problem whose instance `x N v` asks about the list `v`, whether or not the three entries of
a solution have to be at different positions. -/
private theorem Solvable.one_le_of_lists {X : ℕ → Type} [∀ N, Written (X N)] [∀ N, Nonempty (X N)]
    {yes : ∀ N, X N → Prop} {τ : ℝ} (h : Solvable cost (fun N => decision (yes N)) τ)
    (x : ∀ N, (Fin N → Bounded (N ^ 1)) → X N) (entrywise : ∀ N [NeZero N], Entrywise (x N))
    (long : ∀ N, Written.length (Fin N → Bounded (N ^ 1)) ≤ Written.length (X N))
    (complete : ∀ N v I, integerSum (N ^ 1) N v I = 0 → yes N (x N v))
    (sound : ∀ N v, yes N (x N v) → ∃ i j k, (v i + v j + v k : ℤ) = 0) : 1 ≤ τ := by
  obtain ⟨A, cheap, solves⟩ := h
  refine one_le_of_linear (c := 1 / 3) (by norm_num) ?_
  filter_upwards [cheap.reads, solves, eventually_ge_atTop 3] with N reads solves three
  generalize ⌊(N : ℝ) ^ τ⌋₊ = t at reads
  rcases reads with wires | reads
  · have : (N : ℝ) ≤ t := Nat.cast_le.2 ((le_length_list (by rw [pow_one]; omega)).trans ((long N).trans wires))
    linarith [N.cast_nonneg (α := ℝ)]
  have : NeZero N := ⟨by omega⟩
  let ones (_ : Fin N) : Bounded (N ^ 1) := ⟨1, by rw [abs_le, pow_one]; omega⟩
  let minusTwo : Bounded (N ^ 1) := ⟨-2, by rw [abs_le, pow_one]; omega⟩
  have before : ¬ yes N (x N ones) := fun holds => by simpa [ones] using sound N _ holds
  have after (u : Fin N) : yes N (x N (update ones u minusTwo)) := by
    obtain ⟨j, k, distinct⟩ : ∃ j k, u ≠ j ∧ u ≠ k ∧ j ≠ k :=
      ⟨⟨if u.val = 0 then 2 else 0, by grind⟩, ⟨if u.val = 1 then 2 else 1, by grind⟩,
        by simp only [ne_eq, Fin.ext_iff]; grind⟩
    obtain ⟨I, sum⟩ := exists_triple (fun i => (update ones u minusTwo i : ℤ)) distinct
    exact complete N _ I (sum.trans (by simp [ones, minusTwo, distinct.1.symm, distinct.2.1.symm]))
  replace solves := le_success_worstCase.1 solves
  have := (reads _ _ _ (entrywise N)).length_le ones minusTwo
    ((solves _).trans (Law.pr_mono _ fun _ correct => Bool.eq_false_iff.2 (mt correct.1 before)))
    fun u => (solves _).trans (Law.pr_mono _ fun _ correct => correct.2 (after u))
  linarith

/-- **Neither is an algorithm for the worst case.** For three lists, we take the same list three times. -/
theorem Solvable.one_le {Q : ℕ → ℕ → Problem} {τ : ℝ} (h : Solvable cost (Q 1) τ)
    (problem : Q ∈ [threeSum, threeListSum]) : 1 ≤ τ := by
  have entries (N : ℕ) (v : Fin N → Bounded (N ^ 1)) (I : Triple N) (zero : integerSum (N ^ 1) N v I = 0) :
      ∃ i j k, (v i + v j + v k : ℤ) = 0 := ⟨_, _, _, (tripleSum_eq _ I).symm.trans zero⟩
  obtain rfl | rfl : Q = threeSum ∨ Q = threeListSum := by simpa using problem
  · exact h.one_le_of_lists (fun _ v => v) (fun _ _ => entrywise_list) (fun _ => le_rfl)
      (fun _ _ I zero => ⟨I, zero⟩) fun N v ⟨I, zero⟩ => entries N v I zero
  · exact h.one_le_of_lists (fun _ v _ => v) (fun _ _ => .array fun _ => entrywise_list)
      (fun _ => Nat.le_mul_of_pos_left _ three_pos) entries fun _ _ yes => yes

end AverageThreeSum
