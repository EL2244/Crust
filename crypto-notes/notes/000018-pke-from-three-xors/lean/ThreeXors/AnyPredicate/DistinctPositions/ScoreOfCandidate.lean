import ThreeXors.AnyPredicate.DistinctPositions.ConditioningOnDistinctness
import ThreeXors.AnyPredicate.DistinctPositions.SearchAndDecision
import ThreeXors.AnyPredicate.ToParities.ScoreOfCandidate
import ThreeXors.AnyPredicate.ToParities.WrongCandidatesDiffer

/-! # The score of a candidate, with distinct positions

This file repeats the analysis of the score in `AnyPredicate/ToParities` for tuples with any distribution
(`CountsAgainstVia`). If the key has many zeros and many ones, then a wrong candidate changes the predicate's mean on a
noticeable fraction of the tuples of distinct positions (`wrong_candidate_changes_mean_distinct`). With enough samples
it then rarely scores as well as the key (`key_beats_candidate_via`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

variable {u k : ℕ} {T : Type} [Finite T] [Nonempty T]

/-- The bound of `le_pr_all_positions_mem` for distinct positions. Repetitions are independent of position number i, so
they cost only 2^-u times the birthday bound. -/
theorem le_pr_all_distinct_positions_mem [Nonempty (DistinctTuple u k)] (E : Fin k → V u → Prop) (i : Fin k) (δ : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (h : ∀ l, δ ≤ (unif (V u)).pr (E l) ∨ (l = i ∧ ∃ v, E l v)) :
    1 / 2 ^ u * (δ ^ k - k ^ 2 / 2 ^ u) ≤ (unif (DistinctTuple u k)).pr fun a => ∀ l, E l (a.1 l) := by
  -- Fix position number i to one element v of its set, and take the bound for independent positions.
  obtain ⟨v, hv⟩ : ∃ v, E i v := (h i).elim (fun g => by
    by_contra n
    have : (unif (V u)).pr (E i) ≤ 0 := by
      rw [Law.pr_eq]; exact Law.ex_le_const _ fun v => by rw [ite_eq_right fun q => n ⟨v, q⟩]
    linarith) fun g => g.2
  have a := le_pr_all_positions_mem (fun l w => E l w ∧ (l = i → w = v)) i δ δ0.le δ1 fun l => by
    by_cases q : l = i
    · exact .inr ⟨q, v, q ▸ hv, fun _ => rfl⟩
    · exact .inl (((h l).resolve_right fun g => q g.1).trans (Law.pr_mono _ fun w g => ⟨g, fun e => absurd e q⟩))
  -- Subtract the tuples that have v in that position and a repetition.
  have b := position_independent_of_shift_invariant (fun a : Fin k → V u => ¬Function.Injective a)
    (fun a c => not_congr (injective_shifted_tuple_iff a c)) i v
  have c := pr_and_le_pr_subtype (fun a : Hyperedge u k => Function.Injective a) fun a => ∀ l, E l (a l)
  have d := (Law.pr_mono (unif (Hyperedge u k)) (E := fun a => ∀ l, E l (a l) ∧ (l = i → a l = v))
    (E' := fun a => (Function.Injective a ∧ ∀ l, E l (a l)) ∨ (a i = v ∧ ¬Function.Injective a)) fun a g =>
      (Classical.em (Function.Injective a)).imp (fun q => ⟨q, fun l => (g l).1⟩) fun q => ⟨(g i).2 rfl, q⟩).trans
        (Law.pr_or_le _ _ _)
  have e := mul_le_mul_of_nonneg_left (pr_repeated_position_le (u := u) (k := k))
    (show (0 : ℝ) ≤ 1 / 2 ^ u by positivity)
  have a' := a.trans (d.trans (add_le_add c (b.le.trans e)))
  rw [mul_sub]
  linarith

/-- For large u, the birthday bound is at most half of 2^-e. -/
theorem birthday_bound_le_half {e : ℕ} (hu : e + 2 * k + 1 ≤ u) : (k : ℝ) ^ 2 / 2 ^ u ≤ 1 / 2 ^ e / 2 := by
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have a : k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have b : k ^ 2 * (2 ^ e * 2) ≤ 2 ^ u :=
    (Nat.mul_le_mul_right _ a).trans (le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right (by decide) hu))
  exact_mod_cast b

/-- So distinctness costs only a factor 2 in `le_pr_all_distinct_positions_mem`. -/
theorem birthday_loss_le_half {j : ℕ} (hu : (j + 3) * k + 1 ≤ u) :
    (1 : ℝ) / 2 ^ (u + (j + 1) * k + 1) ≤ 1 / 2 ^ u * ((1 / 2 ^ (j + 1)) ^ k - k ^ 2 / 2 ^ u) := by
  have a := birthday_bound_le_half (u := u) (k := k) (e := (j + 1) * k) (le_trans (le_of_eq (by ring)) hu)
  rw [one_div_pow, ← pow_mul]
  generalize (j + 1) * k = e at a
  have b : (1 : ℝ) / 2 ^ (u + e + 1) = 1 / 2 ^ u * (1 / 2 ^ e / 2) := by
    rw [pow_succ, pow_add]; field_simp
  rw [b]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A wrong candidate predicts a different mean on a noticeable fraction of the tuples of distinct positions. The proof
is that of `wrong_candidate_changes_mean`. -/
theorem wrong_candidate_changes_mean_distinct [Nonempty (DistinctTuple u k)] (P : V k → T → F2) (h : Reads P) (j : ℕ)
    (hu : (j + 3) * k + 1 ≤ u) (x x' : Key u) (hb : ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b)
    (nf : ¬Found P x' x) :
    1 / 2 ^ (u + (j + 1) * k + 1) ≤
      (unif (DistinctTuple u k)).pr fun a => mean P (fun l => x (a.1 l)) ≠ mean P fun l => x' (a.1 l) := by
  -- Input number i matters when the others are w.
  obtain ⟨i, w, hw⟩ := exists_flip_changes_mean P h
  -- Where x is c, the candidate often takes some value α c.
  have heavy (c : F2) : ∃ d, 1 / 2 ^ (j + 1) ≤ (unif (V u)).pr fun v => x v = c ∧ x' v = d := by
    by_contra n
    have n0 := not_le.1 fun q => n ⟨0, q⟩
    have n1 := not_le.1 fun q => n ⟨1, q⟩
    have o := Law.pr_or_le (unif (V u)) (fun v => x v = c ∧ x' v = 0) fun v => x v = c ∧ x' v = 1
    have m := (hb c).trans
      ((Law.pr_mono _ fun v q => (F2.eq_zero_or_one (x' v)).imp (fun r => ⟨q, r⟩) fun r => ⟨q, r⟩).trans o)
    have e : (1 : ℝ) / 2 ^ j = 2 * (1 / 2 ^ (j + 1)) := by
      rw [pow_succ]; field_simp
    linarith
  choose α hα using heavy
  -- If the means rarely differ, then they agree on every pair of inputs that x and x' produce often.
  by_contra small
  have key (z z' : V k) (g : ∀ l, z' l = α (z l) ∨ (l = i ∧ ∃ v, x v = z l ∧ x' v = z' l)) : mean P z = mean P z' := by
    by_contra d
    have a := le_pr_all_distinct_positions_mem (fun l v => x v = z l ∧ x' v = z' l) i (1 / 2 ^ (j + 1)) (by positivity)
      (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      fun l => (g l).imp (fun q => by rw [q]; exact hα _) id
    refine small (le_trans ?_ (a.trans (Law.pr_mono _ fun r q => ?_)))
    · exact birthday_loss_le_half hu
    · rw [show (fun l => x (r.1 l)) = z from funext fun l => (q l).1,
        show (fun l => x' (r.1 l)) = z' from funext fun l => (q l).2]
      exact d
  -- So α preserves the mean. Hence it is not constant, and it adds the bit α 0.
  have h1 (z : V k) : mean P z = mean P fun l => α (z l) := key z _ fun l => .inl rfl
  have ne : α 0 ≠ α 1 := fun q => hw (by
    have cst (c : F2) : α c = α 0 := by
      rcases F2.eq_zero_or_one c with rfl | rfl
      exacts [rfl, q.symm]
    exact (h1 _).trans ((congrArg (mean P) (funext fun l => (cst _).trans (cst _).symm)).trans (h1 _).symm))
  have sh (c : F2) : α c = c + α 0 := by
    rcases F2.eq_zero_or_one c with rfl | rfl
    · rw [zero_add]
    · exact (show ∀ a b : F2, a ≠ b → b = 1 + a by decide) _ _ ne
  -- Since x' is wrong, it differs from α ∘ x at some position v.
  have ex : ∃ v, x' v ≠ x v + α 0 := by
    by_contra n
    have all (v : V u) : x' v = x v + α 0 := by
      by_contra d
      exact n ⟨v, d⟩
    rcases F2.eq_zero_or_one (α 0) with q | q
    · exact nf (.inl (funext fun v => by rw [all, q, add_zero]))
    · refine nf (.inr
        ⟨fun z => ((h1 z).trans (congrArg (mean P) (funext fun l => ?_))).symm, funext fun v => by rw [all, q]⟩)
      rw [sh, q]
  -- With v at input i, it follows that this input does not matter after all.
  obtain ⟨v, hv⟩ := ex
  have k2 := (key (fun a => if a = i then x v else w a) (fun l => α (if l = i then x v + 1 else w l)) fun l => by
    by_cases q : l = i
    · refine .inr ⟨q, v, ?_, ?_⟩
      · rw [ite_eq_left q]
      · rw [ite_eq_left q, sh]
        exact (show ∀ a b c : F2, a ≠ b + c → a = b + 1 + c by decide) _ _ _ hv
    · refine .inl ?_
      rw [ite_eq_right q, ite_eq_right q]).trans (h1 fun l => if l = i then x v + 1 else w l).symm
  rcases F2.eq_zero_or_one (x v) with q | q
  · rw [q, zero_add] at k2; exact hw k2
  · rw [q, show (1 : F2) + 1 = 0 by decide] at k2; exact hw k2.symm

variable {R : Type} [Finite R] [Nonempty R] (ρ : R → Hyperedge u k)

/-- A sample made with the key x counts against the candidate x'. Its tuple is the value of ρ at an element of R. -/
def CountsAgainstVia (P : V k → T → F2) (x x' : Key u) (o : (R × T) × T × T) : Prop :=
  CountsAgainst P x x' ((ρ o.1.1, o.1.2), o.2)

/-- A sample counts against x' with a probability that is the variance of the output plus the squared error of the mean
that x' predicts, averaged over the tuples. -/
theorem pr_countsAgainstVia (P : V k → T → F2) (x x' : Key u) :
    (unif ((R × T) × T × T)).pr (CountsAgainstVia ρ P x x') =
    (unif R).ex fun a => 1 / 4 - (meanAt P x (ρ a) - 1 / 2) ^ 2 + (meanAt P x (ρ a) - meanAt P x' (ρ a)) ^ 2 := by
  rw [pr_unif_prod, ex_unif_pair]
  refine congrArg _ (funext fun a => ?_)
  have e (t : T) : ((unif (T × T)).pr fun θ => CountsAgainstVia ρ P x x' ((a, t), θ)) =
      meanAt P x' (ρ a) ^ 2 + (1 - 2 * meanAt P x' (ρ a)) * if P (fun l => x (ρ a l)) t = 1 then 1 else 0 :=
    pt_sc P (fun l => x' (ρ a l)) (P (fun l => x (ρ a l)) t)
  rw [funext e, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  show _ + _ * meanAt P x (ρ a) = _
  ring

/-- A sample with a uniform output counts against every candidate with probability at least 1/4. -/
theorem uniform_output_counts_against_via (P : V k → T → F2) (x : Key u) :
    1 / 4 ≤ (unif ((R × F2) × T × T)).pr fun o => ptSc P (meanAt P x (ρ o.1.1)) o.1.2 o.2 := by
  rw [pr_unif_prod, ex_unif_pair]
  refine Law.const_le_ex _ fun a => ?_
  have e (y : F2) : ((unif (T × T)).pr fun θ => ptSc P (meanAt P x (ρ ((a, y), θ).1.1)) ((a, y), θ).1.2 ((a, y), θ).2) =
      meanAt P x (ρ a) ^ 2 + (1 - 2 * meanAt P x (ρ a)) * if y = 1 then 1 else 0 := pt_sc P (fun l => x (ρ a l)) y
  rw [funext e, ex_unif_F2, ite_eq_right (by decide), ite_eq_left rfl]
  have := sq_nonneg (meanAt P x (ρ a) - 1 / 2)
  have e2 : (meanAt P x (ρ a) - 1 / 2) ^ 2 = meanAt P x (ρ a) ^ 2 - meanAt P x (ρ a) + 1 / 4 := by ring
  linarith

/-- If x and x' predict different means on a fraction 1/Q of the tuples, then on 4 |T|⁴ Q B samples the key x has the
lower score, except with probability 2^-B. -/
theorem key_beats_candidate_via (P : V k → T → F2) (x x' : Key u) (n B : ℕ) (Q : ℝ) (Q0 : 0 < Q)
    (hp : 1 / Q ≤ (unif R).pr fun a => meanAt P x (ρ a) ≠ meanAt P x' (ρ a))
    (hn : 4 * (Nat.card T : ℝ) ^ 4 * Q * B ≤ n) :
    ((unif (Fin n → (R × T) × T × T)).pr fun ω =>
      ptNum (fun r => CountsAgainstVia ρ P x x' (ω r)) ≤ ptNum fun r => CountsAgainstVia ρ P x x (ω r)) ≤
      1 / 2 ^ B := by
  have c0 : (0 : ℝ) < Nat.card T := Nat.cast_pos.2 Nat.card_pos
  refine pt_tail n B _ _ (1 / (Nat.card T : ℝ) ^ 2 / 2) ((unif R).pr fun a => meanAt P x (ρ a) ≠ meanAt P x' (ρ a))
    (by positivity) ?_ ?_ ?_
  -- A sample can count against only one of the two if their means differ.
  · rw [← pr_unif_fst (Ω := R) (Ξ := T), ← pr_unif_fst (Ω := R × T) (Ξ := T × T)]
    refine Law.pr_mono _ fun o ho e => ho.2 ?_
    have : ptSc P (meanAt P x' (ρ o.1.1)) (P (fun l => x (ρ o.1.1 l)) o.1.2) o.2 := ho.1
    show ptSc P (meanAt P x (ρ o.1.1)) (P (fun l => x (ρ o.1.1 l)) o.1.2) o.2
    rw [e]; exact this
  -- Where the means differ, it is more likely by 1/|T|² to count against x'.
  · rw [pr_countsAgainstVia, pr_countsAgainstVia, ← Law.ex_sub, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun a => ?_
    have z : (meanAt P x (ρ a) - meanAt P x (ρ a)) ^ 2 = 0 := by ring
    split_ifs with h
    · have : 1 / (Nat.card T : ℝ) ^ 2 ≤ (meanAt P x (ρ a) - meanAt P x' (ρ a)) ^ 2 := pt_gap P h
      linarith
    · have := sq_nonneg (meanAt P x (ρ a) - meanAt P x' (ρ a))
      linarith
  -- There are enough samples for the Chernoff bound.
  · have e : (B : ℝ) = (4 * (Nat.card T : ℝ) ^ 4 * Q * B) * ((1 / (Nat.card T : ℝ) ^ 2 / 2) ^ 2 * (1 / Q)) := by
      field_simp
      ring
    refine e.trans_le (mul_le_mul hn (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity))

end DistinctPositions
