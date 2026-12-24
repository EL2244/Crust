import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByPositions

/-! # Wrong candidates predict wrong means

Suppose that the mean of the predicate depends on its input and that the key takes both values often. Then a wrong
candidate changes the mean on a noticeable fraction of samples (`wrong_candidate_changes_mean`). The complement of the
key counts as right if complementing all inputs preserves the mean.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

variable {u k : ℕ} {T : Type} [Finite T] [Nonempty T]

/-- If the mean is not constant, then somewhere a change of one input changes it. -/
theorem exists_flip_changes_mean (P : V k → T → F2) (h : Reads P) :
    ∃ (i : Fin k) (w : V k), mean P (fun a => if a = i then 0 else w a) ≠ mean P fun a => if a = i then 1 else w a := by
  by_contra c
  have c' (i : Fin k) (w : V k) :
      mean P (fun a => if a = i then 0 else w a) = mean P fun a => if a = i then 1 else w a := by
    by_contra d
    exact c ⟨i, w, d⟩
  have s := AnyPredicate.constant_of_no_argument_matters (fun w => if mean P w = mean P 0 then (0 : F2) else 1)
    fun i w => congrArg (fun m : ℝ => if m = mean P 0 then (0 : F2) else 1) (c' i w)
  have all (w : V k) : mean P w = mean P 0 := by
    by_contra d
    have := s w
    rw [ite_eq_right d, ite_eq_left rfl] at this
    exact absurd this (by decide)
  obtain ⟨z, z', hz⟩ := h
  exact hz ((all z).trans (all z').symm)

/-- Let each set E l of positions have density δ, except that set number i need only be nonempty. Then a uniform tuple
has each position in its set with probability at least 2^-u δ^k. -/
theorem le_pr_all_positions_mem (E : Fin k → V u → Prop) (i : Fin k) (δ : ℝ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (h : ∀ l, δ ≤ (unif (V u)).pr (E l) ∨ (l = i ∧ ∃ v, E l v)) :
    1 / 2 ^ u * δ ^ k ≤ (unif (Hyperedge u k)).pr fun a => ∀ l, E l (a l) := by
  -- The positions are independent, and each lies in its set with probability at least δ, or 2^-u δ for number i.
  have e := ex_unif_prod (ι := Fin k) (Ω := fun _ => V u) fun l v => if E l v then (1 : ℝ) else 0
  have w0 : (0 : ℝ) ≤ 1 / 2 ^ u := by positivity
  have w1 : (1 : ℝ) / 2 ^ u ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have lo : ∏ l : Fin k, ((if l = i then (1 : ℝ) / 2 ^ u else 1) * δ) ≤
      ∏ l : Fin k, (unif (V u)).ex fun v => if E l v then (1 : ℝ) else 0 := by
    refine prod_le_prod₀ (fun l _ => mul_nonneg (by split_ifs; exacts [w0, zero_le_one]) δ0) fun l _ => ?_
    rw [← Law.pr_eq]
    rcases h l with g | ⟨g, v, hv⟩
    · refine le_trans (mul_le_of_le_one_left δ0 ?_) g
      split_ifs; exacts [w1, le_rfl]
    · rw [ite_eq_left g]
      have a := pr_unif_eq v
      have cu : Fintype.card (V u) = 2 ^ u := by simp
      rw [cu] at a
      push_cast at a
      refine (mul_le_of_le_one_right w0 δ1).trans (a.ge.trans (Law.pr_mono _ fun v' q => ?_))
      rw [q]; exact hv
  -- Multiply these probabilities.
  rw [prod_mul_distrib, prod_ite_eq' univ i fun _ => (1 : ℝ) / 2 ^ u, ite_eq_left (mem_univ i), Fin.prod_const, ← e] at lo
  refine lo.trans ?_
  rw [Law.pr_eq]
  refine Law.ex_mono _ fun a => ?_
  rw [prod_boole]
  by_cases q : ∀ l, E l (a l)
  · rw [ite_eq_left q, ite_eq_left fun l _ => q l]
  · rw [ite_eq_right q, ite_eq_right fun c => q fun l => c l (mem_univ l)]

/-- A wrong candidate x' predicts a different mean on a noticeable fraction of the tuples.

Suppose not, and let α c be a value that x' often takes where x is c. Then applying α to all inputs preserves the mean,
so α is the identity or the complement. Since x' is wrong, it differs from α ∘ x at some position, and that position
changes the mean when it feeds an input that matters. -/
theorem wrong_candidate_changes_mean (P : V k → T → F2) (h : Reads P) (j : ℕ) (x x' : Key u)
    (hb : ∀ b, 1 / 2 ^ j ≤ (unif (V u)).pr fun v => x v = b) (nf : ¬Found P x' x) :
    1 / 2 ^ (u + (j + 1) * k) ≤
      (unif (Hyperedge u k)).pr fun a => mean P (fun l => x (a l)) ≠ mean P fun l => x' (a l) := by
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
    have a := le_pr_all_positions_mem (fun l v => x v = z l ∧ x' v = z' l) i (1 / 2 ^ (j + 1)) (by positivity)
      (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      fun l => (g l).imp (fun q => by rw [q]; exact hα _) id
    refine small (le_trans (le_of_eq ?_) (a.trans (Law.pr_mono _ fun r q => ?_)))
    · rw [one_div_pow, ← pow_mul, pow_add]; field_simp
    · rw [show (fun l => x (r l)) = z from funext fun l => (q l).1,
        show (fun l => x' (r l)) = z' from funext fun l => (q l).2]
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

end NoisyPredicate
