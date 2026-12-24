import Foundations.Prob.Uniform
import Foundations.Extra

/-! # The span of random points

Two forms of Lemma 13.7. Give each point a vector in a space of dimension at most d. Except with probability 2^-n, the
vectors of 2D(d + n) uniform points span those of all but a fraction 1/D of the points (`random_list_spans`). If
the vectors depend on a random seed, some list of Dd points achieves this fraction on average
(`exists_spanning_list_mean`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {Ω V : Type} [Fintype Ω] [Nonempty Ω] [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]

omit [Fintype Ω] [Nonempty Ω] [Module.Finite F2 V] in
/-- The vector of the first point of a list can be moved into the space `L`. -/
private theorem sup_span_cons (f : Ω → V) {m : ℕ} (L : Submodule F2 V) (a : Ω) (J : Fin m → Ω) :
    L ⊔ Submodule.span F2 (Set.range fun j => f (Fin.cons (α := fun _ => Ω) a J j)) =
      (L ⊔ Submodule.span F2 {f a}) ⊔ Submodule.span F2 (Set.range fun j => f (J j)) := by
  rw [sup_assoc, ← Submodule.span_union, Set.singleton_union, ← Fin.range_cons]
  exact congrArg (fun g => L ⊔ Submodule.span F2 (Set.range g)) (Fin.comp_cons f a J)

private theorem finrank_lt_sup {L : Submodule F2 V} {v : V} (hv : v ∉ L) :
    Module.finrank F2 L < Module.finrank F2 ↥(L ⊔ Submodule.span F2 {v}) :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e =>
    hv (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

/-- Bounds the probability that `L` and the vectors of `m` uniform points miss more than a fraction `δ` of the points.
As long as they miss that many, each new point halves 2^codimension with probability above `δ`. -/
private theorem pr_span_misses_le_potential (f : Ω → V) {δ : ℝ} (h1 : δ ≤ 1) (m : ℕ) (L : Submodule F2 V) :
    ((unif (Fin m → Ω)).pr fun J =>
      δ < (unif Ω).pr fun x => f x ∉ L ⊔ Submodule.span F2 (Set.range fun j => f (J j))) ≤
      2 ^ (Module.finrank F2 V - Module.finrank F2 L) * (1 - δ / 2) ^ m := by
  classical
  induction m generalizing L with
  | zero => exact (Law.pr_le_one ..).trans (by simpa using one_le_pow₀ one_le_two)
  | succ m ih =>
    have base : 0 ≤ 1 - δ / 2 := by linarith
    by_cases small : δ < (unif Ω).pr fun x => f x ∉ L
    -- If `L` misses more than a fraction δ, then the first point often enlarges it, which halves the bound.
    · set c := (2 : ℝ) ^ (Module.finrank F2 V - Module.finrank F2 L) * (1 - δ / 2) ^ m with hc
      have step (a : Ω) : 2 ^ (Module.finrank F2 V - Module.finrank F2 ↥(L ⊔ Submodule.span F2 {f a})) *
          (1 - δ / 2) ^ m ≤ c - c / 2 * if f a ∉ L then 1 else 0 := by
        by_cases ha : f a ∈ L
        · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ha)]
          simp [ha, hc]
        · have lt := finrank_lt_sup ha
          have le := Submodule.finrank_le (L ⊔ Submodule.span F2 {f a})
          have : (2 : ℝ) ^ (Module.finrank F2 V - Module.finrank F2 ↥(L ⊔ Submodule.span F2 {f a}) + 1) ≤
              2 ^ (Module.finrank F2 V - Module.finrank F2 L) := pow_le_pow_right₀ one_le_two (by omega)
          rw [pow_succ] at this
          simp only [ha, not_false_eq_true, ite_true, hc]
          nlinarith [pow_nonneg base m]
      -- Average over the first point.
      rw [← law_id, law_finCons, Law.pr_bind]
      refine (Law.ex_mono _ fun a => le_trans ?_ (step a)).trans ?_
      · simpa only [pr_law, sup_span_cons] using ih _
      · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, pow_succ, ← mul_assoc, ← hc]
        have : 0 ≤ c := by positivity
        nlinarith
    -- Otherwise no larger space misses that many, and the probability is 0.
    · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      have none (J : Fin (m + 1) → Ω) :
          ¬δ < (unif Ω).pr fun x => f x ∉ L ⊔ Submodule.span F2 (Set.range fun j => f (J j)) := fun h =>
        small (h.trans_le (Law.pr_mono _ fun x hx hL => hx (Submodule.mem_sup_left hL)))
      simp only [none]
      simp [Law.pr]

/-- Except with probability 2^-n, the vectors of a long enough uniform list span those of all but a fraction `1 / D` of
the points. -/
theorem random_list_spans (f : Ω → V) {D d n M : ℕ} (hD : 0 < D) (hd : Module.finrank F2 V ≤ d)
    (hM : 2 * D * (d + n) ≤ M) : ((unif (Fin M → Ω)).pr fun J =>
      1 / D < (unif Ω).pr fun x => f x ∉ Submodule.span F2 (Set.range fun j => f (J j))) ≤ 1 / 2 ^ n := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 : (1 : ℝ) / D ≤ 1 := (div_le_one (by linarith)).2 hD'
  have base : (0 : ℝ) ≤ 1 - 1 / D / 2 := by linarith
  -- Every 2D points halve the bound of the previous lemma, which starts at 2^d.
  have half : (1 - 1 / (D : ℝ) / 2) ^ (2 * D) ≤ 1 / 2 := by
    have := Real.one_sub_div_pow_le_exp_neg (n := 2 * D) (t := 1) (by push_cast; linarith)
    rw [show (1 : ℝ) / D / 2 = 1 / (2 * D : ℕ) by push_cast; rw [div_div, mul_comm]]
    exact this.trans (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
  have := pr_span_misses_le_potential f h1 M ⊥
  simp only [bot_sup_eq] at this
  refine (this.trans (mul_le_mul (b := 2 ^ d) (d := (1 / 2) ^ (d + n))
    (pow_le_pow_right₀ one_le_two ((Nat.sub_le ..).trans hd)) ?_ (by positivity) (by positivity))).trans_eq ?_
  · refine (pow_le_pow_of_le_one base (sub_le_self _ (by positivity)) hM).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) half _
  · rw [pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul, one_div_pow]

/-- On average, `L` and the vectors of `m` uniform points miss at most a fraction codim(L)/m of the points. Each point
of the list falls outside the current span at least as often as a point falls outside the final one, and each such miss
enlarges the span. -/
private theorem mul_mean_miss_le_codim (f : Ω → V) (m : ℕ) (L : Submodule F2 V) :
    (m * (unif (Fin m → Ω)).ex fun J =>
      (unif Ω).pr fun x => f x ∉ L ⊔ Submodule.span F2 (Set.range fun j => f (J j))) ≤
      (Module.finrank F2 V : ℝ) - Module.finrank F2 L := by
  classical
  induction m generalizing L with
  | zero => simpa using Submodule.finrank_le L
  | succ m ih =>
    -- A first point outside `L` lowers the codimension.
    have step (a : Ω) : (Module.finrank F2 V : ℝ) - Module.finrank F2 ↥(L ⊔ Submodule.span F2 {f a}) ≤
        Module.finrank F2 V - Module.finrank F2 L - if f a ∉ L then 1 else 0 := by
      by_cases ha : f a ∈ L
      · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ha)]
        simp [ha]
      · have : (Module.finrank F2 L : ℝ) + 1 ≤ Module.finrank F2 ↥(L ⊔ Submodule.span F2 {f a}) := by
          exact_mod_cast finrank_lt_sup ha
        simp only [ha, not_false_eq_true, ite_true]
        linarith
    -- The final span misses no more points than `L` does.
    have last := (unif (Fin (m + 1) → Ω)).ex_le_const fun J => (unif Ω).pr_mono
      (E := fun x => f x ∉ L ⊔ Submodule.span F2 (Set.range fun j => f (J j))) (E' := fun x => f x ∉ L)
      fun x hx hL => hx (Submodule.mem_sup_left hL)
    -- Apply the induction hypothesis after the first point, and average over that point.
    have first := (unif Ω).ex_mono fun a => (ih _).trans (step a)
    rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq, Law.ex_const_mul] at first
    have split : ((unif (Fin (m + 1) → Ω)).ex fun J =>
        (unif Ω).pr fun x => f x ∉ L ⊔ Submodule.span F2 (Set.range fun j => f (J j))) =
        (unif Ω).ex fun a => (unif (Fin m → Ω)).ex fun J => (unif Ω).pr fun x =>
          f x ∉ (L ⊔ Submodule.span F2 {f a}) ⊔ Submodule.span F2 (Set.range fun j => f (J j)) := by
      simp only [← sup_span_cons]
      rw [← law_id, law_finCons]
      rfl
    rw [← split] at first
    push_cast
    linarith

/-- Some list of `D * d` points misses at most a fraction `1 / D` of the points, on average over the seed. -/
theorem exists_spanning_list_mean {K : Type} [Finite K] (μ : Law K) (f : K → Ω → V) {D d M : ℕ} (hD : 0 < D)
    (hd : Module.finrank F2 V ≤ d) (hM : D * d ≤ M) (pos : 0 < M) :
    ∃ J : Fin M → Ω,
      (μ.ex fun k => (unif Ω).pr fun x => f k x ∉ Submodule.span F2 (Set.range fun j => f k (J j))) ≤ 1 / D := by
  obtain ⟨J, hJ⟩ := (unif (Fin M → Ω)).exists_le_ex fun J =>
    μ.ex fun k => (unif Ω).pr fun x => f k x ∉ Submodule.span F2 (Set.range fun j => f k (J j))
  refine ⟨J, hJ.trans ((Law.ex_comm ..).trans_le (μ.ex_le_const fun k => ?_))⟩
  have := mul_mean_miss_le_codim (f k) M ⊥
  simp only [bot_sup_eq, finrank_bot, Nat.cast_zero, sub_zero] at this
  have hd' : (Module.finrank F2 V : ℝ) ≤ d := by exact_mod_cast hd
  have hM' : (D : ℝ) * d ≤ M := by exact_mod_cast hM
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ hD']
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < M by exact_mod_cast pos)
  nlinarith [mul_le_mul_of_nonneg_left (this.trans hd') hD'.le]

end Pke.Keys.W
