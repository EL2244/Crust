import Majority.Slack.Closure

/-!
# A gate with little slack (Section 10)

The measure Φ is at least the mean square of the sensitivity (`Slack/Measure`). Unlike that mean it is subadditive, and
the amount by which a gate falls short of the sum is its slack. Two local patterns, common edges and bad faces, add to
the slack every time they occur (`Slack/Faces`).

The class 𝒦 consists of a few simple functions of at most four parities (`Slack/Simple`). An AND gate that shows neither
pattern does not leave it (`Slack/Closure`). So if a restricted gate leaves 𝒦, it shows a pattern somewhere. Only eight
parities are involved, so it shows the pattern at a constant fraction of the points. In this way the slack bounds the
probability of leaving 𝒦.

We depart from the paper in small ways. Edges are treated as degenerate faces. A face with two common edges is counted
through μ², so "bad" means only the paper's second kind, whatever its edges. In the case analysis, Lemma 10.8(b) is used
directly, in place of fact (D) and the densities.
-/

namespace Majority
open Complexity Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f g : BoolFn ι} {p : ℝ}

/-- **Definition 10.5.** The slack of a gate: how much Φ it wastes. -/
noncomputable def slack (c : Bool) (f g : BoolFn ι) : ℝ := Φ f + Φ g - Φ (gate c f g)

namespace Slack

theorem ex_commonEdges : (unif (ι → Bool)).ex (commonEdges f g) = ∑ i, (unif (ι → Bool)).pr (Common f g i) := by
  unfold commonEdges; simp only [Law.ex_sum, Law.pr_eq]

theorem ex_badFaces : (unif (ι → Bool)).ex (badFaces f g) = (∑ i, ∑ j, (unif (ι → Bool)).pr (Bad f g i j)) / 2 := by
  unfold badFaces; simp only [Law.ex_div_const, Law.ex_sum, Law.pr_eq]

/-- If two simple functions show a pattern once, then they show it wherever their eight parities have the same
values. -/
theorem pattern_is_dense (hf : Simple f) (hg : Simple g) (h : ¬Clean f g) :
    1 ≤ 256 * ((unif (ι → Bool)).ex (commonEdges f g) + (unif (ι → Bool)).ex (badFaces f g)) := by
  obtain ⟨k, φ, hφ, π, hπ, ef⟩ := hf
  obtain ⟨m, ψ, hψ, σ, hσ, eg⟩ := hg
  rw [ex_commonEdges, ex_badFaces]
  set U := unif (ι → Bool)
  have dense (z) (E : (ι → Bool) → Prop) (hE : ∀ x, π x = π z → σ x = σ z → E x) : 1 ≤ 256 * U.pr E := by
    have eight : (2 : ℝ) ^ Fintype.card (Fin k ⊕ Fin m) ≤ 2 ^ 8 :=
      pow_le_pow_right₀ (by norm_num) (by have := arity_lt hφ; have := arity_lt hψ; simp; omega)
    have := fibre_is_dense (fun x => Sum.elim (π x) (σ x))
      (fun x y z => by simp only [hπ.map_add_add, hσ.map_add_add]; funext j; cases j <;> rfl) z
      fun x e => hE x (funext fun j => congrFun e (.inl j)) (funext fun j => congrFun e (.inr j))
    exact this.trans (mul_le_mul_of_nonneg_right (eight.trans (by norm_num)) (U.pr_nonneg E))
  have edges (i) (_ : i ∈ univ) : 0 ≤ U.pr (Common f g i) := U.pr_nonneg _
  have faces (i j) (_ : j ∈ univ) : 0 ≤ U.pr (Bad f g i j) := U.pr_nonneg _
  have rows (i) (_ : i ∈ (univ : Finset ι)) := sum_nonneg (faces i)
  refine by_contra fun rare => h ⟨fun i z common => rare ?_, fun i j z bad => rare ?_⟩
  · have := dense z (Common f g i) fun x e e' => by
      simpa only [Common, ef, eg, e, e', hπ.congr_flipAt e, hσ.congr_flipAt e'] using common
    linarith [single_le_sum edges (mem_univ i), sum_nonneg rows]
  · have := dense z (Bad f g i j) fun x e e' => by
      simpa only [Bad, Peak, ef, eg, e, e', hπ.congr_flipAt e, hσ.congr_flipAt e', hπ.congr_flipAt (hπ.congr_flipAt e i),
        hσ.congr_flipAt (hσ.congr_flipAt e' i)] using bad
    linarith [add_le_sum rows (mem_univ i) (mem_univ j) bad.ne, single_le_sum (faces i) (mem_univ j),
      single_le_sum (faces j) (mem_univ i), U.pr_mono fun x (h : Bad f g i j x) => h.swap, sum_nonneg edges]

/-- An AND gate without slack shows neither pattern. -/
theorem clean_of_slack_eq_zero (hf : Simple f) (hg : Simple g) (h : slack false f g = 0) : Clean f g := by
  let U := unif (ι → Bool)
  have patterns := patterns_le_slack f g
  rw [← gate_false, ← slack, h] at patterns
  by_contra dirty
  linarith [pattern_is_dense hf hg dirty, U.ex_sq_le (commonEdges f g), U.ex_nonneg _ (badFaces_nonneg f g),
    sq_nonneg (U.ex (commonEdges f g) - 1 / 256)]

omit [Fintype ι] [DecidableEq ι] in
/-- An OR gate becomes an AND gate when its inputs and its output are negated. -/
theorem gate_dual (f g : BoolFn ι) : gate true f g = fun x => !gate false (fun x => !f x) (fun x => !g x) x := by
  simp [gate_true, gate_false]

theorem slack_dual (f g : BoolFn ι) : slack true f g = slack false (fun x => !f x) fun x => !g x := by
  simp only [slack, gate_dual, Φ_not]

/-- A common edge survives a restriction with probability p. -/
theorem ex_commonEdges_restrict (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex (commonEdges (f ↾ ρ) (g ↾ ρ))) =
      p * (unif (ι → Bool)).ex (commonEdges f g) := by
  simp only [ex_commonEdges, Law.ex_sum, mul_sum, Law.pr_eq]
  refine sum_congr rfl fun i _ => ?_
  have h := ex_subset_free h0 h1 {i} fun x => if Common f g i x then 1 else 0
  rw [card_singleton, pow_one] at h
  refine (Law.ex_congr _ fun ρ => Law.ex_congr _ fun x => ?_).trans h
  have survives : Common (f ↾ ρ) (g ↾ ρ) i x ↔ {i} ⊆ free ρ ∧ Common f g i (ρ.fill x) := by
    by_cases hi : i ∈ free ρ <;> simp [Common, Majority.restrict, fill_flipAt, hi]
  simp only [survives, ite_and]

/-- A bad face survives a restriction with probability p². -/
theorem ex_badFaces_restrict (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex (badFaces (f ↾ ρ) (g ↾ ρ))) =
      p ^ 2 * (unif (ι → Bool)).ex (badFaces f g) := by
  simp only [ex_badFaces, Law.ex_div_const, Law.ex_sum, ← mul_div_assoc, mul_sum, Law.pr_eq]
  refine congrArg (· / 2) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases e : i = j
  · have never (f g : BoolFn ι) (x) : ¬Bad f g i j x := fun h => h.ne e
    simp [never]
  have h := ex_subset_free h0 h1 {i, j} fun x => if Bad f g i j x then 1 else 0
  rw [card_pair e] at h
  refine (Law.ex_congr _ fun ρ => Law.ex_congr _ fun x => ?_).trans h
  have survives : Bad (f ↾ ρ) (g ↾ ρ) i j x ↔ {i, j} ⊆ free ρ ∧ Bad f g i j (ρ.fill x) := by
    by_cases hi : i ∈ free ρ <;> by_cases hj : j ∈ free ρ <;>
      simp +contextual [Bad, Peak, Majority.restrict, fill_flipAt, insert_subset_iff, hi, hj]
  simp only [survives, ite_and]

/-- Lemma 10.10 for an AND gate. -/
theorem pr_and_defect_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (f g : BoolFn ι) :
    ((ℛ ι p).pr fun ρ => Simple (f ↾ ρ) ∧ Simple (g ↾ ρ) ∧ ¬Simple (gate false f g ↾ ρ)) ≤
      256 * (p * √(2 * slack false f g) + p ^ 2 * slack false f g) := by
  let U := unif (ι → Bool)
  have patterns := patterns_le_slack f g
  rw [← gate_false, ← slack] at patterns
  have faces : U.ex (badFaces f g) ≤ slack false f g := by
    linarith [U.ex_nonneg _ fun x => sq_nonneg (commonEdges f g x)]
  have edges : U.ex (commonEdges f g) ≤ √(2 * slack false f g) :=
    Real.le_sqrt_of_sq_le (by linarith [U.ex_sq_le (commonEdges f g), U.ex_nonneg _ (badFaces_nonneg f g)])
  calc _ ≤ (ℛ ι p).ex fun ρ => 256 * (U.ex (commonEdges (f ↾ ρ) (g ↾ ρ)) + U.ex (badFaces (f ↾ ρ) (g ↾ ρ))) := by
        refine Law.pr_le_ex _ (fun ρ => ?_) fun ρ ⟨hf, hg, defect⟩ => ?_
        · linarith [U.ex_nonneg _ (commonEdges_nonneg (f ↾ ρ) (g ↾ ρ)), U.ex_nonneg _ (badFaces_nonneg (f ↾ ρ) (g ↾ ρ))]
        · rw [restrict_gate, gate_false] at defect
          exact pattern_is_dense hf hg fun clean => defect (clean.simple_and hf hg)
    _ = 256 * (p * U.ex (commonEdges f g) + p ^ 2 * U.ex (badFaces f g)) := by
        rw [Law.ex_const_mul, Law.ex_add, ex_commonEdges_restrict h0 h1, ex_badFaces_restrict h0 h1]
    _ ≤ _ := by gcongr

end Slack

/-- **Section 3.2.** The first case to understand: a gate without any slack does not leave 𝒦. -/
theorem Simple.gate_of_slack_eq_zero (hf : Simple f) (hg : Simple g) {c : Bool} (h : slack c f g = 0) :
    Simple (gate c f g) := by
  cases c
  · exact gate_false f g ▸ (Slack.clean_of_slack_eq_zero hf hg h).simple_and hf hg
  · rw [Slack.slack_dual] at h
    rw [Slack.gate_dual, gate_false]
    exact ((Slack.clean_of_slack_eq_zero hf.not hg.not h).simple_and hf.not hg.not).not

/-- **Lemma 10.10.** A gate with little slack rarely leaves 𝒦. -/
theorem pr_gate_defect_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Bool) (f g : BoolFn ι) :
    ((ℛ ι p).pr fun ρ => Simple (f ↾ ρ) ∧ Simple (g ↾ ρ) ∧ ¬Simple (gate c f g ↾ ρ)) ≤
      256 * (p * √(2 * slack c f g) + p ^ 2 * slack c f g) := by
  cases c
  · exact Slack.pr_and_defect_le h0 h1 f g
  rw [Slack.slack_dual, Slack.gate_dual]
  refine (Law.pr_mono _ fun ρ h => ?_).trans (Slack.pr_and_defect_le h0 h1 _ _)
  exact ⟨h.1.not, h.2.1.not, fun simple => h.2.2 simple.not⟩

end Majority
