import TwoWeak.Background.Factors
import TwoWeak.Circuits.Repetition

/-!
# The argument with scores

The *score* of an element `g` is the probability with which the distinguisher accepts `g` times the remaining factors. By
induction, no member of the first family scores further than `Γ` from the mean. Almost every element scores the mean, up to
`dev p`. A test that stretches an interval of length `Γ` to `[0, 1]` has advantage at most `ε`, so the members' average score is
within `ε Γ` of the mean.

The paper takes for `Γ` the largest margin that occurs. Here it is the bound that the induction gives, so no maximum is needed.
-/

noncomputable section
namespace TwoWeak
namespace Scores
variable {Name G : Type} [Group G] {A : Access Name G} {p : G → ℝ} {η δ : ℝ}

/-! ## Products of independent elements -/

/-- The product of `m` independent elements, of which number `j` has the law `μ j`. -/
def product (μ : ℕ → Law G) (m : ℕ) : Law G := (factors μ m).map List.prod

@[simp] theorem product_zero (μ : ℕ → Law G) : product μ 0 = .pure 1 := by simp [product]

theorem product_succ (μ : ℕ → Law G) (m : ℕ) :
    product μ (m + 1) = (μ 0).bind fun g => (product (fun j => μ (j + 1)) m).map (g * ·) := Law.ext' fun f => by
  simp [product, factors_succ]

theorem isWord_product {c m : ℕ} {μ : ℕ → Law G} (members : ∀ j < m, ∀ g ∈ (μ j).support, A.IsWord δ c g) :
    ∀ g ∈ (product μ m).support, A.IsWord δ (m * c) g := by
  induction m generalizing μ with
  | zero => simpa using .one
  | succ m ih =>
    simp only [product_succ, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨g, first, h, rest, rfl⟩
    exact ((members 0 m.succ_pos g first).mul (ih (fun j lt => members (j + 1) (by omega)) h rest)).mono (by linarith)

/-! ## One factor -/

/-- The law `μ` looks uniform to within `ε`, both to the score and to the score with any interval stretched to `[0, 1]`. The term
`η` is the error of estimating the score. -/
structure Fools (A : Access Name G) (μ : Law G) (ε η : ℝ) (score : G → ℝ) : Prop where
  plain : A.advantage μ score ≤ ε
  truncated : ∀ α β, α ≤ β → A.advantage μ (fun g => truncate α β (score g)) ≤ ε * (β - α) + η

variable [TopologicalSpace G]

/-- The recursion (8.1). -/
theorem advantage_score_le (mean : IsInvariantMean A.mean) {μ : Law G} {score : G → ℝ} (continuous : Continuous score) {ε Γ : ℝ}
    (fools : Fools A μ ε η score) (members : ∀ g ∈ μ.support, |score g - A.mean score| ≤ Γ) :
    A.advantage μ score ≤ ε * Γ + (A.deviation score + η) := by
  unfold Access.deviation Access.advantage
  generalize average : A.mean score = s at members ⊢
  have nonneg : 0 ≤ Γ := μ.support_nonempty.elim fun g mem => (abs_nonneg _).trans (members g mem)
  have excess : Continuous fun g => max (score g - s) 0 := by fun_prop
  have truncated (α β : ℝ) : Continuous fun g => truncate α β (score g) := (continuous.max continuous_const).min continuous_const
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have real : μ.ex score ≤ μ.ex fun g => truncate s (s + Γ) (score g) :=
      μ.ex_mono_support fun g mem => le_min (le_max_left _ _) (by linarith [(abs_le.1 (members g mem)).2])
    have ideal : (A.mean fun g => truncate s (s + Γ) (score g)) ≤ A.mean fun g => s + max (score g - s) 0 :=
      mean.mono (truncated _ _) (continuous_const.add excess) fun g => (min_le_left _ _).trans
        (max_le (by linarith [le_max_left (score g - s) 0]) (by linarith [le_max_right (score g - s) 0]))
    rw [mean.add continuous_const excess, mean.const] at ideal
    linarith [(abs_le.1 (fools.truncated s (s + Γ) (by linarith))).2]
  · have real : (μ.ex fun g => truncate (s - Γ) s (score g)) ≤ μ.ex score :=
      μ.ex_mono_support fun g mem => (min_le_left _ _).trans (max_le le_rfl (by linarith [(abs_le.1 (members g mem)).1]))
    have ideal : (A.mean fun g => score g - max (score g - s) 0) ≤ A.mean fun g => truncate (s - Γ) s (score g) :=
      mean.mono (continuous.sub excess) (truncated _ _) fun g =>
        le_min (le_max_of_le_left (sub_le_self _ (le_max_right _ _))) (by linarith [le_max_left (score g - s) 0])
    rw [mean.sub continuous excess, average] at ideal
    linarith [(abs_le.1 (fools.truncated (s - Γ) s (by linarith))).1]

/-- A pseudorandom family fools a score that a small distinguisher computes, by Lemma 8.5. -/
theorem fools_of_pseudorandom (lawful : A.IsLawful) {μ : Law G} {ε : ℝ} {s Q k : ℕ} (pos : 0 < k)
    (secure : A.Pseudorandom (overhead * k * s) (k * Q) ε μ) {score : G → ℝ} (continuous : Continuous score)
    (near : A.IsNearTest δ s Q score) : Fools A μ (ε + 2 * (s * |δ|)) (1 / √k + 2 * (s * |δ|)) score := by
  have through {f p : G → ℝ} {a b e : ℝ} (hf : Continuous f) (test : A.IsTest (overhead * k * s) (k * Q) p) (nonneg : 0 ≤ b)
      (close : ∀ g, |a + b * p g - f g| ≤ e) : A.advantage μ f ≤ ε * b + 2 * e := by
    have hp := continuous_const (y := b) |>.mul (test.continuous lawful)
    have real := (μ.abs_ex_le _).trans (μ.ex_le_const close)
    have ideal := lawful.mean.abs_sub_le (f := fun g => a + b * p g) (continuous_const.add hp) hf close
    rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, abs_le] at real
    rw [lawful.mean.add (f' := fun g => b * p g) continuous_const hp, lawful.mean.const, lawful.mean.const_mul, abs_le] at ideal
    have ⟨lower, upper⟩ := abs_le.1 (secure p test)
    exact abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_left lower nonneg], by linarith [mul_le_mul_of_nonneg_left upper nonneg]⟩
  refine ⟨?_, fun α β le => ?_⟩
  · obtain ⟨p, test, close⟩ := near
    have test := test.mono (Nat.le_mul_of_pos_left s (Nat.mul_pos overhead_pos pos)) (Nat.le_mul_of_pos_left Q pos)
    simpa using through (a := 0) continuous test zero_le_one (by simpa using close)
  · obtain ⟨p, test, close⟩ := near.exists_truncation lawful.unitary pos le
    have width := sub_nonneg.2 le
    refine (through ((continuous.max continuous_const).min continuous_const) test width close).trans ?_
    rw [← one_div_mul_one_div]
    linarith [mul_nonneg (by positivity : 0 ≤ s * |δ|) width]

/-! ## All the factors -/

variable [ContinuousMul G]

/-- The score (8.2) of `g`, after the fixed factors `a` and before the random factors `rest`. -/
def score (p : G → ℝ) (a : G) (rest : Law G) (g : G) : ℝ := rest.ex fun b => p (a * g * b)

theorem continuous_score (continuous : Continuous p) (a : G) (rest : Law G) : Continuous (score p a rest) :=
  continuous_ex rest fun _ => by fun_prop

theorem mean_score (mean : IsInvariantMean A.mean) (continuous : Continuous p) (a : G) (rest : Law G) :
    A.mean (score p a rest) = A.mean p :=
  (mean.ex_comm rest (f := fun b g => p (a * g * b)) fun _ => by fun_prop).trans <| by
    simp only [mean.invariant continuous, Law.ex_const]

/-- Scores are at least as concentrated as acceptance probabilities, by convexity. This is (8.3). -/
theorem deviation_score_le (mean : IsInvariantMean A.mean) (continuous : Continuous p) (a : G) (rest : Law G) :
    A.deviation (score p a rest) ≤ A.deviation p := by
  have excess {f : G → ℝ} (h : Continuous f) : Continuous fun g => max (f g - A.mean p) 0 := by fun_prop
  rw [Access.deviation, mean_score mean continuous, Access.deviation, ← mean_score mean (excess continuous) a rest]
  refine mean.mono (excess (continuous_score continuous a rest)) (continuous_score (excess continuous) a rest) fun g =>
    max_le ?_ (rest.ex_nonneg _ fun _ => le_max_right _ _)
  exact (by rw [Law.ex_sub, Law.ex_const, score] : _ = rest.ex fun b => p (a * g * b) - A.mean p).trans_le
    (rest.ex_mono fun _ => le_max_left _ _)

/-- Advantages multiply if each of the `m + 1` factors fools its score, whatever members come before it. -/
theorem advantages_multiply (mean : IsInvariantMean A.mean) (continuous : Continuous p) {m : ℕ} {μ : ℕ → Law G} {ε : ℕ → ℝ}
    (a : G) (fools : ∀ i j, j + i = m → ∀ before ∈ (product μ i).support,
      Fools A (μ i) (ε i) η (score p (a * before) (product (fun t => μ (t + (i + 1))) j))) :
    |((product μ (m + 1)).ex fun g => p (a * g)) - A.mean p| ≤
      (∏ j ∈ Finset.range (m + 1), ε j) + (A.deviation p + η) * ∑ j ∈ Finset.range m, ∏ i ∈ Finset.range j, ε i := by
  have average (μ : ℕ → Law G) (m : ℕ) (a : G) : |((product μ (m + 1)).ex fun g => p (a * g)) - A.mean p| =
      A.advantage (μ 0) (score p a (product (fun t => μ (t + 1)) m)) := by
    rw [Access.advantage, mean_score mean continuous, product_succ]
    simp only [Law.ex_bind, Law.ex_map, ← mul_assoc]
    rfl
  induction m generalizing μ ε a with
  | zero => simpa [average] using (fools 0 0 rfl 1 (by simp)).plain
  | succ m ih =>
    have first := fools 0 (m + 1) rfl 1 (by simp)
    rw [mul_one] at first
    have step := advantage_score_le mean (continuous_score continuous _ _) first fun g member => by
      rw [mean_score mean continuous]
      exact ih (μ := fun j => μ (j + 1)) (ε := fun j => ε (j + 1)) (a * g) fun i j total before mem => mul_assoc a g before ▸
        fools (i + 1) j (by omega) (g * before) (product_succ μ i ▸ Law.mem_support_bind.2
          ⟨g, member, Law.mem_support_map.2 ⟨before, mem, rfl⟩⟩)
    rw [average, Finset.prod_range_succ', Finset.sum_range_succ']
    simp only [Finset.prod_range_succ' ε, ← Finset.sum_mul, Finset.prod_range_zero]
    linarith [deviation_score_le mean continuous a (product (fun t => μ (t + 1)) (m + 1))]

end Scores

open Scores in
/-- **Theorem 8.6,** for members whose circuits may have a small error. The reduction runs a distinguisher of size `s'`. -/
theorem Access.IsTest.advantage_product_le {Name G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {A : Access Name G}
    {p : G → ℝ} {s s' Q m c k : ℕ} {δ : ℝ} {μ : ℕ → Law G} {ε : ℕ → ℝ} (test : A.IsTest s Q p) (lawful : A.IsLawful)
    (wiring : A.AllowsWiring) (some : 0 < m) (pos : 0 < k) (size : s + Q * (overhead * (m * c)) ≤ s')
    (members : ∀ j < m, ∀ g ∈ (μ j).support, A.IsWord δ c g)
    (secure : ∀ j < m, A.Pseudorandom (overhead * k * s') (k * (2 * Q)) (ε j) (μ j)) :
    A.advantage ((factors μ m).map List.prod) p ≤ (∏ j ∈ Finset.range m, (ε j + 2 * (s' * |δ|))) +
      (A.deviation p + (1 / √k + 2 * (s' * |δ|))) * ∑ j ∈ Finset.range (m - 1), ∏ i ∈ Finset.range j, (ε i + 2 * (s' * |δ|)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 some
  have continuous := test.continuous lawful
  have words {μ : ℕ → Law G} {i : ℕ} (short : i ≤ m + 1) (members : ∀ j < i, ∀ g ∈ (μ j).support, A.IsWord δ c g) (g : G)
      (mem : g ∈ (product μ i).support) := (isWord_product members g mem).mono (Nat.mul_le_mul_right c short)
  refine le_of_eq_of_le (by simp only [one_mul]; rfl)
    (advantages_multiply (μ := μ) lawful.mean continuous 1 fun i j total a before => ?_)
  rw [one_mul]
  exact fools_of_pseudorandom lawful pos (secure i (by omega)) (continuous_score continuous _ _) <| .ex _ fun b after =>
    (test.wire wiring (words (by omega) (fun t _ => members t (by omega)) a before)
      (words (by omega) (fun t _ => members (t + (i + 1)) (by omega)) b after)).mono size le_rfl

end TwoWeak
