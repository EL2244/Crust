import RandomWiring.Wiring.Outlines

/-!
# A random wiring has a double path

This takes the place of Lemma 12.4 and the remark after it. We prove directly that whatever is likely once a double path
is given, is likely. We count only the double paths that are surrounded by a forest. Two of these never overlap, so the
second moment is easy to bound.
-/

namespace RandomWiring
open Finset Filter

variable {a h : ℕ} {route : Route a}

namespace Exploration

/-- The second moment method. Among many events of probability about `p` that are about pairwise independent, one
occurs. -/
theorem pr_none_le {Ω ι : Type} [Fintype ι] (μ : Law Ω) (E : ι → Ω → Prop) {p ε : ℝ} (p_nonneg : 0 ≤ p) (ε_pos : 0 < ε)
    (many : 1 ≤ ε * (Fintype.card ι * p)) (lower : ∀ i, (1 - ε) * p ≤ μ.pr (E i)) (upper : ∀ i, μ.pr (E i) ≤ p)
    (pairs : ∀ i j, i ≠ j → (μ.pr fun ω => E i ω ∧ E j ω) ≤ (1 + ε) * p ^ 2) : (μ.pr fun ω => ∀ i, ¬E i ω) ≤ 4 * ε := by
  classical
  let count (ω : Ω) : ℝ := ∑ i, if E i ω then 1 else 0
  have first : (1 - ε) * (Fintype.card ι * p) ≤ μ.ex count :=
    calc _ = ∑ _ : ι, (1 - ε) * p := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ i, μ.pr (E i) := sum_le_sum fun i _ => lower i
      _ = _ := (μ.ex_sum _ _).symm
  have second : (μ.ex fun ω => count ω ^ 2) ≤ Fintype.card ι * p + (1 + ε) * (Fintype.card ι * p) ^ 2 :=
    calc _ = ∑ i, ∑ j, μ.pr fun ω => E i ω ∧ E j ω := by
          simp only [count, sq, sum_mul_sum, Law.ex_sum, Law.pr_eq, ite_zero_mul_ite_zero, mul_one]
      _ ≤ ∑ i : ι, ∑ j : ι, ((if i = j then p else 0) + (1 + ε) * p ^ 2) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs with same
          · exact ((μ.pr_mono fun _ => And.left).trans (upper i)).trans (le_add_of_nonneg_right (by positivity))
          · exact (pairs i j same).trans_eq (zero_add _).symm
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
          ring
  generalize Fintype.card ι * p = ν at many first second
  have ν_pos : 0 < ν := by nlinarith
  have markov := μ.pr_ge_le (fun ω => sq_nonneg (ν - count ω)) (pow_pos ν_pos 2)
  refine le_trans (μ.pr_mono fun ω none => ?_) (markov.trans ?_)
  · simp [count, none]
  · simp only [div_le_iff₀ (pow_pos ν_pos 2), sub_sq, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const]
    nlinarith

theorem eventually_pow_le_descFactorial (k : ℕ) {ε : ℝ} (ε_pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ k ≤ (1 + ε) * m.descFactorial k := by
  obtain ⟨ratio, tends, eq⟩ := (isEquivalent_descFactorial k).symm.exists_eq_mul
  filter_upwards [eq, tends.eventually_le_const (lt_add_of_pos_right 1 ε_pos)] with m eq le
  exact eq.trans_le (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))

/-- The property `good`, together with a forest around the double path, fails with probability at most `ε` once any
double path of length `K` is given. -/
def LikelyGivenPath (route : Route a) (K : ℕ) (ε : ℝ) (good : Wiring a h → Prop) : Prop :=
  ∀ (W₀ : Wiring a h) (path : DoublePath W₀ route), path.length = K →
    ((given path.seed.ports W₀).pr fun W => ¬(path.seed.IsForest (path.seed.ball (4 * K)) W ∧ good W)) ≤ ε

end Exploration

open Exploration

namespace Outline
variable {c c' : Outline h route} {W : Wiring a h}

/-- The outline is present and surrounded by a forest. -/
def Alone (c : Outline h route) (W : Wiring a h) : Prop := c.Present W ∧ c.seed.IsForest (c.seed.ball (4 * c.length)) W

theorem Alone.sameWires (alone : c.Alone W) (present' : c'.Present W) (length : c'.length = c.length)
    (meet : ¬Disjoint c.seed.columns c'.seed.columns) : c.SameWires c' := by
  obtain ⟨y, mem, mem'⟩ := not_disjoint_iff.1 meet
  obtain ⟨p₀, k₀, le, rfl⟩ := c'.mem_columns.1 mem'
  intro p k lt
  have writes := (DoublePath.eq_of_meet ⟨c, alone.1⟩ ⟨c', present'⟩ length alone.2 le mem p lt).symm
  exact ⟨W.injective ((alone.1 p k lt).trans (writes.trans (present' p k (by omega)).symm)), writes⟩

theorem le_pr_alone {ε : ℝ} {good : Wiring a h → Prop} (c : Outline h route)
    (likely : LikelyGivenPath route c.length ε good) :
    (1 - ε) * (unif (Wiring a h)).pr c.Present ≤ (unif (Wiring a h)).pr fun W => c.Alone W ∧ good W := by
  obtain ⟨W₀, present⟩ := Equiv.Perm.exists_extending_pair _ _ c.reads_injective c.writes_injective
  let path : DoublePath W₀ route := ⟨c, c.present_iff.2 present⟩
  -- To condition on the seed is to condition on the outline.
  have same : Agree path.seed.ports W₀ = c.Present := funext fun _ => propext path.agree_iff
  have likely := likely W₀ path rfl
  rw [given, same, Law.pr_not, sub_le_comm] at likely
  refine (mul_le_mul_of_nonneg_right likely (Law.pr_nonneg _ _)).trans ?_
  rw [mul_comm, Law.pr_mul_pr_cond]
  exact Law.pr_mono _ fun W => and_assoc.2

end Outline

/-- In place of Lemma 12.4: for a large constant `K`, a property that is likely once a double path of length `K` is
given is likely. -/
theorem likely_of_given_path (two_le : 2 ≤ a) (route : Route a) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ K, ∀ᶠ h in atTop, ∀ good : Wiring a h → Prop, LikelyGivenPath route K ε good →
      ((unif (Wiring a h)).pr fun W => ¬good W) ≤ 4 * ε := by
  -- The expected number of double paths will be about `a ^ (2 t)`.
  obtain ⟨t, large⟩ := exists_nat_ge (2 / ε)
  replace large : 2 ≤ ε * (a : ℝ) ^ (2 * t) := (div_le_iff₀' ε_pos).1
    (large.trans (by exact_mod_cast (show t ≤ 2 * t by omega).trans (Nat.lt_pow_self two_le).le))
  obtain ⟨K, length⟩ : ∃ K, K = route.nodes + 1 + t + route.nodes + 1 := ⟨_, rfl⟩
  have grows : Tendsto (fun h => h * a) atTop atTop :=
    tendsto_atTop_mono (fun h => Nat.le_mul_of_pos_right h (by omega)) tendsto_id
  refine ⟨K, ?_⟩
  filter_upwards [eventually_pow_le_descFactorial (2 * K) one_pos,
    grows.eventually (eventually_ge_atTop (2 * K + 2 * K)),
    grows.eventually (eventually_pow_le_descFactorial (2 * K + 2 * K) ε_pos)] with h columns room wires good likely
  obtain ⟨ι, _, c, card, lengths, distinct⟩ := exists_outlines (h := h) two_le length
  have present (i : ι) := lengths i ▸ (c i).pr_present
  have pos {k : ℕ} (le : k ≤ h * a) : (0 : ℝ) < (h * a).descFactorial k := Nat.cast_pos.2 (Nat.descFactorial_pos.2 le)
  have pos₁ := pos (k := 2 * K) (by omega)
  have falling : ((h * a).descFactorial (2 * K) : ℝ) ≤ ((h * a : ℕ) : ℝ) ^ (2 * K) := by
    exact_mod_cast Nat.descFactorial_le_pow (h * a) (2 * K)
  refine le_trans (Law.pr_mono _ fun W bad i both => bad both.2) (pr_none_le (unif _)
    (fun i W => (c i).Alone W ∧ good W)
    (p := 1 / ((h * a).descFactorial (2 * K) : ℝ)) (by positivity) ε_pos ?_
    (fun i => present i ▸ (c i).le_pr_alone (lengths i ▸ likely))
    (fun i => (Law.pr_mono _ fun W both => both.1.1).trans_eq (present i)) fun i j ne => ?_)
  · rw [mul_one_div, ← mul_div_assoc, one_le_div pos₁, card, show 4 * (route.nodes + 1 + t) = 2 * K + 2 * t by omega]
    calc _ ≤ (h : ℝ) ^ (2 * K) * (a : ℝ) ^ (2 * K) := by rwa [← mul_pow, ← Nat.cast_mul]
      _ ≤ ε * (a : ℝ) ^ (2 * t) * h.descFactorial (2 * K) * (a : ℝ) ^ (2 * K) := mul_le_mul_of_nonneg_right
          (columns.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by push_cast; rw [pow_add]; ring
  · by_cases apart : Disjoint (c i).seed.columns (c j).seed.columns
    · refine le_trans (Law.pr_mono _ fun W all => ⟨all.1.1.1, all.2.1.1⟩)
        (((c i).pr_both_present (c j) apart).trans_le ?_)
      rw [lengths, lengths, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (pos room) (pow_pos pos₁ 2), one_mul, sq]
      rw [pow_add] at wires
      exact (mul_le_mul falling falling pos₁.le (by positivity)).trans wires
    · rw [Law.pr_eq_zero _ fun W all => ne (distinct i j (all.1.1.sameWires all.2.1.1 (by simp only [lengths]) apart))]
      positivity

end RandomWiring
