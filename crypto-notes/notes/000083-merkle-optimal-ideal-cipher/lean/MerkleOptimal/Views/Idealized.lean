import MerkleOptimal.Views.Cells

/-!
# The idealized distribution

Eve computes her probabilities in an idealized distribution `ν`. She draws the two views independently, each consistent
with what she knows, and discards any pair with a common query that she has not asked. Lemma 8.2 says that `ν` is close
to the product of its marginals, unless some query is likely.

Throughout, `u` is a view of party `i` and `v` is a view of the other party.
-/

noncomputable section
namespace MerkleOptimal.Stepwise.Cell
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} (c : S.Cell) (i : Party) (u v : View C E)

/-- `𝒩(F_u \ P)`, the queries that a view answers and Eve cannot. -/
def hidden : Finset Q := O.answered (c.unseen u)

/-- `u ∼ v`: the two views have no common query that Eve lacks. -/
def Apart : Prop := Disjoint (c.hidden u) (c.hidden v)

/-- `w(u)`, the weight of a view by itself. -/
def weight : ℝ := 𝟙[c.IsView i u] * (S.coins i).mass u.coins * O.prGiven c.known (c.unseen u)

/-- The idealized weight of a pair of views. -/
def Γ : ℝ := O.pr c.known * c.weight i u * c.weight i.other v * 𝟙[c.Apart u v]

/-- `|Γ|`. -/
def total : ℝ := ∑ u, ∑ v, c.Γ .alice u v

/-- The idealized distribution. It is zero if `|Γ| = 0`. -/
def ν : ℝ := c.Γ i u v / c.total

/-- `ν_A` and `ν_B`. -/
def marginal : ℝ := ∑ v, c.ν i u v

/-- `a(x)` and `b(x)`: the idealized probability that party `i` knows the answer to `x` and Eve does not. -/
def likelihood (x : Q) : ℝ := ∑ u, c.marginal i u * 𝟙[x ∈ c.hidden u]

/-- The union bound on the chance that the pair `(u, v)` cannot exchange partners with a second pair drawn from `ν`. -/
def bad : ℝ := ∑ x ∈ c.hidden v, c.likelihood i x + ∑ x ∈ c.hidden u, c.likelihood i.other x

/-! ## Simple properties -/

theorem Γ_nonneg : 0 ≤ c.Γ i u v := by unfold Γ weight; positivity
theorem total_nonneg : 0 ≤ c.total := sum_nonneg fun _ _ => sum_nonneg fun _ _ => c.Γ_nonneg _ _ _
theorem ν_nonneg : 0 ≤ c.ν i u v := div_nonneg (c.Γ_nonneg i u v) c.total_nonneg
theorem marginal_nonneg : 0 ≤ c.marginal i u := sum_nonneg fun _ _ => c.ν_nonneg _ _ _

theorem likelihood_nonneg (x : Q) : 0 ≤ c.likelihood i x :=
  sum_nonneg fun _ _ => mul_nonneg (c.marginal_nonneg _ _) (ind_nonneg _)

positivity_lemma Γ_nonneg total_nonneg ν_nonneg marginal_nonneg likelihood_nonneg

theorem apart_comm : c.Apart u v ↔ c.Apart v u := disjoint_comm

theorem Γ_other : c.Γ i.other v u = c.Γ i u v := by rw [Γ, Γ, Party.other_other, apart_comm, mul_right_comm (O.pr _)]

theorem marginal_other : c.marginal i.other v = ∑ u, c.ν i u v := by simp only [marginal, ν, Γ_other]

theorem total_eq : c.total = ∑ u, ∑ v, c.Γ i u v := by
  cases i
  · rfl
  · exact sum_comm.trans (sum_congr rfl fun u _ => sum_congr rfl fun v _ => c.Γ_other .bob u v)

theorem total_mul_ν : c.total * c.ν i u v = c.Γ i u v :=
  mul_div_cancel_of_le (c.Γ_nonneg i u v) <| (single_le_sum (fun v _ => c.Γ_nonneg i u v) (mem_univ v)).trans <|
    (single_le_sum (fun u _ => sum_nonneg fun v _ => c.Γ_nonneg i u v) (mem_univ u)).trans (c.total_eq i).ge

theorem sum_marginal : ∑ u, c.marginal i u = c.total / c.total := by simp only [marginal, ν, ← sum_div, ← total_eq]

theorem sum_marginal_le_one : ∑ u, c.marginal i u ≤ 1 := (c.sum_marginal i).trans_le (div_self_le_one _)

theorem likelihood_le_one (x : Q) : c.likelihood i x ≤ 1 :=
  (sum_le_sum fun u _ => mul_le_of_le_one_right (c.marginal_nonneg i u) (ind_le_one _)).trans (c.sum_marginal_le_one i)

/-- A query with a positive likelihood returns an entry that is new to Eve. -/
theorem entry_notMem_known {x : Q} (likely : 0 < c.likelihood i x) (h : Table O.answers) : h.entry x ∉ c.known := by
  refine fun known => likely.ne' (sum_eq_zero fun u _ => ?_)
  by_cases hu : c.IsView i u
  · obtain ⟨e, he, rfl⟩ := hu
    have same := (e.table.mem_answers_iff ((c.mem_executions.1 he).2 known)).1 (h.mem_answers x)
    rw [hidden, O.mem_answered_iff (sdiff_subset.trans (e.knows_subset _ _)), same]
    simp [known]
  · simp [marginal, ν, Γ, weight, hu]

/-! ## Comparison with the product of the marginals -/

/-- Two pairs of views can exchange partners without a change in their weight, unless that creates a common query. -/
theorem exchange (u' v' : View C E) :
    c.ν i u v * (c.ν i u' v' * (1 - 𝟙[¬c.Apart v u'] - 𝟙[¬c.Apart u v'])) ≤ c.ν i u' v * c.ν i u v' := by
  have nonneg := mul_nonneg (c.ν_nonneg i u' v) (c.ν_nonneg i u v')
  by_cases apart : c.Apart v u' ∧ c.Apart u v'
  · calc _ = c.ν i u' v * c.ν i u v' * 𝟙[c.Apart u v ∧ c.Apart u' v'] := by
          simp only [ν, Γ, ind_and, ind_not, c.apart_comm u' v, ind_of apart.1, ind_of apart.2]
          ring
      _ ≤ _ := mul_le_of_le_one_right nonneg (ind_le_one _)
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (c.ν_nonneg _ _ _)
      (mul_nonpos_of_nonneg_of_nonpos (c.ν_nonneg _ _ _) ?_)) nonneg
    obtain common | common := not_and_or.1 apart <;> simp [common, ind_nonneg]

/-- The union bound on the chance that a view from `ν` has a common query with `v`. -/
theorem sum_marginal_not_apart_le : ∑ u, c.marginal i u * 𝟙[¬c.Apart v u] ≤ ∑ x ∈ c.hidden v, c.likelihood i x := by
  simp only [likelihood, sum_comm (s := c.hidden v), ← mul_sum]
  gcongr
  exact ind_le_sum not_disjoint_iff.1

/-- **Lemma 8.2 (comparison with the product of the marginals).** -/
theorem comparison_with_marginals : c.ν i u v * (1 - c.bad i u v) ≤ c.marginal i u * c.marginal i.other v := by
  by_cases empty : c.total = 0
  · simp [marginal, ν, empty]
  have canExchange : 1 - c.bad i u v ≤ ∑ u', ∑ v', c.ν i u' v' * (1 - 𝟙[¬c.Apart v u'] - 𝟙[¬c.Apart u v']) := by
    have all := (c.sum_marginal i).trans (div_self empty)
    have first := c.sum_marginal_not_apart_le i v
    have second := c.sum_marginal_not_apart_le i.other u
    simp only [marginal, sum_mul] at all first
    simp only [marginal_other, sum_mul] at second
    rw [sum_comm] at second
    simp only [bad, mul_sub, mul_one, sum_sub_distrib]
    linarith
  refine (mul_le_mul_of_nonneg_left canExchange (c.ν_nonneg i u v)).trans ?_
  rw [mul_comm (c.marginal i u), marginal_other, marginal, sum_mul_sum]
  simp only [mul_sum]
  exact sum_le_sum fun u' _ => sum_le_sum fun v' _ => c.exchange i u v u' v'

/-- *Bob cannot aim better than Eve.* Think of `i` as Alice. Up to the factor `1 - bad`, her view may be replaced by an
independent one. -/
theorem cannot_aim {f : View C E → View C E → ℝ} (nonneg : ∀ u v, 0 ≤ f u v) :
    ∑ u, ∑ v, c.Γ i u v * f u v * max 0 (1 - c.bad i u v) ≤ ∑ u, ∑ v, c.Γ i u v * ∑ u', c.marginal i u' * f u' v := by
  rw [sum_comm, sum_comm (f := fun u v => c.Γ i u v * _)]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have near : c.ν i u v * max 0 (1 - c.bad i u v) ≤ c.marginal i u * c.marginal i.other v := by
    rw [mul_max_of_nonneg _ _ (c.ν_nonneg i u v), mul_zero]
    exact max_le (by positivity) (c.comparison_with_marginals i u v)
  simp only [← total_mul_ν, ← mul_sum, ← marginal_other]
  linarith [mul_le_mul_of_nonneg_left near (mul_nonneg c.total_nonneg (nonneg u v))]

/-! ## Eve's guess -/

/-- The idealized weight of the event that Bob's secret is `k`. -/
def weightOfSecret (k : K) : ℝ := ∑ u, ∑ v, c.Γ .alice u v * 𝟙[k = S.secret .bob c.messages v]

theorem weightOfSecret_nonneg (k : K) : 0 ≤ c.weightOfSecret k := by unfold weightOfSecret; positivity

theorem exists_likeliest : ∃ best, ∀ k, c.weightOfSecret k ≤ c.weightOfSecret best := by
  have : Nonempty (View C E) := (S.coins .bob).nonempty.map (⟨·, ∅⟩)
  obtain ⟨best, isBest⟩ := Finite.exists_max fun v => c.weightOfSecret (S.secret .bob c.messages v)
  refine ⟨S.secret .bob c.messages best, fun k => ?_⟩
  by_cases possible : ∃ v, k = S.secret .bob c.messages v
  · obtain ⟨v, rfl⟩ := possible
    exact isBest v
  · exact le_of_eq_of_le (by simp [weightOfSecret, not_exists.1 possible]) (c.weightOfSecret_nonneg _)

/-- `s*`, a likeliest value of Bob's secret in the idealized distribution. -/
def guess : K := c.exists_likeliest.choose

/-- This guess is at least as good as the secret of an independent view of Alice. -/
theorem independent_le_guess :
    ∑ u, ∑ v, c.Γ .alice u v *
        ∑ u', c.marginal .alice u' * 𝟙[S.secret .alice c.messages u' = S.secret .bob c.messages v] ≤
      c.weightOfSecret c.guess :=
  calc _ = ∑ u', c.marginal .alice u' * c.weightOfSecret (S.secret .alice c.messages u') := by
        simp only [weightOfSecret, mul_sum, mul_left_comm (c.Γ _ _ _)]
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ ≤ ∑ u', c.marginal .alice u' * c.weightOfSecret c.guess := by
        gcongr
        exact c.exists_likeliest.choose_spec _
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (c.weightOfSecret_nonneg _) (c.sum_marginal_le_one _)

end MerkleOptimal.Stepwise.Cell
