import DegreeFalls.Guessing.Certificate.Runs

/-!
# The cases of a plan cover every guess

A guess of `x` variables on the first side lies in some strip, which names the `k` of a corner. The staircase of the
bidegrees that are still affordable then determines the rectangles, and each of them is among the cases of the strip.
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K r θ : ℕ} {plan : Plan} {f : Bilinears M K r}

theorem mem_cheap_of_le {w a b a' b' : ℕ} (mem : (a, b) ∈ cheap K r θ w) (ha : a' ≤ a) (hb : b' ≤ b) :
    (a', b') ∈ cheap K r θ w :=
  isLowerSet_cheap K r θ w (Prod.mk_le_mk.2 ⟨ha, hb⟩) mem

namespace Plan

/-! ## The limits -/

private theorem getD_findIdx {α : Type} (p : α → Bool) (list : List α) {default : α} (h : p default) :
    p (list.getD (list.findIdx p) default) := by
  induction list with
  | nil => exact h
  | cons a list ih => cases ha : p a <;> simp_all [List.findIdx_cons]

theorem limit_height_le (plan : Plan) (w a : ℕ) : plan.limit a (plan.height w a) ≤ w :=
  Nat.le_of_ble_eq_true (getD_findIdx (Nat.ble · w) _ (Nat.ble_eq_true_of_le w.zero_le))

theorem limit_width_le (plan : Plan) (w b : ℕ) : plan.limit (plan.width w b) b ≤ w :=
  Nat.le_of_ble_eq_true
    (getD_findIdx (fun column : List ℕ => (column.getD b 0).ble w) _ (Nat.ble_eq_true_of_le w.zero_le))

theorem lt_limit_of_lt_height {w a b : ℕ} (lt : b < plan.height w a) : w < plan.limit a b := by
  have length : b < (plan.limits.getD a []).length := lt.trans_le List.findIdx_le_length
  rw [limit, List.getD_eq_getElem _ _ length]
  simpa [← Bool.not_eq_true] using List.not_of_lt_findIdx lt

theorem height_le_of_limit_le {w a b : ℕ} (le : plan.limit a b ≤ w) : plan.height w a ≤ b :=
  not_lt.1 fun lt => le.not_gt (lt_limit_of_lt_height lt)

theorem height_anti (plan : Plan) {w w' : ℕ} (le : w ≤ w') (a : ℕ) : plan.height w' a ≤ plan.height w a :=
  height_le_of_limit_le ((plan.limit_height_le w a).trans le)

/-- Nothing beyond valid limits is affordable. -/
theorem notMem_cheap (valid : plan.HasValidLimits K r θ) {w a b : ℕ} (hw : w < θ) (le : plan.limit a b ≤ w) :
    (a, b) ∉ cheap K r θ w := by
  intro mem
  rcases le_total a (plan.width w 0) with ha | ha
  · exact valid w hw a ha (mem_cheap_of_le mem le_rfl (height_le_of_limit_le le))
  · exact valid w hw _ le_rfl
      (mem_cheap_of_le mem ha ((height_le_of_limit_le (plan.limit_width_le w 0)).trans b.zero_le))

/-! ## The strips -/

/-- The cases of a strip make `(a, b)` good after any guess in that strip. -/
theorem isGood_of_stripCases (valid : plan.HasValidLimits K r θ) {a b x₀ x₁ k w' : ℕ} (hk : k ≤ a)
    (all : ∀ c ∈ plan.stripCases a b x₀ x₁ k, c.Holds f) {X X' : Finset (Fin K)} {Y Y' : Finset (Fin r)}
    (subX : X' ⊆ X) (subY : Y' ⊆ Y) (freeX : K ≤ #X + (plan.limit a b - 1)) (freeY : r ≤ #Y + (plan.limit a b - 1))
    (marksX : K ≤ #X' + x₁) (marksY : x₀ + (r - #Y') ≤ w') (hw' : w' < θ) :
    IsGood (Reg f X X' Y Y') (cheap K r θ w') a b := by
  simp only [stripCases, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range'_1] at all
  obtain ⟨⟨corner, columns⟩, rows⟩ := all
  have column {i a' : ℕ} (all : ∀ c ∈ plan.columnCases (plan.limit a b - 1) x₀ x₁ i a' b, c.Holds f) :
      Reg f X X' Y Y' i a' (plan.height w' i) b := by
    have := plan.height_anti (show x₀ ≤ w' by omega) i
    have affordable := lt_limit_of_lt_height (plan := plan) (w := w') (a := i) (b := min (plan.height w' i) b - 1)
    exact (List.forall_mem_map.1 all (min (plan.height w' i) b) (List.mem_range.2 (by omega)) subX subY freeX freeY
      (.inr marksX) (by dsimp only; omega)).of_le (min_le_left _ _) le_rfl le_rfl le_rfl
  have above (i : ℕ) : (i, plan.height w' i) ∉ cheap K r θ w' := notMem_cheap valid hw' (plan.limit_height_le w' i)
  refine ⟨k, _, hk, above k, column corner, fun i hi => ⟨_, above i, ?_⟩,
    fun j hj hb => ⟨plan.width x₀ j, notMem_cheap valid hw' ((plan.limit_width_le x₀ j).trans (by omega)), ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with zero | pos
    exacts [.of_zero (.inl zero), column (columns i (by omega))]
  · rcases Nat.eq_zero_or_pos j with zero | pos
    · exact .of_zero (.inr zero)
    have := plan.height_anti (show x₀ ≤ w' by omega) k
    have affordable := lt_limit_of_lt_height hj
    exact (rows j (by omega) subX subY freeX freeY (.inr marksX) (by dsimp only; omega)).of_le le_rfl le_rfl
      (min_le_left _ _) le_rfl

/-- Every number of guessed variables below `θ` lies in a strip. -/
theorem exists_strip (plan : Plan) (a b : ℕ) {start x : ℕ} (le : start ≤ x) (lt : x < θ) (strips : List (ℕ × ℕ)) :
    ∃ x₀ x₁ k, x₀ ≤ x ∧ x ≤ x₁ ∧ k ≤ a ∧ plan.stripCases a b x₀ x₁ k ⊆ plan.casesFrom θ a b start strips := by
  induction strips generalizing start with
  | nil => exact ⟨start, θ - 1, 0, le, by omega, a.zero_le, List.Subset.refl _⟩
  | cons strip later ih =>
    rcases Nat.lt_or_ge strip.1 x with beyond | within
    · obtain ⟨x₀, x₁, k, h₀, h₁, hk, sub⟩ := ih beyond
      exact ⟨x₀, x₁, k, h₀, h₁, hk, List.subset_append_of_subset_right _ sub⟩
    · exact ⟨start, strip.1, min strip.2 a, le, within, min_le_right _ _, List.subset_append_left _ _⟩

theorem casesAt_subset {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (affordable : 0 < plan.limit a b) :
    plan.casesAt θ a b ⊆ plan.cases θ := by
  have column : b < (plan.limits.getD a []).length := by grind [limit]
  have : a < plan.limits.length := by grind
  intro c mem
  simp only [cases, casesFor, List.mem_flatMap, List.mem_range'_1]
  exact ⟨a, by omega, b, by omega, mem⟩

/-- **Forms that meet all cases of a plan withstand every guess.** -/
theorem withstandsGuessing (valid : plan.HasValidLimits K r θ) (all : ∀ c ∈ plan.cases θ, c.Holds f) :
    WithstandsGuessing θ f := by
  intro w w' X X' Y Y' hw hw' subX subY first second a b mem
  by_cases zero : a = 0 ∨ b = 0
  · exact ⟨0, _, a.zero_le, notMem_cheap valid hw' (plan.limit_height_le w' 0), .of_zero zero, by simp,
      fun j _ _ => ⟨_, notMem_cheap valid hw' (plan.limit_width_le w' j), .of_zero (by omega)⟩⟩
  have affordable : w < plan.limit a b := not_le.1 fun le => notMem_cheap valid (by omega) le mem
  have := card_le_card subX
  have := card_le_card subY
  have := card_finset_fin_le X
  have := card_finset_fin_le Y
  obtain ⟨x₀, x₁, k, h₀, h₁, hk, sub⟩ :=
    plan.exists_strip a b (K - #X').zero_le (θ := θ) (by omega) ((plan.strips.getD (a - 1) []).getD (b - 1) [])
  exact isGood_of_stripCases valid hk
    (fun c mem => all c (casesAt_subset (by omega) (by omega) (by omega) (sub mem))) subX subY (by omega) (by omega)
    (by omega) (by omega) hw'

end Plan
end DegreeFalls.MinRank
