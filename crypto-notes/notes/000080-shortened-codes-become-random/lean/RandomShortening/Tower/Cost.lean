import RandomShortening.Tower.Coherent
import RandomShortening.Tower.Frozen
import RandomShortening.Tower.Probes

/-!
# The cheapest way down a tower

If the maps of a coherent tower are crowded, then there is a stable way down it (Lemma 9.6). We find it by making one
extremal choice. Choose a distribution on the maps of each layer, and charge it for two things: the entropy that it lacks
of being uniform, and, at a slightly lower rate, the entropy that it leaves in the label of a row. A cheapest choice
stays nearly uniform, because of the lower rate. And no message about its maps can help much more than it costs.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F W ι : Type} [Field F] [AddCommGroup W] [Module F W] {p : Params F} {e : ℕ} {f h s : ℝ}

/-- The discount on the entropy of a label. -/
def Params.α (p : Params F) : ℝ := 1 / (2000 * p.m)

omit [Field F] in
theorem Params.α_spec (p : Params F) : 0 < p.α ∧ p.α ≤ 1 / 2000 ∧ p.m * p.α = 1 / 2000 := by
  have one : (1 : ℝ) ≤ p.m := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ p.m)
  unfold Params.α
  generalize (p.m : ℝ) = m at one
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), by field_simp⟩

/-- The value of a map of small rank that kills `Θ` can be read from the label, unless that is a blank. -/
theorem condEntropy_given_label_le {V : Type} [AddCommGroup V] [Module F V] [Finite W] (small : finrank F W ≤ p.D ^ 5)
    {ν : Law V} {Ω : Finset V} (misses : ν.pr (· ∉ Ω) ≤ (p.D : ℝ)⁻¹ ^ 40) {Θ : Submodule F V} {A : V →ₗ[F] W}
    (kills : Θ ≤ LinearMap.ker A) : ν.condEntropy A (label Ω Θ) ≤ p.ξ := by
  classical
  let _ := Fintype.ofFinite W
  calc _ ≤ _ := ν.condEntropy_le_ex_logb_card A (label Ω Θ) (·.elim univ fun y => {Θ.liftQ A kills y}) fun x _ => by
        by_cases listed : x ∈ Ω <;> simp [label, listed]
    _ ≤ ν.ex fun x => if x ∉ Ω then (p.D : ℝ) ^ 6 else 0 := ν.ex_mono fun x => by
        by_cases listed : x ∈ Ω <;> simp [label, listed, p.logb_card_small_le small]
    _ = (p.D : ℝ) ^ 6 * ν.pr (· ∉ Ω) := by rw [Law.ex_ite]; ring
    _ ≤ _ := p.mul_le_inv_pow 6 (by linarith [pow_pos p.D_pos_real 6]) (ν.pr_nonneg _) misses

namespace Tower

variable (T : Tower p e ((p.D : ℝ)⁻¹ ^ 40) f h s)

/-- A joint distribution of the row at layer `j` and the row at the top. -/
abbrev Joint (j : ℕ) : Type := Law ((Fin (T.dim j) → F) × (Fin (T.dim 0) → F))

/-- A distribution of the map from layer `j` to the next. -/
abbrev RandomMap (j : ℕ) : Type := Law (Map F (T.dim j) (T.dim (j + 1)))

/-- The entropy per dimension that a random map lacks of being uniform on the maps of the tower. -/
def deficit (j : ℕ) (μ : T.RandomMap j) : ℝ := (Real.logb 2 #(T.maps j) - μ.entropy) / T.dim j

/-- The cost of going down from layer `j` by the random map `μ`. -/
def cost (j : ℕ) (μ : T.RandomMap j) (π : T.Joint j) : ℝ :=
  T.deficit j μ + (1 - p.α) * (topEntropy (carry μ π) (label (T.list (j + 1)) (T.Θ (j + 1))) - (h - 1))

/-- `T.Reach j π c`: independent random maps of total cost `c` give the row at layer `j` the distribution `π`. -/
inductive Reach : (j : ℕ) → T.Joint j → ℝ → Prop
  | top {ν} : ν ∈ T.rows 0 → Reach 0 (ν.map fun x => (x, x)) 0
  | down {j π c} {μ : T.RandomMap j} : Reach j π c → j < p.m → μ.support ⊆ T.maps j →
      Reach (j + 1) (carry μ π) (c + T.cost j μ π)

/-- A message about the maps splits `π` into distributions that have the property `P`, and that are each reached by
independent maps, at a mean cost of at most `c`. -/
def Splits (j : ℕ) (π : T.Joint j) (P : T.Joint j → Prop) (c : ℝ) : Prop :=
  ∃ Γ : Law (T.Joint j × ℝ), (∀ x ∈ Γ.support, T.Reach j x.1 x.2 ∧ P x.1) ∧ Γ.bind (·.1) = π ∧ Γ.ex (·.2) ≤ c

/-- A cheap way to reach `π`, which no message makes noticeably cheaper. -/
structure Optimal (j : ℕ) (π : T.Joint j) (c : ℝ) : Prop where
  reach : T.Reach j π c
  cheap : c ≤ p.m * (f - h + 1)
  least : ∀ {P c'}, T.Splits j π P c' → c ≤ c' + p.ξ

variable {T} {j : ℕ} {π : T.Joint j} {μ : T.RandomMap j} {c c' : ℝ}

theorem Reach.mem_rows (reach : T.Reach j π c) : π.map Prod.fst ∈ T.rows j := by
  induction reach with
  | top hν => exact hν
  | down _ hj hμ ih => exact T.feeds _ hj _ ih _ hμ

theorem Splits.mono {P} (splits : T.Splits j π P c) (le : c ≤ c') : T.Splits j π P c' :=
  splits.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans le⟩

/-- What a message does to the cost of a layer. The deficit grows by what it says about the map, and the entropy of the
label falls by at least what it says about any small image `A` of the row. -/
theorem ex_cost_le [Finite W] (reach : T.Reach j π c) (hj : j < p.m) (hμ : μ.support ⊆ T.maps j)
    (small : finrank F W ≤ p.D ^ 5) {A : _ →ₗ[F] W} (kills : T.Θ (j + 1) ≤ LinearMap.ker A) (Γ : Law ι)
    (μ' : ι → T.RandomMap j) (π' : ι → T.Joint j) (mix : (Γ.bind fun i => carry (μ' i) (π' i)) = carry μ π) :
    Γ.ex (fun i => T.cost j (μ' i) (π' i)) ≤ T.cost j μ π + (μ.entropy - Γ.ex fun i => (μ' i).entropy) / T.dim j -
      (1 - p.α) * (topEntropy (carry μ π) A - Γ.ex fun i => topEntropy (carry (μ' i) (π' i)) A) + p.ξ := by
  obtain ⟨α_pos, α_le, -⟩ := p.α_spec
  have learns := topEntropy_sub_ex_le A (label (T.list (j + 1)) (T.Θ (j + 1))) Γ fun i => carry (μ' i) (π' i)
  rw [mix] at learns
  have read := condEntropy_given_label_le small (T.misses _ hj _ (reach.down hj hμ).mem_rows) kills
  simp only [cost, deficit, sub_div, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_div_const]
  linarith only [mul_le_mul_of_nonneg_left (learns.trans (add_le_add le_rfl read)) (by linarith only [α_le] : 0 ≤ 1 - p.α),
    mul_pos α_pos p.ξ_pos]

variable [Finite F]

/-- A map cannot have more entropy than its labels allow. So a deficit is never fully repaid by the labels. -/
theorem Coherent.deficit_le_cost (coherent : T.Coherent) (reach : T.Reach j π c) (hj : j < p.m)
    (hμ : μ.support ⊆ T.maps j) : p.α * T.deficit j μ ≤ T.cost j μ π := by
  have rare : (p.D : ℝ)⁻¹ ^ 40 ≤ (p.D : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (p.inv_D_le.trans (by norm_num)) (by decide)
  have large : p.D ^ 4 ≤ T.dim j := (Nat.pow_le_pow_right p.D_pos (by decide)).trans (coherent.large j hj.le)
  have K_pos : (0 : ℝ) < T.dim j := Nat.cast_pos.2 ((pow_pos p.D_pos _).trans_le large)
  have lower := (T.spread j hj).le_entropy_modulo hμ
    ((Nat.mul_le_mul_right _ (T.excess _ hj)).trans (coherent.excess_small _ hj))
  have upper := entropy_le_of_lists (T.flat j hj.le _ reach.mem_rows) (by simpa using large) (T.short j hj.le)
    (T.short _ hj) ((T.misses j hj.le _ reach.mem_rows).trans rare) μ
    (fun ψ hψ => (T.misses _ hj _ (T.feeds j hj _ reach.mem_rows (Law.pure ψ) (by simpa using hμ hψ))).trans rare)
    (T.Θ (j + 1))
  rw [finrank_fin_fun] at upper
  have labels : h - 1 - topEntropy (carry μ π) (label (T.list (j + 1)) (T.Θ (j + 1))) ≤ T.deficit j μ := by
    rw [deficit, le_div_iff₀ K_pos]
    linarith only [lower, upper,
      mul_le_mul_of_nonneg_left (ex_entropy_le_topEntropy μ π (label (T.list (j + 1)) (T.Θ (j + 1)))) K_pos.le]
  rw [cost]
  linarith only [mul_le_mul_of_nonneg_left labels (by linarith only [p.α_spec.2.1] : 0 ≤ 1 - p.α)]

theorem Coherent.cost_nonneg (coherent : T.Coherent) (reach : T.Reach j π c) (hj : j < p.m)
    (hμ : μ.support ⊆ T.maps j) : 0 ≤ T.cost j μ π :=
  (mul_nonneg p.α_spec.1.le (div_nonneg (sub_nonneg.2 (μ.entropy_le_logb_card_of_subset hμ)) (Nat.cast_nonneg _))).trans
    (coherent.deficit_le_cost reach hj hμ)

theorem Reach.nonneg (reach : T.Reach j π c) (coherent : T.Coherent) : 0 ≤ c := by
  induction reach with
  | top => exact le_rfl
  | down reach hj hμ ih => exact add_nonneg ih (coherent.cost_nonneg reach hj hμ)

/-- There is a nearly cheapest way to the bottom. It costs no more than the uniform distributions do. -/
theorem Coherent.exists_optimal (coherent : T.Coherent) (h_le : h ≤ f) : ∃ π c, T.Optimal p.m π c := by
  have uniform (j) (hj : j ≤ p.m) : ∃ π c, T.Reach j π c ∧ c ≤ j * (f - h + 1) := by
    induction j with
    | zero => exact ⟨_, _, .top T.top.choose_spec, by simp⟩
    | succ j ih =>
      obtain ⟨π, c, reach, cheap⟩ := ih (by omega)
      obtain ⟨α_pos, α_le, -⟩ := p.α_spec
      have next := reach.down (μ := unifOn _ (T.spread j hj).nonempty) hj (by simp)
      have labels := (topEntropy_le_entropy _ _).trans (T.entropy _ hj _ next.mem_rows)
      refine ⟨_, _, next, ?_⟩
      rw [cost, deficit, Law.entropy_unifOn, sub_self, zero_div, Nat.cast_succ]
      linarith only [cheap, mul_le_mul_of_nonneg_left labels (by linarith only [α_le] : 0 ≤ 1 - p.α),
        mul_le_mul_of_nonneg_left h_le α_pos.le, α_pos]
  obtain ⟨π₀, c₀, reach₀, cheap₀⟩ := uniform _ le_rfl
  obtain ⟨c₁, ⟨π₁, reach₁⟩, near⟩ := Real.lt_sInf_add_pos (s := {c | ∃ π, T.Reach p.m π c}) ⟨c₀, π₀, reach₀⟩ p.ξ_pos
  have least {π P c'} (splits : T.Splits p.m π P c') : c₁ ≤ c' + p.ξ := by
    obtain ⟨Γ, parts, -, mean⟩ := splits
    refine near.le.trans (add_le_add ((Γ.const_le_ex_support fun x hx => ?_).trans mean) le_rfl)
    exact csInf_le ⟨0, fun c ⟨_, reach⟩ => reach.nonneg coherent⟩ ⟨x.1, (parts x hx).1⟩
  rcases le_total c₀ c₁ with le | le
  · exact ⟨π₀, c₀, reach₀, cheap₀, fun splits => le.trans (least splits)⟩
  · exact ⟨π₁, c₁, reach₁, le.trans cheap₀, least⟩

/-- The upper part of a cheapest way down is itself cheapest, since a message only lowers the entropy further down. -/
theorem Optimal.above (optimal : T.Optimal (j + 1) (carry μ π) (c + T.cost j μ π)) (coherent : T.Coherent)
    (reach : T.Reach j π c) (hj : j < p.m) (hμ : μ.support ⊆ T.maps j) : T.Optimal j π c := by
  refine ⟨reach, by linarith [optimal.cheap, coherent.cost_nonneg reach hj hμ], ?_⟩
  rintro P c' ⟨Γ, parts, mix, mean⟩
  have mix' : (Γ.bind fun x => carry μ x.1) = carry μ π := by rw [bind_carry_right, mix]
  have concave : Γ.ex (fun x => T.cost j μ x.1) ≤ T.cost j μ π := by
    have : 0 ≤ 1 - p.α := by linarith [p.α_spec.2.1]
    simp only [cost, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    gcongr
    exact mix' ▸ ex_topEntropy_le _ Γ _
  have splits : T.Splits (j + 1) (carry μ π) (fun _ => True) (c' + T.cost j μ π) := by
    refine ⟨Γ.map fun x => (carry μ x.1, x.2 + T.cost j μ x.1), fun y hy => ?_, mix',
      (Γ.ex_add _ _).trans_le (add_le_add mean concave)⟩
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
    exact ⟨(parts x hx).1.down hj hμ, trivial⟩
  linarith [optimal.least splits]

end Tower

end RandomShortening
