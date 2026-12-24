import ShortCollisions.Runs.Counting

/-!
# Accepting sets greedily

One lucky edge can complete a huge number of merge trees, so their number has no good tail. We therefore count only the trees that
a greedy rule accepts. Each has a weight, and it is accepted when it is completed, unless one of its edges already carries a load
of one or the budget is used up. The rule never looks ahead, so a gambler can follow it. The weight of a tree with `i` edges plays
the part of the paper's `1 / βᵢ`.
-/

noncomputable section
namespace ShortCollisions.Deletion

/-- A weight for each number of edges, and a budget. A set of `h` edges has full weight. -/
structure Weights where
  h : ℕ
  weight : ℕ → ℝ
  budget : ℝ
  h_pos : 1 ≤ h
  nonneg : ∀ i, 0 ≤ weight i
  le_one : ∀ i, weight i ≤ 1
  full : weight h = 1
  one_le_budget : 1 ≤ budget

namespace Weights
variable {B D ι : Type} [Fintype B] [Fintype D] [Fintype ι] (W : Weights) {A A' A'' : B × Finset D → Prop} {σ τ : B × Finset D}

/-- The weight of a family. -/
def total (A : B × Finset D → Prop) : ℝ := ∑ σ, ind (A σ) * W.weight σ.2.card

/-- The weight of the members that contain the edge `d`. -/
def load (A : B × Finset D → Prop) (d : D) : ℝ := W.total fun σ => A σ ∧ d ∈ σ.2

/-- There is room in the family for the edges `E`. -/
def Fits (A : B × Finset D → Prop) (E : Finset D) : Prop := W.total A < W.budget ∧ ∀ d ∈ E, W.load A d < 1

/-- The family has overshot each limit by at most one member. -/
def Capped (A : B × Finset D → Prop) : Prop := W.total A ≤ W.budget + 1 ∧ ∀ d, W.load A d ≤ 2

theorem total_nonneg (A : B × Finset D → Prop) : 0 ≤ W.total A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (W.nonneg _)

theorem total_eq_zero (h : ∀ σ, ¬A σ) : W.total A = 0 := Finset.sum_eq_zero fun σ _ => by rw [ind_of_not (h σ), zero_mul]

theorem total_single (σ : B × Finset D) : W.total (· = σ) = W.weight σ.2.card := by classical simp [total, ind_eq_ite]

theorem total_mono (h : ∀ σ, A σ → A' σ) : W.total A ≤ W.total A' :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (ind_mono (h σ)) (W.nonneg _)

theorem total_le_add (h : ∀ σ, A σ → A' σ ∨ A'' σ) : W.total A ≤ W.total A' + W.total A'' := by
  simp only [total, ← Finset.sum_add_distrib, ← add_mul]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (ind_le_add (h σ)) (W.nonneg _)

theorem sum_total (A : ι → B × Finset D → Prop) : ∑ i, W.total (A i) = ∑ σ, count (A · σ) * W.weight σ.2.card := by
  simp only [total, count, Finset.sum_mul]
  exact Finset.sum_comm

theorem total_le_sum {A' : ι → B × Finset D → Prop} (h : ∀ σ, A σ → ∃ i, A' i σ) : W.total A ≤ ∑ i, W.total (A' i) := by
  rw [sum_total]
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ((ind_mono (h σ)).trans (ind_exists_le _)) (W.nonneg _)

theorem sum_total_le {r : ι → B × Finset D → Prop} {k : ℝ} (h : ∀ σ, A σ → count (r · σ) ≤ k) :
    ∑ i, W.total (fun σ => A σ ∧ r i σ) ≤ k * W.total A := by
  rw [sum_total, total, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : A σ
  · simpa [hσ] using mul_le_mul_of_nonneg_right (h σ hσ) (W.nonneg σ.2.card)
  · simp [hσ]

/-- A family whose members are each joined from two others. -/
theorem total_le_mul {c : ℝ} (hc : 0 ≤ c) (join : B × Finset D → B × Finset D → B × Finset D)
    (h : ∀ σ, A σ → ∃ σ' σ'', A' σ' ∧ A'' σ'' ∧ σ = join σ' σ'' ∧
      W.weight σ.2.card ≤ c * (W.weight σ'.2.card * W.weight σ''.2.card)) : W.total A ≤ c * (W.total A' * W.total A'') := by
  let part (x : (B × Finset D) × B × Finset D) : ℝ :=
    c * (ind (A' x.1) * W.weight x.1.2.card * (ind (A'' x.2) * W.weight x.2.2.card))
  have nonneg (σ x) : 0 ≤ ind (σ = join x.1 x.2) * part x := mul_nonneg (ind_nonneg _)
    (mul_nonneg hc (mul_nonneg (mul_nonneg (ind_nonneg _) (W.nonneg _)) (mul_nonneg (ind_nonneg _) (W.nonneg _))))
  calc W.total A ≤ ∑ σ, ∑ x, ind (σ = join x.1 x.2) * part x := Finset.sum_le_sum fun σ _ => by
        by_cases hσ : A σ
        · obtain ⟨σ', σ'', h', h'', e, le⟩ := h σ hσ
          refine le_trans ?_ (Finset.single_le_sum (fun x _ => nonneg σ x) (Finset.mem_univ (σ', σ'')))
          simpa only [part, ind_of hσ, ind_of e, ind_of h', ind_of h'', one_mul] using le
        · rw [ind_of_not hσ, zero_mul]
          exact Finset.sum_nonneg fun x _ => nonneg σ x
    _ = ∑ x, part x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, ← count, count_eq, one_mul]
    _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type, total, total, Finset.sum_mul_sum]

/-- A light family saturates few edges. -/
theorem count_saturated (small : ∀ σ, A σ → σ.2.card ≤ W.h) : (count fun d => 1 ≤ W.load A d) ≤ W.h * W.total A :=
  (Finset.sum_le_sum fun _ _ => ind_le (W.total_nonneg _) id).trans
    (W.sum_total_le (r := fun d σ => d ∈ σ.2) fun σ hσ => (count_mem σ.2).le.trans (Nat.cast_le.2 (small σ hσ)))

variable {W}

/-- Few edges meet only a light part of a capped family. -/
theorem Capped.total_meeting (capped : W.Capped A) (Y : D → Prop) : (W.total fun σ => A σ ∧ ∃ d ∈ σ.2, Y d) ≤ 2 * count Y := by
  rw [count, Finset.mul_sum]
  refine (W.total_le_sum (A' := fun d σ => Y d ∧ A σ ∧ d ∈ σ.2) fun σ ⟨hσ, d, hd, y⟩ => ⟨d, y, hσ, hd⟩).trans
    (Finset.sum_le_sum fun d _ => ?_)
  by_cases y : Y d
  · rw [ind_of y, mul_one]
    exact (W.total_mono fun _ h => h.2).trans (capped.2 d)
  · rw [W.total_eq_zero fun _ h => y h.1, ind_of_not y, mul_zero]

theorem Fits.mono {E E' : Finset D} (fits : W.Fits A E) (fewer : ∀ σ, A' σ → A σ) (sub : E' ⊆ E) : W.Fits A' E' :=
  ⟨(W.total_mono fewer).trans_lt fits.1,
    fun d hd => (W.total_mono fun σ h => ⟨fewer σ h.1, h.2⟩).trans_lt (fits.2 d (sub hd))⟩

theorem Capped.insert (capped : W.Capped A) (fits : W.Fits A σ.2) : W.Capped fun τ => A τ ∨ τ = σ := by
  have one : W.total (· = σ) ≤ 1 := (W.total_single σ).le.trans (W.le_one _)
  refine ⟨(W.total_le_add fun _ h => h).trans (add_le_add fits.1.le one), fun d => ?_⟩
  by_cases hd : d ∈ σ.2
  · exact ((W.total_le_add fun _ h => h.1.imp_left (⟨·, h.2⟩)).trans (add_le_add (fits.2 d hd).le one)).trans (by norm_num)
  · exact (W.total_mono fun τ h => ⟨h.1.resolve_right fun e => hd (e ▸ h.2), h.2⟩).trans (capped.2 d)

variable (W)

/-! ## The greedy rule -/

/-- One round: as many of the newcomers `K` are added as fit. -/
theorem exists_round (A K : B × Finset D → Prop) : ∃ A' : B × Finset D → Prop, (∀ σ, A σ → A' σ) ∧ (W.Capped A → W.Capped A') ∧
    (∀ σ, A' σ → A σ ∨ K σ ∧ W.Fits A σ.2) ∧ ∀ σ ∈ Finset.univ, K σ → W.Fits A' σ.2 → A' σ := by
  classical
  induction (Finset.univ : Finset (B × Finset D)) using Finset.induction_on with
  | empty => exact ⟨A, fun _ => id, id, fun _ => .inl, by simp⟩
  | insert σ s _ ih =>
    obtain ⟨A', grows, capped, source, maximal⟩ := ih
    by_cases take : K σ ∧ W.Fits A' σ.2
    · refine ⟨fun τ => A' τ ∨ τ = σ, fun τ h => .inl (grows τ h), fun h => (capped h).insert take.2, ?_, ?_⟩
      · rintro τ (h | rfl)
        exacts [source τ h, .inr ⟨take.1, take.2.mono grows subset_rfl⟩]
      · exact fun τ hτ k fits => (Finset.mem_insert.1 hτ).symm.imp_left (maximal τ · k (fits.mono (fun _ => .inl) subset_rfl))
    · refine ⟨A', grows, capped, source, fun τ hτ k fits => ?_⟩
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      exacts [(take ⟨k, fits⟩).elim, maximal τ hτ k fits]

variable (time : B × Finset D → ℕ) (present : B × Finset D → Prop)

/-- What has been accepted before round `n`. -/
def stage : ℕ → B × Finset D → Prop
  | 0 => fun _ => False
  | n + 1 => (W.exists_round (stage n) fun σ => present σ ∧ time σ = n).choose

/-- The members of `present` that are accepted, each in the round `time σ`. -/
def greedy (σ : B × Finset D) : Prop := W.stage time present (time σ + 1) σ

theorem stage_spec (n : ℕ) : let A := W.stage time present n; let A' := W.stage time present (n + 1)
    (∀ σ, A σ → A' σ) ∧ (W.Capped A → W.Capped A') ∧ (∀ σ, A' σ → A σ ∨ (present σ ∧ time σ = n) ∧ W.Fits A σ.2) ∧
      ∀ σ ∈ Finset.univ, present σ ∧ time σ = n → W.Fits A' σ.2 → A' σ :=
  (W.exists_round (W.stage time present n) fun σ => present σ ∧ time σ = n).choose_spec

theorem stage_iff (n : ℕ) (σ : B × Finset D) : W.stage time present n σ ↔ W.greedy time present σ ∧ time σ < n := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    obtain ⟨grows, -, source, -⟩ := W.stage_spec time present n
    by_cases now : time σ = n
    · simp [greedy, now]
    · exact ⟨fun h => (ih.1 ((source σ h).resolve_right fun h => now h.1.2)).imp_right (by omega),
        fun h => grows σ (ih.2 (h.imp_right (by omega)))⟩

theorem greedy_capped : W.Capped (W.greedy time present) := by
  have all (n) : W.Capped (W.stage time present n) := by
    induction n with
    | zero =>
      exact ⟨(W.total_eq_zero fun _ => id).le.trans (by linarith [W.one_le_budget]),
        fun _ => (W.total_eq_zero fun _ h => h.1).le.trans (by norm_num)⟩
    | succ n ih => exact (W.stage_spec time present n).2.1 ih
  have last : W.stage time present (Finset.univ.sup time + 1) = W.greedy time present := funext fun σ => propext <|
    (W.stage_iff _ _ _ σ).trans (and_iff_left (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ σ))))
  exact last ▸ all _

variable {W time present}

theorem greedy_source (h : W.greedy time present σ) : present σ ∧ W.Fits (W.stage time present (time σ)) σ.2 :=
  (((W.stage_spec time present _).2.2.1 σ h).resolve_left fun h => lt_irrefl _ ((W.stage_iff _ _ _ _).1 h).2).imp_left (·.1)

/-- An accepted member fitted at all earlier times. -/
theorem greedy_fits (h : W.greedy time present σ) {n : ℕ} (lt : n < time σ) :
    W.Fits (fun τ => W.greedy time present τ ∧ time τ ≤ n) σ.2 :=
  (greedy_source h).2.mono (fun _ h => (W.stage_iff _ _ _ _).2 ⟨h.1, h.2.trans_lt lt⟩) subset_rfl

/-- A member that still fits after its round has been accepted. -/
theorem greedy_of_fits (h : present σ) {n : ℕ} (le : time σ ≤ n)
    (fits : W.Fits (fun τ => W.greedy time present τ ∧ time τ ≤ n) σ.2) : W.greedy time present σ :=
  (W.stage_spec time present _).2.2.2 σ (Finset.mem_univ σ) ⟨h, rfl⟩
    (fits.mono (fun _ h => ((W.stage_iff _ _ _ _).1 h).imp_right (by omega)) subset_rfl)

/-- The rule does not look ahead. -/
theorem greedy_congr {present' : B × Finset D → Prop} {n : ℕ} (same : ∀ τ, time τ ≤ n → (present' τ ↔ present τ)) :
    (fun σ => W.greedy time present' σ ∧ time σ ≤ n) = fun σ => W.greedy time present σ ∧ time σ ≤ n := by
  have stages (k) (le : k ≤ n + 1) : W.stage time present' k = W.stage time present k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have newcomers : (fun σ => present' σ ∧ time σ = k) = fun σ => present σ ∧ time σ = k :=
        funext fun σ => propext (and_congr_left fun e => same σ (by omega))
      exact congrArg₂ (fun A K => (W.exists_round A K).choose) (ih (by omega)) newcomers
  simp only [← Nat.lt_succ_iff, ← stage_iff, stages _ le_rfl]

end Weights
end ShortCollisions.Deletion
