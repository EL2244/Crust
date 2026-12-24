import ShortCollisions.Runs.Exploration

/-!
# The offline runs and the online run

What takes the place of the advice is an event about `S T` offline queries, of probability at least `exp (-S L)`. The oracle is
conditioned on it; the paper writes `Pr*` for this law. It is dense, and every edge that the offline runs have not queried is
still uniform.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V I α : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

/-- The query of `A` at time `t` asks for an edge that `A` has not queried before. -/
def Model.NewAt (M : Model Ω Q R V) (A : Strategy Q R α) (F : Ω) (t : ℕ) : Prop :=
  ∀ i < t, ¬M.SameEdge F (A.query (M.answer F) i) (A.query (M.answer F) t)

variable {M : Model Ω Q R V} {A : Strategy Q R α} {F F' : Ω} {i t : ℕ}

theorem Model.newAt_congr (h : A.view (M.answer F') t = A.view (M.answer F) t) (le : i ≤ t) : M.NewAt A F' i ↔ M.NewAt A F i :=
  forall₂_congr fun j lt => by
    rw [Strategy.query_eq h le, Strategy.query_eq h (lt.le.trans le),
      Model.sameEdge_congr (Strategy.view_eq_iff.1 h j (lt.trans_le le))]

theorem Model.exists_newAt (M : Model Ω Q R V) (A : Strategy Q R α) (F : Ω) (t : ℕ) :
    ∃ i ≤ t, M.NewAt A F i ∧ M.SameEdge F (A.query (M.answer F) i) (A.query (M.answer F) t) := by
  obtain ⟨i, first⟩ :=
    exists_minimal_of_wellFoundedLT (fun i => M.SameEdge F (A.query (M.answer F) i) (A.query (M.answer F) t)) ⟨t, .refl _ _⟩
  exact ⟨i, first.le (.refl _ _), fun _ lt same => first.not_lt (same.trans first.prop) lt, first.prop⟩

namespace Exploration
variable (E : Exploration M I)

/-- The query of `A` at time `t` is an online query: neither `E` nor `A` has queried its edge before. -/
def Online (A : Strategy Q R α) (F : Ω) (t : ℕ) : Prop := ¬E.Reveals F (A.query (M.answer F) t) ∧ M.NewAt A F t

theorem Same.online_iff {E : Exploration M I} (same : E.Same F F') (h : A.view (M.answer F') t = A.view (M.answer F) t)
    (le : i ≤ t) : E.Online A F' i ↔ E.Online A F i := by
  rw [Online, Online, Strategy.query_eq h le, same.reveals_iff, Model.newAt_congr h le]

/-- The law of the oracle given that the transcript is that of `F`. -/
def given (F : Ω) : Law Ω := (unif Ω).cond (E.Same F)

theorem pr_same_pos (F : Ω) : 0 < (unif Ω).pr (E.Same F) := pr_unif_pos ⟨F, fun _ => rfl⟩

theorem mem_support_given : F' ∈ (E.given F).support ↔ E.Same F F' := by
  simp [given, Law.mem_support_cond (E.pr_same_pos F), mem_support_unif]

theorem determines_given : E.Determines E.given := fun _ _ h =>
  congrArg (unif Ω).cond ((classes_eq_iff E.same_equivalence _ _).2 h)

/-- The law of total expectation. -/
theorem ex_mul_given {φ : Ω → ℝ} (known : E.Determines φ) (f : Ω → ℝ) :
    ((unif Ω).ex fun F => φ F * (E.given F).ex f) = (unif Ω).ex fun F => φ F * f F := by
  have total := congrArg (Law.ex · fun F => φ F * f F) ((unif Ω).map_bind_cond E.Same)
  simp only [Law.ex_bind, Law.ex_map, classes_eq_iff E.same_equivalence] at total
  refine Eq.trans (Law.ex_congr _ fun F => ?_) total
  rw [← Law.ex_const_mul]
  exact Law.ex_congr_support _ fun F' h => by rw [known F F' (E.mem_support_given.1 h)]

end Exploration

/-- `S` offline runs of `T` queries each, and an event about their transcript that is not too unlikely. -/
structure Offline (M : Model Ω Q R V) (S T : ℕ) (L : ℝ) where
  runs : Exploration M (Fin S × Fin T)
  Lucky : Ω → Prop
  determined : runs.Determines Lucky
  likely : exp (-(S * L)) ≤ (unif Ω).pr Lucky

namespace Offline
variable {S T : ℕ} {L : ℝ} (off : Offline M S T L)

/-- The oracle, conditioned on the event. -/
def law : Law Ω := (unif Ω).cond off.Lucky

theorem pos : 0 < (unif Ω).pr off.Lucky := (exp_pos _).trans_le off.likely

theorem lucky_of_mem (h : F ∈ off.law.support) : off.Lucky F := ((Law.mem_support_cond off.pos).1 h).2

theorem ex_law (φ : Ω → ℝ) : off.law.ex φ = ((unif Ω).ex fun F => ind (off.Lucky F) * φ F) / (unif Ω).pr off.Lucky := by
  classical
  rw [law, Law.ex_cond off.pos]
  simp [ind_eq_ite]

/-- The paper's property (Density). -/
theorem dense : Dense off.law (S * L) := dense_cond off.likely

/-- The paper's property (Uniformity): drawing the oracle again, given the offline transcript, does not change its law. -/
theorem ex_given (f : Ω → ℝ) : (off.law.ex fun F => (off.runs.given F).ex f) = off.law.ex f := by
  rw [ex_law, ex_law, off.runs.ex_mul_given fun F F' h => congrArg ind (off.determined F F' h)]

/-- The answer to an online query is nearly uniform, given the offline transcript and the view. -/
theorem ex_online_le (few : 2 * (M.excluded * (S * T + t)) ≤ card R) (A : Strategy Q R α) (g : Ω → R → ℝ) (nonneg : ∀ F r, 0 ≤ g F r)
    (known : ∀ F F', off.runs.Same F F' → A.view (M.answer F') t = A.view (M.answer F) t → g F' = g F) :
    (off.law.ex fun F => ind (off.runs.Online A F t) * g F (M.answer F (A.query (M.answer F) t))) ≤
      2 * off.law.ex fun F => (unif R).ex (g F) := by
  classical
  rw [ex_law, ex_law, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ off.pos.le
  refine (M.ex_fresh_le (fun F => Finset.univ.image (off.runs.query F) ∪ (Finset.range t).image (A.query (M.answer F)))
    (fun F => A.query (M.answer F) t) (fun F r => ind (off.Lucky F) * (ind (off.runs.Online A F t) * g F r)) few (fun F => ?_)
    (fun F r => mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (nonneg F r))) (fun F F' h => ?_) ?_).trans ?_
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  · have same : off.runs.Same F F' := fun j => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have view : A.view (M.answer F') t = A.view (M.answer F) t := Strategy.view_eq_iff.2 fun i lt =>
      h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 lt)))
    refine ⟨?_, Strategy.query_eq view le_rfl, ?_⟩
    · rw [funext same.query_eq, Finset.image_congr fun i hi => Strategy.query_eq view (Finset.mem_range.1 hi).le]
    · simp only [off.determined F F' same, same.online_iff view le_rfl, known F F' same view]
  · intro F r k hk same
    have old : ¬off.runs.Online A F t := fun online => by
      rcases Finset.mem_union.1 hk with hk | hk <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exacts [online.1 ⟨j, same⟩, online.2 j (Finset.mem_range.1 hj) same]
    simp [old]
  · refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun F => ?_) (by norm_num)
    rw [Law.ex_const_mul]
    exact ind_mul_le_ind_mul fun _ => Law.ex_mono _ fun r => ind_mul_le _ (nonneg F r)

/-- The same for events. -/
theorem pr_online_le (few : 2 * (M.excluded * (S * T + t)) ≤ card R) (A : Strategy Q R α) (target : Ω → R → Prop)
    (known : ∀ F F', off.runs.Same F F' → A.view (M.answer F') t = A.view (M.answer F) t → target F' = target F) :
    (off.law.pr fun F => off.runs.Online A F t ∧ target F (M.answer F (A.query (M.answer F) t))) ≤
      2 * off.law.ex fun F => (unif R).pr (target F) := by
  simpa only [← ind_and, ex_ind] using off.ex_online_le few A (fun F r => ind (target F r)) (fun _ _ => ind_nonneg _)
    fun F F' same view => by simp only [known F F' same view]

end Offline
end ShortCollisions
