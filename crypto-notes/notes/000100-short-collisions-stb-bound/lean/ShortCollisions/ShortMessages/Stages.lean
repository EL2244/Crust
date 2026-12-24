import ShortCollisions.ShortMessages.Branching
import ShortCollisions.ShortMessages.HittingSets

/-!
# Adding the runs in stages

If the first `r'` runs have no funnels after a few deletions, then neither have the first `r`. An edge that the first `r'` runs miss is
shared by only about `r / r'` runs, so the hitting set lemma applies: once to the meetings, and once to the landings.
-/

noncomputable section
namespace ShortCollisions.MD.Short
open Real Fintype

/-- What a stage needs of its parameters, to go from `A` to `A'` ancestors with predictions of `n` meetings and of `k` landings. -/
structure StageBounds (N : ℝ) (r T B n k : ℕ) (A A' : ℝ) : Prop where
  meetings_pos : 1 ≤ n
  landings_pos : 1 ≤ k
  birthday : 40 * (T : ℝ) ^ 2 ≤ N
  sparse : 4 * (r * T) * A ^ 2 ≤ N
  meetings_rare : (r : ℝ) ^ 2 ≤ 2 ^ n
  growth : (1 + 2 * n * k ^ 2) * ((B + 1) * A) ≤ A'
  landings_rare : N * (r * T * (2 * (A' / N))) ^ k ≤ 1

/-- The number of edges that the stage deletes. -/
def stageCost (n k : ℕ) (ν L z : ℝ) : ℝ :=
  loss 2 (n * 2) ν * (z + 3) + loss k k ν * (z + 3 + L * (loss 2 (n * 2) ν * (z + 3)))

variable {V Block α : Type} [Fintype V] [Nonempty V] [Fintype Block] {r r' T B n k : ℕ} {A A' ν L c x δ : ℝ}

/-- **One stage.** If no recent edge is widely shared, then almost surely `stageCost` deletions leave no vertex with more than `A'`
ancestors. -/
theorem Stage.OldGraph.pr_funnel {st : Stage V Block α r T} (G : st.OldGraph B A) (bounds : StageBounds (card V) r T B n k A A')
    (hν : 1 ≤ ν) (hL : 0 ≤ L) (small : card (V × Block) ≤ exp L) (z : ℝ) :
    ((unif (V × Block → V)).pr fun H => st.SharedBy H ν ∧
      ¬∃ X, count X ≤ stageCost n k ν L z ∧ FewAncestors H (G.add X (fun _ => True) H) B A') ≤ 2 * exp (-z) := by
  have : Nonempty (Fin n) := ⟨⟨0, bounds.meetings_pos⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, bounds.landings_pos⟩⟩
  have hA : 0 ≤ A := (count_nonneg _).trans (G.few (Classical.arbitrary _) (Classical.arbitrary V))
  have hA' : 0 ≤ A' := le_trans (by positivity) bounds.growth
  have meetings := Stage.pr_no_hitting_set (fun _ => G.meetings n)
    (fun _ => G.meetings_weight bounds.birthday bounds.sparse bounds.meetings_rare) one_le_two hν small z
  have landings := Stage.pr_no_hitting_set (G.landings k hA') (fun X => (G.landings_weight hA' X).le.trans bounds.landings_rare)
    bounds.landings_pos hν small z
  refine (Law.pr_le_add _ fun H ⟨shared, funnel⟩ => ?_).trans ((add_le_add meetings landings).trans (two_mul _).ge)
  by_contra spoiled
  simp only [shared, true_and, not_or, not_exists_not] at spoiled
  -- Spoil the meetings with `X`, and then the landings in what is left with `X'`.
  obtain ⟨X, hits, size⟩ := spoiled.1 fun _ => False
  obtain ⟨X', hits', size'⟩ := spoiled.2 X
  refine funnel ⟨fun x => X x ∨ X' x, ?_,
    Stage.OldGraph.all_runs (fun Γ few => (Stage.OldGraph.few_runs hits Γ few).mono (fun _ h => h) bounds.growth) hits'⟩
  simp only [count_false, mul_zero, add_zero, card_prod, card_fin, card_bool] at size size'
  have : 0 ≤ loss k k ν := by unfold loss; positivity
  exact (count_le_add fun _ h => h).trans (add_le_add size (size'.trans (by gcongr)))

variable (V Block) in
/-- Except with probability `δ`, or if some shared edge is not seen early, the graph of any `r` runs has `x` edges without which no
vertex has more than `A` ancestors. -/
def Thinnable (r T B : ℕ) (c x A δ : ℝ) : Prop := ∀ (α : Type) (runs : Fin r → Strategy (V × Block) V α),
  ((unif (V × Block → V)).pr fun H => (∀ e, SeenEarly c fun ρ => (runs ρ).Asks H T e) ∧
    ¬∃ X, count X ≤ x ∧ FewAncestors H (fun e => edges runs T H e ∧ ¬X e) B A) ≤ δ

theorem Thinnable.mono {x' δ' : ℝ} (h : Thinnable V Block r T B c x A δ) (hx : x ≤ x') (hA : A ≤ A') (hδ : δ ≤ δ') :
    Thinnable V Block r T B c x' A' δ' := fun α runs =>
  le_trans (Law.pr_mono _ fun _ => And.imp_right (mt (Exists.imp fun _ h => ⟨h.1.trans hx, h.2.mono (fun _ h => h) hA⟩)))
    ((h α runs).trans hδ)

theorem thinnable_zero (hx : 0 ≤ x) (hA : 1 ≤ A) (hδ : 0 ≤ δ) : Thinnable V Block 0 T B c x A δ := fun _ _ =>
  (Law.pr_eq_zero _ fun _ h =>
    h.2 ⟨fun _ => False, by simpa using hx, fewAncestors_of_no_edges (fun _ ⟨⟨ρ, _⟩, _⟩ => ρ.elim0) hA⟩).trans_le hδ

theorem seenEarly_prefix {has : Fin r → Prop} (h : SeenEarly c has) (le : r' ≤ r) : SeenEarly c fun ρ => has (Fin.castLE le ρ) := by
  intro a b hb none
  by_cases hab : a ≤ r'
  · refine le_trans ?_ (h a b (hb.trans le) fun ρ lt => none ⟨ρ, lt.trans_le hab⟩ lt)
    exact mul_le_mul_of_nonneg_left
      (count_le_of_inj (Fin.castLE le) (fun _ h => h) fun _ _ _ _ e => Fin.castLE_injective le e) (by positivity)
  · rw [count_eq_zero fun ρ h => none ρ (by omega) h.2, mul_zero]
    exact le_trans (mul_nonneg (by positivity) (count_nonneg _)) (h 0 b (hb.trans le) fun _ lt => (Nat.not_lt_zero _ lt).elim)

/-- The deletions among the old edges can be chosen as a function of the old edges. -/
theorem Stage.exists_oldGraph (st : Stage V Block α r T) (hA : 1 ≤ A) (x : ℝ) : ∃ G : st.OldGraph B A, ∀ H,
    (∃ X, count X ≤ x ∧ FewAncestors H (fun e => st.Old H e ∧ ¬X e) B A) →
      ∃ X, count X ≤ x ∧ ∀ e, st.Old H e → ¬X e → G.kept H e := by
  let thins (H : V × Block → V) (X : V × Block → Prop) : Prop := count X ≤ x ∧ FewAncestors H (fun e => st.Old H e ∧ ¬X e) B A
  refine ⟨⟨fun H e => (∃ X, thins H X) ∧ st.Old H e ∧ ¬Classical.epsilon (thins H) e, fun _ _ h => h.2.1, fun H H' agree => ?_,
    fun H => ?_⟩, fun H (some : ∃ X, thins H X) => ⟨_, (Classical.epsilon_spec some).1, fun e old kept => ⟨some, old, kept⟩⟩⟩
  · have same : thins H' = thins H := funext fun X => by
      simp only [thins, FewAncestors, Stage.old_congr agree,
        reaches_congr (H := H) (H' := H') (G := fun e => st.Old H e ∧ ¬X e) fun e h => agree e h.1]
    simp only [same, Stage.old_congr agree]
  · by_cases some : ∃ X, thins H X
    · exact (Classical.epsilon_spec some).2.mono (fun _ h => h.2) le_rfl
    · exact fewAncestors_of_no_edges (fun _ h => some h.1) hA

/-- **The induction step**, from `r'` runs to `r`. -/
theorem Thinnable.step (h : Thinnable V Block r' T B c x A δ) (le : r' ≤ r) (hA : 1 ≤ A)
    (bounds : StageBounds (card V) r T B n k A A') (hν : 1 ≤ ν) (ratio : c * r ≤ (r' + 1) * ν) (hL : 0 ≤ L)
    (small : card (V × Block) ≤ exp L) (z : ℝ) : Thinnable V Block r T B c (x + stageCost n k ν L z) A' (δ + 2 * exp (-z)) := by
  intro α runs
  let st : Stage V Block α r T := ⟨runs, r'⟩
  obtain ⟨G, thinned⟩ := st.exists_oldGraph (B := B) hA x
  refine (Law.pr_le_add _ fun H ⟨early, funnel⟩ => ?_).trans
    (add_le_add (h α fun ρ => runs (Fin.castLE le ρ)) (G.pr_funnel bounds hν hL small z))
  -- A recent edge was not seen early, so few runs share it.
  have shared : st.SharedBy H ν := fun e recent => le_of_mul_le_mul_left (a := (r' + 1 : ℝ))
    (by simpa using (early e r' r le_rfl fun ρ old asks => recent ⟨ρ, old, asks⟩).trans ratio) (by positivity)
  refine or_iff_not_imp_right.2 fun extended => ⟨fun e => seenEarly_prefix (early e) le, fun ⟨X₀, size₀, few₀⟩ => ?_⟩
  obtain ⟨X, size, kept⟩ := thinned H ⟨X₀, size₀, few₀.mono (fun e ⟨⟨ρ, old, asks⟩, h⟩ => ⟨⟨⟨ρ, old⟩, asks⟩, h⟩) le_rfl⟩
  refine extended ⟨shared, fun ⟨X', size', few⟩ =>
    funnel ⟨fun e => X e ∨ X' e, (count_le_add fun _ h => h).trans (add_le_add size size'), few.mono ?_ le_rfl⟩⟩
  rintro e ⟨⟨ρ, asks⟩, undeleted⟩
  exact (em (st.Old H e)).imp (fun old => kept e old fun h => undeleted (.inl h))
    fun recent => ⟨recent, fun h => undeleted (.inr h), ρ, trivial, asks⟩

end ShortCollisions.MD.Short
