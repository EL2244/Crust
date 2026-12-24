import SemiHonest.Deterministic.Rehearsal.Far

/-!
# Rehearsals, and one more cut

This is Section 8.7. The parties hold `m` rehearsals in parallel. If these cut off enough weight, they keep just enough of them.
Otherwise they hold them all, and if nobody objects, the sender of a revealing round says on which side of a random cut its input
lies. That cut is safe for the cells that reach it, because a cell that survives `m` rehearsals is close to those adjacent to it.
-/

noncomputable section
namespace SemiHonest.Deterministic.Setting
open Classical Finset DecisionList

variable {Z V M X Y O : Type} [Finite V] (s : Setting Z V M X Y O) {t m n : ℕ}

/-- A set of cells that one party can recognize, and that has a noticeable share of the weight but not most of it. -/
structure IsCut (side : X × Y → Prop) : Prop where
  own : ∃ i, ∀ e e', SameInput i e e' → (side e ↔ side e')
  large : s.τ ≤ s.ρ.pr side
  small : s.ρ.pr side ≤ 1 / 2

/-- In a revealing round no small piece holds nearly all of the weight, so small pieces can be sorted into two large groups. -/
theorem exists_group [Finite X] [Finite Y] (far : 3 * s.τ < s.spread t) {c : X × Y → X × Y}
    (small : ∀ e e', c e = c e' → s.distance t e e' ≤ s.τ) :
    ∃ group : X × Y → Prop, s.τ ≤ (s.ρ.pr fun e => group (c e)) ∧ (s.ρ.pr fun e => group (c e)) ≤ 1 / 2 := by
  have := Fintype.ofFinite (X × Y)
  have τ_le := s.τ_le
  by_cases! light : ∀ z, s.ρ.pr (c · = z) ≤ 1 / 4
  · obtain ⟨group, large, le⟩ := exists_subfamily s.ρ (fun z e => c e = z) s.τ_pos light univ
      (by rw [s.ρ.pr_eq_one fun e => ⟨c e, mem_univ _, rfl⟩]; linarith)
    exact ⟨fun x => ∃ z ∈ group, x = z, large, le.trans (by linarith)⟩
  obtain ⟨z, heavy⟩ := light
  rcases le_total (s.ρ.pr (c · = z)) (1 / 2) with le | ge
  · exact ⟨(· = z), by linarith, le⟩
  refine ⟨(¬· = z), ?_, by rw [Law.pr_not]; linarith⟩
  have : s.spread t ≤ s.ρ.ex fun e => s.ρ.ex fun e' => s.τ + (if ¬c e = z then 1 else 0) + if ¬c e' = z then 1 else 0 :=
    s.ρ.ex_mono fun e => s.ρ.ex_mono fun e' => by
      split_ifs with h h'
      · linarith [small e e' (h.trans h'.symm)]
      all_goals linarith [s.distance_le_one t e e', s.τ_pos]
  simp only [Law.ex_add, Law.ex_const, ← Law.pr_eq] at this
  linarith

/-- A random cut that seldom separates close inputs of the sender of a revealing round. -/
theorem exists_cut [Finite X] [Finite Y] (card : Nat.card (X × Y) ≤ 2 ^ n) (far : 3 * s.τ < s.spread t) :
    ∃ cut : Law (X × Y → Prop), (∀ side ∈ cut.support, s.IsCut side) ∧
      ∀ e e', (cut.pr fun side => ¬(side e ↔ side e')) ≤ (n + 1) * (s.distance t e e' / (s.τ / 2) + s.ζ) := by
  have := Fintype.ofFinite (X × Y)
  obtain ⟨pieces, small, separates⟩ :=
    exists_partition (s.pseudoMetric t) (Nat.card_eq_fintype_card.symm.trans_le card) s.τ_pos s.ζ_pos
  choose! group large le using fun c hc => s.exists_group far fun e e' => (small c hc e e').1
  refine ⟨pieces.map fun c e => group c (c e), fun side h => ?_,
    fun e e' => (pieces.pr_mono fun c differ same => differ (by simp only [same])).trans (separates e e')⟩
  obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 h
  exact ⟨⟨speaker t, fun e e' same => by simp only [(small c hc e e').2 (s.distance_eq_zero same)]⟩, large c hc, le c hc⟩

variable [Nonempty X] [Nonempty Y]

/-- The step for given public coins. It separates two cells only if a rehearsal does, or if the cut does and no rehearsal has
stopped. -/
theorem exists_outcome {w : Fin m → Run Z V M × ℝ} (coins : ∀ j, w j ∈ s.coins.support)
    {side : X × Y → Prop} (cut : s.IsCut side) :
    ∃ T : Communication.Protocol X Y Unit, T.cost ≤ s.R + 1 ∧ (∀ l, (s.ρ.pr fun e => T.transcript e.1 e.2 = l) ≤ 1 - s.τ) ∧
      ∀ e e' : X × Y, T.transcript e.1 e.2 ≠ T.transcript e'.1 e'.2 →
        (∃ j, (s.rehearsal (w j)).Separates s.R e e') ∨ (∀ j, ¬Stops s.R (s.rehearsal (w j)) e) ∧ ¬(side e ↔ side e') := by
  let stops (used : Finset (Fin m)) (e : X × Y) := ∃ j ∈ used, Stops s.R (s.rehearsal (w j)) e
  -- Choose the rehearsals to use, and whether to cut.
  obtain ⟨used, cuts, all, large, small⟩ : ∃ (used : Finset (Fin m)) (cuts : Prop), (cuts → used = univ) ∧
      s.τ ≤ (s.ρ.pr fun e => stops used e ∨ cuts ∧ side e) ∧ (s.ρ.pr fun e => stops used e ∨ cuts ∧ side e) ≤ s.τ + 1 / 2 := by
    rcases le_total s.τ (s.ρ.pr (stops univ)) with enough | thin
    · obtain ⟨used, large, small⟩ := exists_subfamily s.ρ _ s.τ_pos (fun j => s.pr_stops_le (coins j) s.R) univ enough
      refine ⟨used, False, False.elim, ?_⟩
      simp only [false_and, or_false]
      exact ⟨large, small.trans (by linarith)⟩
    · exact ⟨univ, True, fun _ => rfl, cut.large.trans (s.ρ.pr_mono fun e h => .inr ⟨trivial, h⟩),
        (s.ρ.pr_le_add fun e h => h.imp_right And.right).trans (add_le_add thin cut.small)⟩
  let I : DecisionList X Y := fun t e => if t < s.R then ∃ j ∈ used, s.rehearsal (w j) t e else cuts ∧ side e
  have early {t} (lt : t < s.R) (e) : I t e ↔ ∃ j ∈ used, s.rehearsal (w j) t e := by simp only [I, ite_eq_left lt]
  have last (e) : I s.R e ↔ cuts ∧ side e := by simp only [I, ite_eq_right (lt_irrefl _)]
  have stops_early (e) : Stops s.R I e ↔ stops used e :=
    ⟨fun ⟨t, lt, h⟩ => let ⟨j, hj, h⟩ := (early lt e).1 h; ⟨j, hj, t, lt, h⟩,
      fun ⟨j, hj, t, lt, h⟩ => ⟨t, lt, (early lt e).2 ⟨j, hj, h⟩⟩⟩
  obtain ⟨T, cost, separates⟩ := exists_protocol (s.R + 1) I fun t => by
    by_cases lt : t < s.R
    · exact ⟨speaker t, fun e e' same => by simp only [early lt, s.rehearsal_congr _ same]⟩
    · exact cut.own.imp fun i own e e' same => by simp only [I, ite_eq_right lt, own e e' same]
  refine ⟨T, cost, fun l => ?_, fun e e' differ => ?_⟩
  · -- A rectangle lies either within the strips or outside them.
    simp only [← stops_early, ← last, ← stops_succ] at large small
    by_cases inside : ∃ e : X × Y, T.transcript e.1 e.2 = l ∧ Stops (s.R + 1) I e
    · obtain ⟨e₀, rfl, h₀⟩ := inside
      refine (s.ρ.pr_mono fun e same => ?_).trans (small.trans (by linarith [s.τ_le]))
      exact (stops_iff_of_not_separates fun h => (separates e e₀).2 h same).2 h₀
    · refine (s.ρ.pr_mono (E' := fun e => ¬Stops (s.R + 1) I e) fun e same h => inside ⟨e, same, h⟩).trans ?_
      rw [Law.pr_not]
      linarith
  · rcases separates_succ.1 ((separates e e').1 differ) with ⟨t, lt, differ, first⟩ | ⟨differ, survives, -⟩
    · obtain ⟨j, hj, differ⟩ : ∃ j ∈ used, ¬(s.rehearsal (w j) t e ↔ s.rehearsal (w j) t e') := by
        contrapose! differ
        rw [early lt, early lt]
        exact exists_congr fun j => and_congr_right (differ j)
      exact .inl ⟨j, t, lt, differ, fun t' lt' => (first t' lt').imp
        (mt fun h => (early (lt'.trans lt) e).2 ⟨j, hj, h⟩) (mt fun h => (early (lt'.trans lt) e').2 ⟨j, hj, h⟩)⟩
    · rw [last, last] at differ
      have : cuts := by_contra fun h => differ (by simp only [h, false_and])
      exact .inr ⟨fun j h => survives ((stops_early e).2 ⟨j, all this ▸ mem_univ j, h⟩), fun h => differ (and_congr .rfl h)⟩

omit [Nonempty X] [Nonempty Y] in
/-- Either a cell is unlikely to survive `m` rehearsals, or it is close to the adjacent cells. -/
theorem survival_mul_distance_le {x : ℝ} (nonneg : 0 ≤ x) (pos : 0 < m) (many : 2 / m + 12 * s.ζ ≤ x ^ 2 * s.τ) (lt : t < s.R)
    {i : Bool} {e e' : X × Y} (adjacent : Adjacent s.dom s.f i e e') :
    (1 - s.objectionRate e) ^ m * s.distance t e e' ≤ 7 * s.ζ + x := by
  have ζ_pos := s.ζ_pos
  obtain rfl | rfl := i.eq_or_eq_not (speaker t)
  · rw [s.distance_eq_zero adjacent.input]; linarith
  have close := distance_adjacent_le lt adjacent
  have γ_nonneg : 0 ≤ s.objectionRate e := Law.pr_nonneg _ _
  have γ_le : s.objectionRate e ≤ 1 := Law.pr_le_one _ _
  generalize s.objectionRate e = γ at *
  have low : 0 ≤ (1 - γ) ^ m := pow_nonneg (by linarith) m
  have high : (1 - γ) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have rare : (1 - γ) ^ m * (2 * γ) ≤ 2 / m := by
    grw [Real.one_sub_pow_le_inv γ_nonneg γ_le]
    field_simp
    linarith
  have root : (1 - γ) ^ m * √((2 * γ + 12 * s.ζ) / s.τ) ≤ x := by
    refine le_of_sq_le_sq ?_ nonneg
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ s.τ_pos]
    linarith [mul_le_of_le_one_left (mul_nonneg low (show 0 ≤ 2 * γ + 12 * s.ζ by positivity)) high,
      mul_le_of_le_one_left ζ_pos.le high]
  linarith [mul_le_mul_of_nonneg_left close low, mul_le_of_le_one_left ζ_pos.le high]

/-- **Proposition 8.10**, before the numbers are chosen. The first term of the error is for the rehearsals, and the second for
the cut. -/
theorem exists_isStep [Finite X] [Finite Y] (card : Nat.card (X × Y) ≤ 2 ^ n) (within : ∀ e ∈ s.ρ.support, e ∈ s.dom)
    (varied : ∀ o, (s.ρ.pr fun e => s.f e.1 e.2 = o) ≤ 1 / 2) {x δ : ℝ} (nonneg : 0 ≤ x) (pos : 0 < m)
    (many : 2 / m + 12 * s.ζ ≤ x ^ 2 * s.τ) (error : m * (s.R * (29 * s.ζ)) + (n + 1) * ((7 * s.ζ + x) / (s.τ / 2) + s.ζ) ≤ δ) :
    ∃ step, IsStep s.dom s.f s.ρ (s.R + 1) s.τ δ step := by
  obtain ⟨t, lt, far⟩ := exists_spread within varied
  obtain ⟨cut, isCut, cut_separates⟩ := s.exists_cut card far
  let coins := (s.coins.iid (Fin m)).prod cut
  have : Nonempty (Communication.Protocol X Y Unit) := ⟨.output ()⟩
  choose! T cost balanced separates using fun c (hc : c ∈ coins.support) =>
    s.exists_outcome (Law.mem_support_pi.1 (Law.mem_support_prod.1 hc).1) (isCut _ (Law.mem_support_prod.1 hc).2)
  refine ⟨coins.map T, fun _ h => ?_, fun _ h => ?_, fun i e e' adjacent => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 h
    exact cost c hc
  · obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 h
    exact balanced c hc
  refine (coins.pr_mono_support fun c hc => separates c hc e e').trans
    ((coins.pr_or_le _ _).trans ((add_le_add ?_ ?_).trans error))
  · rw [Law.pr_prod']
    refine cut.ex_le_const fun _ => ?_
    simpa only [Fintype.card_fin] using (s.coins.iid (Fin m)).pr_exists_le_card_mul_const fun j : Fin m =>
      (Law.pr_pi_apply (fun _ => s.coins) j _).trans_le (s.pr_separates_le adjacent)
  · rw [Law.pr_prod_and _ _ (fun w : Fin m → _ => ∀ j, ¬Stops s.R (s.rehearsal (w j)) e)
        fun side : X × Y → Prop => ¬(side e ↔ side e'),
      Law.pr_iid_forall _ fun w => ¬Stops s.R (s.rehearsal w) e, Law.pr_not, Fintype.card_fin, ← objectionRate]
    have survives : 0 ≤ 1 - s.objectionRate e := sub_nonneg.2 (Law.pr_le_one _ _)
    have le_one : (1 - s.objectionRate e) ^ m ≤ 1 := pow_le_one₀ survives (sub_le_self _ (Law.pr_nonneg _ _))
    grw [cut_separates, mul_left_comm, mul_add (_ ^ m), ← mul_div_assoc, s.survival_mul_distance_le nonneg pos many lt adjacent,
      le_one, one_mul]

end SemiHonest.Deterministic.Setting
