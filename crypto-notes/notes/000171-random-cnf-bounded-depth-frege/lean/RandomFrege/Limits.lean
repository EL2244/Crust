import RandomFrege.Stacks.Predictors
/-!
# Resampling several clauses (Section 10)

The value of a function after resampling is a kind of limit: the value that it settles on as more and more variables are
spared, up to a constant number. If the point evades some short lists, then limits exist, can be taken in stages, and
never reveal a newly violated clause. There is no probability in this file.
-/
namespace RandomFrege
open Finset
variable {κ : Constants} {Φ : SparseCNF κ} {α β : Type}

/-- `P` holds at `x[J,Y]` whenever enough variables are spared: `Y` must contain a witness of size `lo * b`, and may
have any size up to `hi * b`. -/
def WhenSpared (x : Point Φ.Var) (J : Finset Φ.Clause) (lo hi : ℕ) (P : Point Φ.Var → Prop) : Prop :=
  ∃ B, #B ≤ lo * κ.b ∧ ∀ Y, B ⊆ Y → #Y ≤ hi * κ.b → P x⟪J, Y⟫

/-- **Definition 10.2.** The limit `F^J(x)` exists and is `u`. -/
def HasLimit (F : Point Φ.Var → α) (x : Point Φ.Var) (J : Finset Φ.Clause) (u : α) : Prop := WhenSpared x J 1 2 (F · = u)

/-- The same, with room to spare more variables for the sake of other functions. -/
def SettlesOn (F : Point Φ.Var → α) (x : Point Φ.Var) (J : Finset Φ.Clause) (u : α) : Prop := WhenSpared x J 1 7 (F · = u)

/-- Resampling up to `s` violated clauses does not change `F`. -/
def NoticesNothing (F : Point Φ.Var → α) (s : ℕ) (x : Point Φ.Var) : Prop :=
  ∀ J, #J ≤ s → AllViolated x J → HasLimit F x J (F x)

variable {x : Point Φ.Var} {C : Φ.Clause} {J J' : Finset Φ.Clause} {Y : Finset Φ.Var} {lo lo' hi hi' s s' : ℕ}
  {P Q : Point Φ.Var → Prop} {F : Point Φ.Var → α} {u u' : α} {W π : Predictor Φ}

/-! ## The rules for sparing -/

theorem WhenSpared.imp (h : WhenSpared x J lo hi P) (imp : ∀ y, P y → Q y) : WhenSpared x J lo hi Q :=
  let ⟨B, small, holds⟩ := h
  ⟨B, small, fun Y sub size => imp _ (holds Y sub size)⟩

/-- To have two things at once, spare both witnesses. -/
theorem WhenSpared.and (h : WhenSpared x J lo hi P) (h' : WhenSpared x J lo' hi' Q) :
    WhenSpared x J (lo + lo') (min hi hi') fun y => P y ∧ Q y := by
  obtain ⟨B, small, holds⟩ := h
  obtain ⟨B', small', holds'⟩ := h'
  exact ⟨B ∪ B', (card_union_le ..).trans (by rw [add_mul]; omega), fun Y sub size =>
    ⟨holds Y (subset_union_left.trans sub) (size.trans (Nat.mul_le_mul_right _ (min_le_left ..))),
      holds' Y (subset_union_right.trans sub) (size.trans (Nat.mul_le_mul_right _ (min_le_right ..)))⟩⟩

theorem WhenSpared.exists (h : WhenSpared x J lo hi P) (room : lo ≤ hi := by decide) : ∃ y, P y :=
  let ⟨B, small, holds⟩ := h
  ⟨_, holds B subset_rfl (small.trans (Nat.mul_le_mul_right _ room))⟩

/-- Lemma 10.1 again: whatever is spared, the result is nearby. -/
theorem whenSpared_near (violated : AllViolated x J) (few : #J ≤ κ.R) :
    WhenSpared x J 0 7 fun y => y ∈ ball κ.ρ x ∧ ∀ C ∈ J, y ∈ ball κ.ρ x⟪C⟫ :=
  ⟨∅, by simp, fun _ _ => reach violated few⟩

theorem SettlesOn.hasLimit (h : SettlesOn F x J u) : HasLimit F x J u :=
  let ⟨B, small, holds⟩ := h
  ⟨B, small, fun Y sub size => holds Y sub (by omega)⟩

theorem HasLimit.unique (h : HasLimit F x J u) (h' : HasLimit F x J u') : u = u' :=
  let ⟨_, eq, eq'⟩ := (WhenSpared.and h h').exists
  eq.symm.trans eq'

theorem NoticesNothing.map (h : NoticesNothing F s x) (φ : α → β) : NoticesNothing (fun y => φ (F y)) s x :=
  fun J few violated => WhenSpared.imp (h J few violated) fun _ => congrArg φ

theorem NoticesNothing.mono (h : NoticesNothing F s x) (le : s' ≤ s) : NoticesNothing F s' x :=
  fun J few => h J (few.trans le)

theorem noticesNothing_const (u : α) : NoticesNothing (fun _ => u) s x := fun _ _ _ => ⟨∅, by simp, fun _ _ _ => rfl⟩

/-- A variable notices nothing, because it can be spared. -/
theorem noticesNothing_var (v : Φ.Var) : NoticesNothing (fun y => y v 0) s x := fun J _ _ =>
  ⟨{v}, by rw [card_singleton, one_mul]; exact κ.b_pos, fun Y sub _ =>
    congrFun (pop_of_notMem fun h => (mem_sdiff.1 h).2 (singleton_subset_iff.1 sub)) 0⟩

/-! ## Existence of limits -/

/-- **Lemma 10.3.** Unless `N_F` makes a lucky guess, each clause of `J` has at most `q` sensitive variables. Once these
are spared, sparing more changes nothing. -/
theorem limit_exists (evades : Evades x (sensitiveClauses F)) (violated : AllViolated x J) (few : #J ≤ κ.R) :
    ∃ u, SettlesOn F x J u := by
  let B := J.biUnion fun C => Φ.vars C ∩ nearby κ.ρ (sensitiveVars F) x⟪C⟫
  have small : #B ≤ 1 * κ.b :=
    calc #B ≤ #J * κ.q := card_biUnion_le_card_mul _ _ _ fun C hC => by
          simpa [sensitiveClauses, heavyClauses] using evades C (violated C hC)
      _ ≤ κ.R * κ.R * κ.q := Nat.mul_le_mul_right _ (few.trans (Nat.le_mul_self _))
      _ = _ := by unfold Constants.b; ring
  have insensitive (v Y) (hv : v ∉ B) (size : #(insert v Y) ≤ 7 * κ.b) : F x⟪J, Y⟫ = F x⟪J, insert v Y⟫ := by
    by_cases popped : v ∈ varsOf J \ Y
    · obtain ⟨C, hC, vC⟩ := mem_varsOf.1 (mem_sdiff.1 popped).1
      have step : pop {v} x⟪J, insert v Y⟫ = x⟪J, Y⟫ := by
        rw [resampleSparing, pop_pop (by simp +contextual), sdiff_insert, union_comm, ← insert_eq, insert_erase popped]
        rfl
      by_contra changes
      exact hv (mem_biUnion.2 ⟨C, hC, mem_inter.2 ⟨vC, mem_nearby.2
        ⟨_, (reach violated few size).2 C hC, by simpa [sensitiveVars, step]⟩⟩⟩)
    · rw [resampleSparing, resampleSparing, sdiff_insert, erase_eq_of_notMem popped]
  have settled (Z) : #(Z ∪ B) ≤ 7 * κ.b → F x⟪J, Z ∪ B⟫ = F x⟪J, B⟫ := by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert v Z _ ih =>
      rw [insert_union]
      by_cases hv : v ∈ B
      · rwa [insert_eq_of_mem (mem_union_right _ hv)]
      · exact fun size => (insensitive v _ hv size).symm.trans (ih ((card_le_card (subset_insert ..)).trans size))
  exact ⟨F x⟪J, B⟫, B, small, fun Y sub => by simpa only [union_eq_left.2 sub] using settled Y⟩

/-! ## Limits in stages -/

/-- If the shared variables are spared, resampling `J` does not affect the clauses of `J'`. -/
theorem violated_resampleSparing (shared : varsOf J ∩ varsOf J' ⊆ Y) (hC : C ∈ J') : Violated x⟪J, Y⟫ C ↔ Violated x C :=
  violated_pop fun _ hv popped =>
    (mem_sdiff.1 popped).2 (shared (mem_inter.2 ⟨(mem_sdiff.1 popped).1, mem_varsOf.2 ⟨C, hC, hv⟩⟩))

/-- Equation (10.2). -/
theorem resample_stages (shared : varsOf J ∩ varsOf J' ⊆ Y) (Y' : Finset Φ.Var) :
    x⟪J, Y⟫⟪J', Y'⟫ = x⟪J ∪ J', (Y \ varsOf J') ∪ (Y' ∩ varsOf J')⟫ := by
  simp only [subset_iff, mem_inter] at shared
  refine (pop_pop fun v => ?_).trans (congrArg (pop · x) (ext fun v => ?_)) <;>
    simp only [varsOf_union, mem_sdiff, mem_union, mem_inter] <;> grind

/-- **Lemma 10.4.** Two sets of clauses can be resampled one after the other. -/
theorem SettlesOn.stages (h : SettlesOn F x (J ∪ J') u) (disjoint : Disjoint J J') (violated : AllViolated x J')
    (few : #(J ∪ J') ≤ κ.R) : WhenSpared x J 2 5 fun y => AllViolated y J' ∧ HasLimit F y J' u := by
  obtain ⟨B, small, settled⟩ := h
  have overlap := card_shared_le_b disjoint ((card_le_card subset_union_left).trans few)
    ((card_le_card subset_union_right).trans few)
  refine ⟨B ∪ varsOf J ∩ varsOf J', (card_union_le ..).trans (by omega), fun Y sub size => ?_⟩
  obtain ⟨witness, shared⟩ := union_subset_iff.1 sub
  refine ⟨fun C hC => (violated_resampleSparing shared hC).2 (violated C hC), B, small, fun Y' witness' size' => ?_⟩
  rw [resample_stages shared]
  refine settled _ (fun v hv => by by_cases h : v ∈ varsOf J' <;> simp [h, witness hv, witness' hv]) ?_
  exact (card_le_card (union_subset_union sdiff_subset inter_subset_left)).trans ((card_union_le ..).trans (by omega))

/-! ## Limits of functions that find violated clauses -/

/-- A limit is attained at a point that also spares the variables of any one other clause. -/
theorem HasLimit.sparing_clause (h : HasLimit F x J u) (few : #J ≤ κ.R) (other : C ∉ J) :
    ∃ B, #B ≤ κ.b ∧ F x⟪J, B ∪ varsOf J ∩ varsOf {C}⟫ = u := by
  obtain ⟨B, small, settled⟩ := h
  have := card_shared_le_b (disjoint_singleton_right.2 other) few ((card_singleton C).trans_le κ.R_pos)
  exact ⟨B, by omega, settled _ subset_union_left ((card_union_le ..).trans (by omega))⟩

/-- **Lemma 10.5.** In the limit, a selector points only to other clauses, which were violated all along. -/
theorem selector_limit (selector : IsSelector π) (evades : Evades x (selectorList π)) (violated : AllViolated x J)
    (few : #J ≤ κ.R) : ∃ J', SettlesOn π x J J' ∧ AllViolated x J' ∧ Disjoint J J' := by
  obtain ⟨J', settles⟩ := limit_exists evades.left violated few
  have other (C) (hC : C ∈ J') : C ∉ J := fun mem => by
    obtain ⟨y, rfl, -, near⟩ := (WhenSpared.and settles (whenSpared_near violated few)).exists
    exact evades.right C (violated C mem) (mem_nearby.2 ⟨y, near C mem, hC⟩)
  refine ⟨J', settles, fun C hC => ?_, disjoint_right.2 other⟩
  obtain ⟨B, -, rfl⟩ := settles.hasLimit.sparing_clause few (other C hC)
  exact (violated_resampleSparing subset_union_right (mem_singleton_self C)).1 (selector _ C hC)

/-- **Lemma 10.6(a).** After `J` is resampled, either `W` is evaded, or it predicts a new clause that was violated all
along. -/
theorem evades_or_predicts (evades : Evades x (selectorList (firstPredicted W))) (violated : AllViolated x J)
    (few : #J ≤ κ.R) :
    WhenSpared x J 1 7 (Evades · W) ∨ ∃ C ∉ J, Violated x C ∧ ∃ Y, #Y ≤ κ.b ∧ C ∈ W x⟪insert C J, Y⟫ := by
  obtain ⟨J', settles, violated', disjoint⟩ := selector_limit (isSelector_firstPredicted W) evades violated few
  obtain rfl | ⟨C, hC⟩ := J'.eq_empty_or_nonempty
  · exact .inl (WhenSpared.imp settles fun _ => evades_of_firstPredicted)
  have other := disjoint_right.1 disjoint hC
  obtain ⟨B, small, rfl⟩ := settles.hasLimit.sparing_clause few other
  have listed := (predicts_of_mem_firstPredicted hC).2
  rw [show ∀ y, y⟪C⟫ = y⟪{C}, ∅⟫ by simp [resample, resampleSparing], resample_stages subset_union_right, union_comm J,
    ← insert_eq] at listed
  exact .inr ⟨C, other, violated' C hC, _, (card_le_card fun v => by simp; tauto).trans small, listed⟩

/-- **Lemma 10.6(b).** If `W⁺` is evaded too, then `W` is still evaded after resampling. -/
theorem evades_after (evades : Evades x (selectorList (firstPredicted W))) (evades' : Evades x (nearby κ.ρ W))
    (violated : AllViolated x J) (few : #J < κ.R) : WhenSpared x J 1 7 (Evades · W) := by
  refine (evades_or_predicts evades violated few.le).resolve_right fun ⟨C, _, hC, Y, size, listed⟩ => ?_
  have near := (reach (Y := Y) (allViolated_insert.2 ⟨hC, violated⟩) ((card_insert_le ..).trans few) (by omega)).2
  exact evades' C hC (mem_nearby.2 ⟨_, near C (mem_insert_self ..), listed⟩)

end RandomFrege
