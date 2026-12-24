import ManyRounds.Hint.Negligible
import ManyRounds.Hint.Views
import ManyRounds.Trials

/-! # The pools provide what each stage needs

This is Lemma 9.3(d) and (e). The request of a companion depends on the pool of its mask, but not on its own pool. So
within a batch, or a group of masks, the selected plaintexts are independent and uniform among their candidates. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R j : ℕ} {C : Design D u} {L : Lists C R}

theorem Test.allowed_place (large : Large R D u) {n : ℕ} (τ : Test D n) (j : ℕ) (w : Word C.K × Word C.K)
    {b : State D C.K} (hb : Allowed b) : Allowed (τ.place j w b) :=
  (hb.add (.single (large.unrestricted_spare _ _ _) _)).add (.single (large.unrestricted_spare _ _ _) _)

namespace Lists.Placement
variable (large : Large R D u) (P : L.Placement j) (key : C.Key R)
include large

theorem request_valid (pools : L.Pools j) (σ : L.Slot j) : (P.request key pools σ).Valid := by
  match σ with
  | .inl m => exact ⟨card_le_two.trans (by decide), Test.allowed_place large _ _ _ m.1.asks.1⟩
  | .inr (.reference π a _, _) =>
    exact ⟨card_le_two.trans (by decide), Test.allowed_place large _ _ _ (.single (large.unrestricted_spare _ _ _) _)⟩
  | .inr (.probe β a _, _) =>
    exact ⟨card_le_two.trans (by decide),
      Allowed.update (.single (large.unrestricted_spare _ _ _) _) (large.unrestricted_spare _ _ _) _⟩
  | .inr (.companion m β, _) =>
    have detour : Allowed (P.detour key m β) := by
      simp only [Placement.detour]
      split
      · exact Test.allowed_place large _ _ _ .zero
      · exact (Test.allowed_place large _ _ _ m.1.asks.1).add (.single (large.unrestricted_spare _ _ _) _)
    have mask : Allowed (key.state j (P.mask key pools m)) := by
      rcases pick_mem_or_zero (candidates L.kept key j (P.request key pools (.inl m))) (pools (.inl m)) with h | h
      · exact (mem_candidates.1 h).1.allowed
      · rw [show P.mask key pools m = 0 from h, key.state_zero_plaintext]
        exact .zero
    refine ⟨card_le_four, fun γ s special => ?_⟩
    simp only [request]
    split
    · exact detour γ s special
    · exact mask γ s special

/-- The pools of several masks, or of several shown plaintexts, fail independently. -/
theorem pr_all_fail {n : ℕ} {e : Fin n → L.Slot j} (inj : Injective e) (alike : (∀ i, (e i).isLeft) ∨ ∀ i, (e i).isRight)
    (Fails : Finset (State D C.K) → (Fin (poolSize R D u) → State D C.K) → Prop) {p : ℝ}
    (each : ∀ ρ : Request C, ρ.Valid → (unif _).pr (Fails (candidates L.kept key j ρ)) ≤ p) :
    (unif (L.Pools j)).pr (fun pools => ∀ i, Fails (candidates L.kept key j (P.request key pools (e i))) (pools (e i))) ≤
      p ^ n := by
  refine (isPart_extend inj).pr_le fun pools => ?_
  have same (new) (i) : P.request key (extend e new pools) (e i) = P.request key pools (e i) := by
    rcases hi : e i with m | ⟨_ | _ | _, _⟩ <;> try rfl
    have shown := alike.resolve_left fun h => by simpa [hi] using h i
    simp only [request, mask]
    rw [extend_apply' _ _ _ fun ⟨i, h⟩ => by simpa [h] using shown i]
  simp only [same, inj.extend_apply]
  have := pr_unif_forall_mem (fun i => Fails (candidates L.kept key j (P.request key pools (e i)))) univ
  simp only [mem_univ, forall_const] at this
  rw [this]
  exact (prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun i _ => each _ (P.request_valid large key pools _)).trans
    (by simp)

omit large in
/-- A pool is all but sure to hold a candidate. -/
theorem pr_no_candidate {key : C.Key R} (plentiful : Plentiful L.kept key) (stage : j < R) {ρ : Request C}
    (valid : ρ.Valid) :
    (unif (Fin (poolSize R D u) → State D C.K)).pr (fun pool => ∀ k, pool k ∉ candidates L.kept key j ρ) ≤
      1 / 2 ^ seedLength R D u := by
  rw [pr_unif_forall fun p => p ∉ candidates L.kept key j ρ, Law.pr_not, Fintype.card_fin]
  refine Trials.one_sub_pow_le (Law.pr_le_one _ _) ?_
  rw [pr_unif, filter_mem_eq_inter, univ_inter, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast (Nat.mul_le_mul_right _ seedLength_le_words).trans (plentiful j stage ρ valid)

/-- The first candidate in the pool is not covered. -/
private def Uncovered (L : Lists C R) (key : C.Key R) (j : ℕ) (X : Finset (State D C.K))
    (pool : Fin (poolSize R D u) → State D C.K) : Prop :=
  ∃ k, (pool k ∈ X ∧ ¬Covered L.probes key j (pool k)) ∧ ∀ l < k, pool l ∉ X

omit large in
private theorem ratio_le_one : (seedLength R D u / repeats R D u j : ℝ) ≤ 1 :=
  (div_le_one (by exact_mod_cast repeats_pos R D u j)).2 (by exact_mod_cast seedLength_le_repeats j)

omit large in
private theorem pr_uncovered {key : C.Key R} (covered : OftenCovered L.kept L.probes key) (stage : j < R)
    {ρ : Request C} (valid : ρ.Valid) :
    (unif _).pr (Uncovered L key j (candidates L.kept key j ρ)) ≤ 1 - seedLength R D u / repeats R D u j := by
  have often := covered j stage ρ valid
  generalize candidates L.kept key j ρ = X at *
  refine Trials.pr_first_le (X := (· ∈ X)) (U := fun p => p ∈ X ∧ ¬Covered L.probes key j p)
    (sub_nonneg.2 ratio_le_one) ?_ _
  rw [pr_unif, pr_unif, ← filter_filter, filter_mem_eq_inter, univ_inter, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have split : (#(X.filter (Covered L.probes key j)) + #(X.filter fun p => ¬Covered L.probes key j p) : ℝ) = #X := by
    exact_mod_cast card_filter_add_card_filter_not _
  have : (seedLength R D u / repeats R D u j * #X : ℝ) ≤ #(X.filter (Covered L.probes key j)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast repeats_pos R D u j), mul_comm _ (repeats R D u j : ℝ)]
    exact_mod_cast often
  linarith

theorem pr_not_served {key : C.Key R} (plentiful : Plentiful L.kept key) (covered : OftenCovered L.kept L.probes key)
    (stage : j < R) :
    (unif (L.Pools j)).pr (fun pools => ¬P.Served key pools) ≤
      Fintype.card (L.Slot j) * (1 / 2 ^ seedLength R D u + 1 / 2 ^ seedLength R D u) := by
  -- The group or batch to which a slot belongs.
  let fellow : L.Slot j → Fin (repeats R D u j) → L.Slot j :=
    Sum.elim (fun m i => .inl (m.1, m.2.1, m.2.2.1, i)) fun σ i => .inr (σ.1, i)
  let X (pools : L.Pools j) (σ : L.Slot j) := candidates L.kept key j (P.request key pools σ)
  refine (Law.pr_mono _ (E' := fun pools : L.Pools j => ∃ σ, (∀ _ : Fin 1, ∀ k, pools σ k ∉ X pools σ) ∨
    ∀ i, Uncovered L key j (X pools (fellow σ i)) (pools (fellow σ i))) fun pools unserved => ?_).trans
    (Law.pr_exists_le_card_mul_const _ fun σ => (Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_))
  · by_contra fine
    have found (σ) : ∃ k, pools σ k ∈ X pools σ := by
      by_contra none
      exact fine ⟨σ, .inl fun _ => not_exists.1 none⟩
    have some (σ) : ∃ i, Covered L.probes key j (P.selected key pools (fellow σ i)) := by
      by_contra none
      refine fine ⟨σ, .inr fun i => ?_⟩
      obtain ⟨k, mem, first⟩ := exists_first_mem (found (fellow σ i))
      exact ⟨k, ⟨mem, pick_eq mem first ▸ not_exists.1 none i⟩, first⟩
    exact unserved ⟨found, fun reason => some (.inr (reason, 0)), fun e k g => some (.inl (e, k, g, 0))⟩
  · exact (P.pr_all_fail large key (e := fun _ : Fin 1 => σ) (fun _ _ _ => Subsingleton.elim _ _) (by cases σ <;> simp)
      (fun X pool => ∀ k, pool k ∉ X) fun _ => pr_no_candidate plentiful stage).trans (pow_one _).le
  · refine (P.pr_all_fail large key (e := fellow σ) (fun _ _ h => by cases σ <;> simpa [fellow] using h)
      (by cases σ <;> simp [fellow]) (Uncovered L key j) fun _ => pr_uncovered covered stage).trans
      (Trials.one_sub_pow_le ratio_le_one ?_)
    rw [mul_div_cancel₀ _ (by exact_mod_cast (repeats_pos R D u j).ne')]

end Lists.Placement

/-- Lemma 9.3(d), (e). -/
theorem Lists.pools_serve (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) {key : C.Key R}
    (plentiful : Plentiful L.kept key) (covered : OftenCovered L.kept L.probes key) :
    (unif (∀ j : Fin R, L.Pools j)).pr (fun pools => ∃ j, ¬(P j).Served key (pools j)) ≤ 1 / seedLength R D u := by
  refine (Law.pr_exists_le_card_mul_const _ (p := (4 ^ u : ℕ) * (1 / 2 ^ seedLength R D u + 1 / 2 ^ seedLength R D u))
    fun j => ?_).trans ?_
  · rw [← pr_law (fun pools : ∀ j : Fin R, L.Pools j => pools j) fun pools => ¬(P j).Served key pools, law_apply]
    refine ((P j).pr_not_served large plentiful covered j.2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.pow_pos (repeats_pos R D u j))).trans (L.card_slot large j.2)
  · refine le_trans (le_of_eq (by rw [Fintype.card_fin]; push_cast; ring))
      (large.negligible (c := 2 * R) (k := seedLength R D u) ?_ (by have := large.mul_u_le; omega))
    have := large.wide
    exact le_trans (by omega) (Nat.le_self_pow (by decide) D)

end ManyRounds
