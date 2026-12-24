import FunctionInversion.Selection.Truncation
import FunctionInversion.Locations

/-!
# One trial

A trial picks a step of the round's segment. If that step queries a point that the round's run hosts, the point is the
trial's candidate, and the trial may select it. Every point of `W` has the same number of chosen hosts, so all are
equally likely to be the candidate.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] (f : U → Y)

/-- The *candidate* of a trial is the point that its step queries, if the round's run is one of that point's chosen
hosts. -/
def candidate (e : Location) (s : Fin t) : Option U :=
  (pointAt e s f).filter fun u => u ∈ W f ∧ e.1 ∈ chosenHosts f u

theorem candidate_eq_some {e : Location} {s : Fin t} {u : U} :
    candidate f e s = some u ↔ pointAt e s f = some u ∧ u ∈ W f ∧ e.1 ∈ chosenHosts f u := by
  simp [candidate, Option.filter_eq_some_iff]

/-- The entry of the witness: the candidate `u` is selected with probability `q u / (2 P)`. -/
def drawEntry (q : U → ℝ) (e : Location) (s : Fin t) : Law ℕ :=
  match candidate f e s with
  | some u => (coin (q u / (2 * P))).map fun selected => if selected then ℓ f u else 0
  | none => .pure 0

/-- A trial picks a uniform step of the segment, and may select its candidate. -/
def drawTrial (q : U → ℝ) (e : Location) : Law Trial :=
  (unif (Fin t)).bind fun s => (drawEntry f q e s).map (Trial.mk s)

variable {f}

/-! ## The candidate -/

/-- A point of a run is queried by exactly one of the run's `2 L` steps. -/
theorem pr_step_queries {y : Y} {u : U} (h : u ∈ run y f) :
    𝐄 i : Fin (2 * I), Pr[s : Fin t | pointAt (y, i) s f = some u] = 1 / (2 * L) := by
  obtain ⟨j, lt, hj⟩ := (tree y).mem_first.1 h
  obtain ⟨w, rfl⟩ : ∃ w : Fin (2 * I) × Fin t, (finProdFinEquiv w : ℕ) = j :=
    ⟨finProdFinEquiv.symm ⟨j, by rw [mul_assoc, I_mul_t]; omega⟩, by rw [Equiv.apply_symm_apply]⟩
  have step (w' : Fin (2 * I) × Fin t) : pointAt (y, w'.1) w'.2 f = some u ↔ w' = w := by
    rw [pointAt, add_comm, mul_comm _ t]
    exact ⟨fun h => finProdFinEquiv.injective (Fin.ext ((tree y).query_injective h hj)), fun same => same ▸ hj⟩
  rw [← pr_unif_prod fun w' : Fin (2 * I) × Fin t => pointAt (y, w'.1) w'.2 f = some u, Law.pr_congr _ step,
    pr_unif_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc, I_mul_t, Nat.cast_mul, Nat.cast_two]

/-- **Lemma 6.3(a).** Each point of `W` is the candidate of a trial with probability `κ / (2 n)`. -/
theorem pr_candidate {u : U} (hu : u ∈ W f) :
    𝐄 e : Location, Pr[s : Fin t | candidate f e s = some u] = 1 / (2 * n * (P : ℝ) ^ 4) := by
  have on_run (y : Y) : 𝐄 i : Fin (2 * I), Pr[s : Fin t | candidate f (y, i) s = some u] =
      𝟙[y ∈ chosenHosts f u] * (1 / (2 * L)) := by
    by_cases host : y ∈ chosenHosts f u
    · simpa [candidate_eq_some, hu, host] using pr_step_queries (mem_filter.1 (chosenHosts_subset f u host)).2.1
    · simp [candidate_eq_some, host]
  rw [ex_unif_pair, Law.ex_congr _ on_run, Law.ex_mul_const, ex_ind, pr_unif_mem, card_chosenHosts hu, card_Y,
    ← pow_mul_κL]
  push_cast
  field_simp

/-- The same, for the mean of a function of the candidate. -/
theorem ex_candidate (φ : U → ℝ) :
    𝐄 e : Location, 𝐄 s : Fin t, (candidate f e s).elim 0 φ = (∑ u ∈ W f, φ u) / (2 * n * (P : ℝ) ^ 4) := by
  have split (e : Location) (s : Fin t) :
      (candidate f e s).elim 0 φ = ∑ u ∈ W f, 𝟙[candidate f e s = some u] * φ u := by
    cases h : candidate f e s with
    | none => simp
    | some u => simp [ind_eq_ite, ((candidate_eq_some f).1 h).2.1]
  simp only [split, Law.ex_sum, Law.ex_mul_const, ex_ind, sum_div]
  exact sum_congr rfl fun u hu => by rw [pr_candidate hu, one_div_mul_eq_div]

/-! ## Selecting and covering -/

variable {q : U → ℝ}

/-- A trial with a nonzero entry has selected its candidate. -/
theorem exists_selected {e : Location} {τ : Trial} (hτ : τ ∈ (drawTrial f q e).support) (selects : τ.entry ≠ 0) :
    ∃ u, candidate f e τ.step = some u ∧ τ.entry = ℓ f u ∧ q u ≠ 0 := by
  obtain ⟨s, -, hτ⟩ := Law.mem_support_bind.1 hτ
  obtain ⟨l, hl, rfl⟩ := Law.mem_support_map.1 hτ
  cases h : candidate f e s with
  | none => exact absurd (by simpa [drawEntry, h] using hl) selects
  | some u =>
    rw [drawEntry, h] at hl
    obtain ⟨_ | _, possible, rfl⟩ := Law.mem_support_map.1 hl
    · exact absurd rfl selects
    · refine ⟨u, rfl, rfl, fun zero => Law.mem_support.1 possible ?_⟩
      rw [zero, zero_div, mass_coin le_rfl zero_le_one, ite_eq_left rfl]

variable (nonneg : ∀ u, 0 ≤ q u) (le_P : ∀ u, q u ≤ P)
include nonneg le_P

/-- The probability of an event `E` that happens exactly when the trial selects a point with the property `G`. -/
theorem pr_selects {e : Location} {E : Trial → Prop} {G : U → Prop} (idle : ∀ s, ¬E ⟨s, 0⟩)
    (selected : ∀ s u, candidate f e s = some u → (E ⟨s, ℓ f u⟩ ↔ G u)) :
    (drawTrial f q e).pr E = 𝐄 s : Fin t, (candidate f e s).elim 0 fun u => 𝟙[G u] * q u / (2 * P) := by
  refine Law.ex_congr (unif (Fin t)) fun s => ?_
  show 𝐄 l ∼ drawEntry f q e s, 𝟙[E ⟨s, l⟩] = _
  cases h : candidate f e s with
  | none => simp [drawEntry, h, idle]
  | some u =>
    have pos := mul_pos two_pos P_pos
    rw [drawEntry, h, Law.ex_map, ex_coin (div_nonneg (nonneg u) pos.le) ((div_le_one pos).2 (by linarith [le_P u]))]
    simp [idle, selected s u h, div_mul_eq_mul_div, mul_comm (q u)]

/-- At a uniform location, a trial selects each `u` with probability `κ q u / (4 n P)`. -/
theorem ex_pr_selects :
    𝐄 e : Location, Pr[τ ∼ drawTrial f q e | τ.entry ≠ 0] = (∑ u ∈ W f, q u) / (4 * n * (P : ℝ) ^ 5) := by
  have at_location (e : Location) := pr_selects (f := f) nonneg le_P (e := e) (E := (·.entry ≠ 0)) (G := fun _ => True)
    (fun _ => by simp) fun s u h =>
      iff_true_intro (pos_and_le_of_mem_lengths (ℓ_mem_lengths ((candidate_eq_some f).1 h).2.1)).1.ne'
  simp only [at_location, ex_candidate, ind_true, one_mul, ← sum_div]
  ring

/-- A trial covers the truncated run of the point that it selects, and nothing if it selects none. -/
theorem pr_covered (e : Location) (E : Finset U → Prop) (empty : ¬E ∅) :
    Pr[τ ∼ drawTrial f q e | E (τ.covered e f)] =
      𝐄 s : Fin t, (candidate f e s).elim 0 fun u => 𝟙[E (Q f u)] * q u / (2 * P) := by
  refine pr_selects nonneg le_P (fun s => ?_) fun s u h => ?_
  · unfold Trial.covered
    split <;> simpa using empty
  · simp only [Trial.covered, ((candidate_eq_some f).1 h).1, Q]

theorem pr_covers_le_half (e : Location) (v : U) : Pr[τ ∼ drawTrial f q e | v ∈ τ.covered e f] ≤ 1 / 2 := by
  rw [pr_covered nonneg le_P e (v ∈ ·) (notMem_empty v)]
  refine Law.ex_le_const _ fun s => ?_
  cases candidate f e s with
  | none => exact one_half_pos.le
  | some u =>
    have le : 𝟙[v ∈ Q f u] * q u ≤ P := ind_mul_le P_pos.le fun _ => le_P u
    exact (div_le_iff₀ (mul_pos two_pos P_pos)).2 (by linarith)

theorem ex_pr_covered (E : Finset U → Prop) (empty : ¬E ∅) :
    𝐄 e : Location, Pr[τ ∼ drawTrial f q e | E (τ.covered e f)] =
      (∑ u ∈ W f, 𝟙[E (Q f u)] * q u) / (4 * n * (P : ℝ) ^ 5) := by
  simp only [pr_covered nonneg le_P _ E empty, ex_candidate, ← sum_div]
  ring

end FunctionInversion
