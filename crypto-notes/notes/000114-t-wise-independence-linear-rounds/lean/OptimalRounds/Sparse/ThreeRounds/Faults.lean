import OptimalRounds.Sparse.Decomposes
import OptimalRounds.Sparse.ThreeRounds.Truncation

/-!
# Keeping count of the faults (Steps 4 and 5 of Lemma 12.7)

We visit the patches one by one, and expand the function into terms. A visited patch on which a term is not mixed is a
fault of that term. One visit can spoil at most `Δ` patches, so we charge a term its length, doubled for every `Δ`
faults. Mixing a patch raises the total charge only by a factor `1 + 2 η`. Taking the unmixed part doubles it, but a
truncation does so rarely. In the end a small charge means both that the lengths have a small sum and that many faults
are unlikely.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Finset AESIndependence
open Subgroup (normalizer)

variable {ι G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E) (X : ι → Subgroup G)

/-- `v` is fixed by all but at most `n` of the groups that have been visited. -/
def FewFaults (visited : Finset ι) (n : ℕ) (v : E) : Prop :=
  ∃ faults : Finset ι, #faults ≤ n ∧ ∀ c ∈ visited, c ∉ faults → ρ.Fixed (X c) v

/-- `Charged ρ X Δ visited v A` says that `v` is a sum of terms whose charges add up to at most `A`. -/
inductive Charged (Δ : ℕ) (visited : Finset ι) : E → ℝ → Prop
  | term (j : ℕ) {v} : FewFaults ρ X visited (j * Δ) v → Charged Δ visited v (2 ^ j * ‖v‖)
  | add {v v' A A'} : Charged Δ visited v A → Charged Δ visited v' A' → Charged Δ visited (v + v') (A + A')
  | mono {v A A'} : Charged Δ visited v A → A ≤ A' → Charged Δ visited v A'

/-- Averaging over one of the groups can spoil at most `Δ` of them, and up to an error `η` it spoils none. -/
structure Gentle [Finite G] (Δ : ℕ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  spoils_few : ∀ c, ∃ near : Finset ι, c ∈ near ∧ #near ≤ Δ ∧ ∀ c' ∉ near, X c' ≤ normalizer (X c)
  spoils_none : ∀ c v, ∃ v', ‖v'‖ ≤ ‖v‖ ∧ ‖ρ.avg (X c) v - v'‖ ≤ η * ‖v‖ ∧
    ∀ c', c' = c ∨ ρ.Fixed (X c') v → ρ.Fixed (X c') v'

variable {ρ X} {Δ : ℕ} {S S' : Finset ι} {v : E} {A η : ℝ}

theorem charged_empty (v : E) : Charged ρ X Δ ∅ v ‖v‖ := (Charged.term 0 ⟨∅, by simp⟩).mono (by simp)

theorem charged_zero (hA : 0 ≤ A) : Charged ρ X Δ S 0 A :=
  (Charged.term 0 ⟨∅, by simp, fun _ _ _ _ _ => map_zero _⟩).mono (by simpa)

theorem Charged.nonneg (h : Charged ρ X Δ S v A) : 0 ≤ A := by
  induction h with
  | term => positivity
  | add _ _ left right => exact add_nonneg left right
  | mono _ le ih => exact ih.trans le

/-- The charge of a linear image can be computed term by term. -/
theorem Charged.map (h : Charged ρ X Δ S v A) (T : Module.End ℝ E) {k : ℝ} (hk : 0 ≤ k)
    (terms : ∀ j v, FewFaults ρ X S (j * Δ) v → Charged ρ X Δ S' (T v) (k * (2 ^ j * ‖v‖))) :
    Charged ρ X Δ S' (T v) (k * A) := by
  induction h with
  | term j few => exact terms j _ few
  | add _ _ left right => rw [map_add, mul_add]; exact left.add right
  | mono _ le ih => exact ih.mono (by gcongr)

/-- The terms with more than `J Δ` faults are short in total. -/
theorem Charged.decomposes (h : Charged ρ X Δ S v A) (J : ℕ) :
    Decomposes (FewFaults ρ X S (J * Δ)) A (A / 2 ^ J) v := by
  induction h with
  | @term j v few =>
    rcases le_total j J with le | le
    · have good : FewFaults ρ X S (J * Δ) v := few.imp fun _ h => ⟨h.1.trans (Nat.mul_le_mul_right Δ le), h.2⟩
      exact (Decomposes.single good).weaken (le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ one_le_two))
        (by positivity)
    · refine Decomposes.remainder.weaken (by positivity) ?_
      rw [le_div_iff₀' (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two le) (norm_nonneg v)
  | add _ _ left right => rw [add_div]; exact left.add right
  | mono _ le ih => exact ih.weaken le (by gcongr)

variable [Finite G] [DecidableEq ι] (gentle : Gentle ρ X Δ η)
include gentle

/-- A vector that is fixed whenever `v` and its average are has at most `Δ` more faults than `v`. -/
theorem Gentle.faulty {j : ℕ} {c : ι} {u : E} (few : FewFaults ρ X S (j * Δ) v)
    (inherits : ∀ c', ρ.Fixed (X c') v → ρ.Fixed (X c') (ρ.avg (X c) v) → ρ.Fixed (X c') u) :
    Charged ρ X Δ (insert c S) u (2 ^ (j + 1) * ‖u‖) := by
  obtain ⟨faults, small, fixed⟩ := few
  obtain ⟨near, self, bounded, commute⟩ := gentle.spoils_few c
  refine .term _ ⟨faults ∪ near, (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega), fun c' visited sound => ?_⟩
  rw [mem_union, not_or] at sound
  have hv := fixed c' ((mem_insert.1 visited).resolve_left (by rintro rfl; exact sound.2 self)) sound.1
  exact inherits c' hv (hv.avg (commute c' sound.2))

theorem Gentle.charged_mixed (h : Charged ρ X Δ S v A) (c : ι) :
    Charged ρ X Δ (insert c S) (ρ.avg (X c) v) ((1 + 2 * η) * A) := by
  refine h.map _ (by linarith [gentle.nonneg]) fun j v few => ?_
  obtain ⟨v', short, near, fixed⟩ := gentle.spoils_none c v
  have main : Charged ρ X Δ (insert c S) v' (2 ^ j * ‖v'‖) := .term j <| few.imp fun _ h =>
    ⟨h.1, fun c' visited sound => fixed c' ((mem_insert.1 visited).imp_right (h.2 c' · sound))⟩
  have error := gentle.faulty (u := ρ.avg (X c) v - v') few fun c' hv havg => havg.sub (fixed c' (.inr hv))
  refine (add_sub_cancel v' _ ▸ main.add error).mono ?_
  calc _ ≤ 2 ^ j * ‖v‖ + 2 ^ (j + 1) * (η * ‖v‖) := by gcongr
    _ = _ := by ring

theorem Gentle.charged_unmixed (h : Charged ρ X Δ S v A) (c : ι) :
    Charged ρ X Δ (insert c S) (v - ρ.avg (X c) v) (2 * A) := by
  refine h.map (1 - ρ.avg (X c)) zero_le_two fun j v few => ?_
  refine (gentle.faulty (u := v - ρ.avg (X c) v) few fun _ => OrthRep.Fixed.sub).mono ?_
  calc _ ≤ 2 ^ (j + 1) * ‖v‖ := by gcongr; exact (ρ.isProjection _).compl.norm_le v
    _ = _ := by ring

/-- The charge of a truncation, for any `x ≥ 1`. -/
theorem Gentle.charged_truncation (h : Charged ρ X Δ S v A) {x : ℝ} (hx : 1 ≤ x) (l : List ι) (j : ℕ) :
    Charged ρ X Δ (l.toFinset ∪ S) (truncation (fun c => ρ.avg (X c)) l j v)
      (x ^ j * (1 + 2 * η + 2 / x) ^ l.length * A) := by
  have := h.nonneg
  have := gentle.nonneg
  have : 0 < x := by linarith
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => exact charged_zero (by positivity)
    | succ j => simpa [truncation] using h.mono (le_mul_of_one_le_left h.nonneg (one_le_pow₀ (n := j + 1) hx))
  | cons c l ih =>
    cases j with
    | zero => exact charged_zero (by positivity)
    | succ j =>
      rw [List.toFinset_cons, insert_union, List.length_cons, pow_succ _ l.length]
      refine ((gentle.charged_mixed (ih (j + 1)) c).add (gentle.charged_unmixed (ih j) c)).mono (le_of_eq ?_)
      generalize (1 + 2 * η + 2 / x) ^ l.length = power
      field_simp
      ring

end OptimalRounds.Sparse
