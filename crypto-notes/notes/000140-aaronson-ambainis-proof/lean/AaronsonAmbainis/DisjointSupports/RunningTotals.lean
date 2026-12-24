import AaronsonAmbainis.Basics.Trees
import AaronsonAmbainis.DisjointSupports.Weights

/-!
# From weights to queries

Steps 3 and 4 of the proof of Theorem 9.1, in which the polynomials no longer appear. Every subcube has a family of sets of
coordinates, its *obstacles*, and we look for a tree that ends in subcubes without any. Each stage is given weights that put
at least `1` on every maximal obstacle. It adds a multiple `τ` of them to running totals, and reads the coordinates whose
totals have reached `1`.

The paper follows one monomial back to the start. The inductions here go forwards: the totals never exceed a cap, and a stage
takes `τ` from the room that is left below the cap in every obstacle.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset

variable {Ω : ProductSpace} {C : Subcube Ω} {Q S : Finset Ω.Coord}

/-- The part of `C` that gives these answers on `Q`. -/
def Subcube.withAnswers (C : Subcube Ω) (answers : ∀ i : Q, Ω.Value i) : Subcube Ω :=
  ⟨C.free \ Q, Function.updateFinset C.base Q answers⟩

/-- A family of sets of coordinates for every subcube, which can only lose members as the subcube shrinks. -/
structure Obstacles (Ω : ProductSpace) where
  At : Subcube Ω → Finset Ω.Coord → Prop
  mono : ∀ {C C' : Subcube Ω} {S}, At C' S → (∀ x, C'.Contains x → C.Contains x) → At C S

namespace Obstacles
variable (M : Obstacles Ω)

/-- On every input from `C`, the tree outputs a subcube that contains the input and has no obstacles. -/
def ClearedBy (t : QueryTree Ω (Subcube Ω)) (C : Subcube Ω) : Prop :=
  ∀ x, C.Contains x → (t.eval x).Contains x ∧ ∀ S, ¬M.At (t.eval x) S

/-- Every obstacle of `C` lies in one of weight at least `1`. -/
structure CoveredBy (w : Ω.Coord → ℝ) (C : Subcube Ω) : Prop extends C.IsWeighting w where
  covers : ∀ S, M.At C S → ∃ F, S ⊆ F ∧ M.At C F ∧ 1 ≤ ∑ i ∈ F, w i

/-- In every obstacle of `C`, the totals `c` can grow by at most `R` in all before each of them reaches `cap`. -/
def RoomAtMost (C : Subcube Ω) (cap : ℝ) (c : Ω.Coord → ℝ) (R : ℝ) : Prop := ∀ S, M.At C S → ∑ i ∈ S, (cap - c i) ≤ R

variable {M} {w c : Ω.Coord → ℝ} {cap R τ L : ℝ} {B : ℕ}

/-! ## One stage -/

theorem at_of_answers (hQ : Q ⊆ C.free) {answers : ∀ i : Q, Ω.Value i} (h : M.At (C.withAnswers answers) S) : M.At C S :=
  M.mono h fun _ hx i hi => (hx i fun h => hi (mem_sdiff.1 h).1).trans (dite_eq_right fun h => hi (hQ h))

theorem clearedBy_output (h : ¬∃ S, M.At C S) : M.ClearedBy (.output C) C := fun _ hx => ⟨hx, not_exists.1 h⟩

theorem clearedBy_read {next : (∀ i : Q, Ω.Value i) → QueryTree Ω (Subcube Ω)}
    (h : ∀ answers, M.ClearedBy (next answers) (C.withAnswers answers)) : M.ClearedBy (.read Q next) C := by
  refine fun x hx => h _ x fun i hi => ?_
  by_cases hQ : i ∈ Q
  · simp [Subcube.withAnswers, Function.updateFinset, hQ]
  · simpa [Subcube.withAnswers, Function.updateFinset, hQ] using hx i fun h => hi (mem_sdiff.2 ⟨h, hQ⟩)

theorem CoveredBy.exists_pos (h : M.CoveredBy w C) (hS : M.At C S) : ∃ F, S ⊆ F ∧ M.At C F ∧ ∃ i ∈ F, 0 < w i := by
  obtain ⟨F, hSF, hF, heavy⟩ := h.covers S hS
  refine ⟨F, hSF, hF, ?_⟩
  by_contra! none
  linarith [sum_nonpos none]

theorem CoveredBy.mem_free (h : M.CoveredBy w C) {i : Ω.Coord} (pos : 0 < w i) : i ∈ C.free :=
  by_contra fun hi => pos.ne' (h.fixed i hi)

/-- A stage uses up `τ` of the room. -/
theorem CoveredBy.room_step (h : M.CoveredBy w C) (room : M.RoomAtMost C cap c R) (hτ : 0 ≤ τ)
    (capped : ∀ i, c i + τ * w i ≤ cap) : M.RoomAtMost C cap (fun i => c i + τ * w i) (R - τ) := by
  intro S hS
  obtain ⟨F, hSF, hF, heavy⟩ := h.covers S hS
  calc ∑ i ∈ S, (cap - (c i + τ * w i))
      ≤ ∑ i ∈ F, (cap - (c i + τ * w i)) := sum_le_sum_of_subset_of_nonneg hSF fun i _ _ => sub_nonneg.2 (capped i)
    _ = ∑ i ∈ F, (cap - c i) - τ * ∑ i ∈ F, w i := by simp only [← sub_sub, sum_sub_distrib, mul_sum]
    _ ≤ R - τ := sub_le_sub (room F hF) (le_mul_of_one_le_right hτ heavy)

/-- The totals of the free coordinates grow by at most `L τ` in a stage, and each query takes at least `1` from them. -/
theorem CoveredBy.queries_step (h : M.CoveredBy w C) (total : ∑ i, w i ≤ L) (hτ : 0 ≤ τ) (hQ : Q ⊆ C.free)
    (reached : ∀ i ∈ Q, 1 ≤ c i + τ * w i) (answers : ∀ i : Q, Ω.Value i) :
    Q.card + ∑ i ∈ (C.withAnswers answers).free, (c i + τ * w i) ≤ L * τ + ∑ i ∈ C.free, c i := by
  have read : (Q.card : ℝ) ≤ ∑ i ∈ Q, (c i + τ * w i) := by simpa using sum_le_sum reached
  have split := sum_sdiff (f := fun i => c i + τ * w i) hQ
  have added : ∑ i ∈ C.free, w i ≤ L :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.nonneg i).trans total
  rw [sum_add_distrib (s := C.free), ← mul_sum] at split
  simp only [Subcube.withAnswers]
  nlinarith

theorem room_start (small : ∀ S, M.At C S → S.card ≤ B) (nonneg : 0 ≤ cap) : M.RoomAtMost C cap 0 (B * cap) :=
  fun S hS => by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (small S hS)) nonneg

end Obstacles
end AaronsonAmbainis
