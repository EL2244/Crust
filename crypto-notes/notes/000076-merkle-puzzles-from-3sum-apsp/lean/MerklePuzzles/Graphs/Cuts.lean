import MerklePuzzles.Graphs.Cuts.Output
import MerklePuzzles.Graphs.Cuts.Reduction
import MerklePuzzles.Models.Solvable
import MerklePuzzles.Statements

/-!
# Cuts reduce to cliques of weight zero (Lemma 12.11)

The scale is `n = 2 ^ N`, so every polynomial in the number `N` of variables is `n ^ o(1)`. The graph has `k` parts of
about `n ^ (1 / k)` vertices, and the four problems are solved at the same exponent as the problem on cliques.

The three ideas are in `Splitting`, `Moduli` and `Scaling`, and `Reduction` makes an algorithm of them. This file adds
reading the input and writing the answer.
-/

noncomputable section
namespace MerklePuzzles
open Filter Cuts

/-- The number of vertices in each part, for an instance on `N` variables. -/
abbrev cutVertices (k N : ℕ) : ℕ := 2 ^ (N / k + 1)

variable [Scale]

theorem grows_cutVertices (exponential : ∀ N, scale N = 2 ^ N) (k : ℕ) :
    Grows (fun N => cutVertices k N) (1 / k) := by
  have root : Grows (fun N => 2 ^ (N / k)) (1 / k) := ⟨by positivity, fun b lt => .of_forall fun N => by
    rw [exponential]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (Nat.cast_div_le.trans ((div_eq_mul_one_div ..).trans_le (mul_le_mul_of_nonneg_left lt.le N.cast_nonneg)))⟩
  exact (Grows.mul (hf := root) (hg := .const 2)).mono (add_zero _).le

variable [Model] {good : Filter ℕ} {a : ℝ}

theorem param_cutVertices (exponential : ∀ N, scale N = 2 ^ N) (k : ℕ) : Param fun N => cutVertices k N :=
  Param.pow (m := fun _ => 2) (k := fun N => N / k + 1) (grows_cutVertices exponential k).poly

namespace Cuts.IsCSP
variable [Small fun N => N] {X : ℕ → Type} [∀ N, Written (X N)] {c : ℕ} {weight : ∀ N, X N → (Fin N → Fin 2) → ℤ}
  (h : IsCSP c weight) (short : DecidesShort good a fun N => N) (large : good ≤ atTop) (poly : Poly fun N => 2 ^ N)
include h short large poly

/-- The weights of all assignments are shifted by the same amount, so the target is shifted too. -/
theorem solvable_exactWeight : Solvable good a fun N => exactWeight c N (weight N) := by
  obtain ⟨g, reading, shifted⟩ := h.terms
  have parts := h.brief.local_parts (brief_long c)
  have target : Local fun N (t : Spelled (Long c N)) => addDigits (numeral t) (offset (N ^ c) (N * N - 1)) := by
    have := local_numeral c
    locality
  refine .of_reduction
    (short.long (h := fun N => N ^ c + 2) (K := fun _ => 1) (K' := fun N => 1 + (N * N - 1)) large poly)
    (fun N (p : X N × Long c N) => (g N ⟨p.1⟩, addDigits (numeral ⟨p.2⟩) (offset (N ^ c) (N * N - 1))))
    (fun _ (b : Bool) => b)
    ((h.brief.prod (brief_long c)).mono short.nonneg) (KnownLength.infer (m := fun _ => 1) short.nonneg)
    ((reading.comp parts.fst).pair (target.comp parts.snd)) (Readable.write (X := fun _ => Bool))
    ((eventually_gt_atTop 0).mono fun N pos (p : X N × Long c N) _ => ?_)
  refine (@decide_eq_true_iff _ (_)).trans (exists_congr fun x => ?_)
  rw [← Nat.cast_inj (R := ℤ), shifted, value_addDigits, Nat.cast_add, value_numeral, value_offset]
  have := Nat.le_mul_of_pos_left (2 ^ N ^ c) (Nat.mul_pos pos pos)
  rw [Nat.sub_one_mul]
  dsimp only
  omega

/-- Find the largest shifted weight, and shift it back. -/
theorem solvable_maxWeight : Solvable good a fun N => maxWeight c N (weight N) := by
  obtain ⟨g, reading, shifted⟩ := h.terms
  refine .of_reduction (short.maximum (h := fun N => N ^ c + 2) (K := fun _ => 1) large poly)
    (fun N (f : X N) => g N ⟨f⟩) (fun N d => recenter (N * N * 2 ^ N ^ c) (value d))
    (h.brief.mono short.nonneg) ((brief_bounded (fun N => N * N) fun N => N ^ c).mono short.nonneg)
    reading (local_recenter (fun N => N * N) (fun N => N ^ c) fun N => N * N * 1) (.of_forall fun N (f : X N) _ => ?_)
  obtain ⟨⟨best, eq⟩, le⟩ := isMaximum_search (g N ⟨f⟩)
  have answer : (recenter (N * N * 2 ^ N ^ c) (value (search (g N ⟨f⟩) (N ^ c + 2)))).val = weight N f best := by
    have : _ = weight N f best + _ := shifted N ⟨f⟩ best
    have := h.le N f best
    simp only [recenter]
    split_ifs <;> omega
  refine ⟨⟨best, answer.symm⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := Int.ofNat_le.2 ((le ⟨x, rfl⟩).trans eq.ge)
  rw [shifted, shifted] at this
  exact (le_of_add_le_add_right this).trans answer.ge

end Cuts.IsCSP

/-- **Lemma 12.11.** An algorithm for cliques of weight zero solves all four problems. -/
theorem cuts_solvable (exponential : ∀ N, scale N = 2 ^ N) (large : good ≤ atTop) {k : ℕ} (two : 2 ≤ k) (le : 2 / k ≤ a)
    (cliques : FindsCliques k (fun N => cutVertices k N) good a) : ∀ P ∈ cutProblems, Solvable good a P := by
  have : Small fun N => N := .of_le logScale fun N => by rw [logScale, exponential, Nat.log_pow one_lt_two]; omega
  have := grows_cutVertices exponential k
  have := param_cutVertices exponential k
  have poly : Poly fun N => 2 ^ N := Grows.scale.poly.of_le fun N => (exponential N).ge
  have short : DecidesShort good a fun N => N :=
    decidesShort_of_cliques (ν := fun N => N / k + 1) (ρ := 1 / k) two (fun N => (Nat.lt_mul_div_succ N (by omega)).le)
      (by rwa [mul_one_div]) cliques
  rintro _ (((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩)
  · exact (isCSP_cspWeight c).solvable_exactWeight short large poly
  · exact (isCSP_cspWeight c).solvable_maxWeight short large poly
  · exact (isCSP_cutWeight c).solvable_exactWeight short large poly
  · exact (isCSP_cutWeight c).solvable_maxWeight short large poly

end MerklePuzzles
