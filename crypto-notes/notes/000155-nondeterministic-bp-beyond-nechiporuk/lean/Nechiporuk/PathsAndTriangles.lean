import Nechiporuk.Models
import Nechiporuk.RankBound
import Nechiporuk.PathsAndTriangles.Blocks
import Nechiporuk.PathsAndTriangles.InnerProducts

/-!
# Linear systems, paths and triangles (Theorem 8.1)

In each problem, the acceptance of `k` assignments to a block tells us about k² bits. So Ω(k^(3/2)) edges read the block, and
there are `k` disjoint blocks.
-/

namespace Nechiporuk

open Finset Real

variable {ι K : Type} [Fintype ι] [Field K] {k : ℕ}

/-- Lemma 5.5, for `k` disjoint blocks on each of which `k` inputs identify a `k × k` matrix. -/
theorem le_AP_of_identifies_matrix {f : BooleanFunction ι} {Y : Fin k → Set ι}
    (disjoint : ∀ j j', ∀ a ∈ Y j, a ∈ Y j' → j = j') (ρ : Fin k → (Fin k → Fin k → Bool) → ι → Bool)
    (y : (Fin k → Fin k → Bool) → Fin k → ι → Bool) (accepts : ∀ j B i, f (combine (Y j) (ρ j B) (y B i)))
    (identifies : ∀ j B B' i, f (combine (Y j) (ρ j B) (y B' i)) → B i ≤ B' i) :
    k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ AP K f := by
  have each_block : edgesNeeded (logb 2 (Fintype.card (Fin k → Fin k → Bool))) (Fintype.card (Fin k)) =
      0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' k.cast_nonneg (by norm_num), ← sqrt_eq_rpow]
    simp [edgesNeeded, logb_pow, mul_div_assoc]
  refine le_AP fun P computes => ?_
  simpa only [each_block, Fintype.card_fin] using P.card_mul_le_size Y disjoint fun j => each_block ▸
    P.le_reads_of_identifies computes (Y j) (ρ j) y (accepts j) fun B B' all i => identifies j B B' i (all i)

/-- A system is feasible if the block proposes the right row. -/
theorem le_AP_feasibleSystem : k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ AP K (feasibleSystem k) :=
  le_AP_of_identifies_matrix Systems.blocks_disjoint Systems.rest Systems.probe
    (fun j B i => (Systems.feasible_probe j B B i).2 rfl) fun j B B' i h => ((Systems.feasible_probe j B B' i).1 h).le

/-- Suppose that the block can ask whether a vertex `i` has a neighbour in a set `v`. Let it ask this for the set of all
non-neighbours. From the answer "no" we learn the whole row. -/
theorem le_AP_compl_of_asks_for_neighbour {f : BooleanFunction ι} {Y : Fin k → Set ι}
    (disjoint : ∀ j j', ∀ a ∈ Y j, a ∈ Y j' → j = j') {ρ : (Fin k → Fin k → Bool) → ι → Bool}
    {y : Fin k → (Fin k → Bool) → ι → Bool} (asks : ∀ j B i v, f (combine (Y j) (ρ B) (y i v)) ↔ ∃ l, B i l ∧ v l) :
    k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ AP K fᶜ :=
  le_AP_of_identifies_matrix disjoint (fun _ => ρ) (fun B i => y i fun l => !B i l)
    (fun j B i yes => by simpa using (asks ..).1 yes)
    fun j B B' i no l present => by_contra fun absent => no ((asks ..).2 ⟨l, present, by simpa using absent⟩)

theorem le_AP_noPath : k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ AP K (somePath k)ᶜ :=
  le_AP_compl_of_asks_for_neighbour Layers.blocks_disjoint Layers.somePath_probe

theorem le_AP_noTriangle : k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ AP K (triangle (3 * k))ᶜ :=
  le_AP_compl_of_asks_for_neighbour Triangles.blocks_disjoint Triangles.triangle_probe

/-- The block of the four layers asks for an inner product over F₂. -/
theorem Layers.oddPaths_probe (j i : Fin k) (B : Fin k → Fin k → ZMod 2) (v : Fin k → ZMod 2) :
    oddPaths k (combine (block j) (middle (B · · = 1)) (probe i (v · = 1))) ↔ B i ⬝ᵥ v = 1 := by
  have product : ∀ a b : ZMod 2, a * b = if a = 1 ∧ b = 1 then 1 else 0 := by decide
  simp only [oddPaths, layeredPaths_probe, decide_eq_true_eq, dotProduct, product, sum_boole, ZMod.natCast_eq_one_iff_odd]

/-- **Theorem 8.1(b).** The parity of the number of paths is easy over F₂, so the rank cannot show it to be hard. The cover
number does. -/
theorem le_NBP_oddPaths : k * (0.27 * ((k : ℝ) ^ 2 - k - 1) / √k - 1) ≤ NBP (oddPaths k) := by
  refine le_NBP fun G hG computes => ?_
  suffices ∀ j : Fin k, edgesNeeded (logb 2 (2 ^ ((k : ℝ) ^ 2 - k - 1))) k ≤ G.reads (Layers.block j) by
    simpa [edgesNeeded] using G.card_mul_le_size _ Layers.blocks_disjoint this
  intro j
  obtain ⟨N, few, rows, columns, cover⟩ := cover_bound _ G (Layers.block j) k hG j.pos
  refine edgesNeeded_le (by positivity) fun _ => le_trans ?_ few
  refine InnerProducts.le_of_cover (fun R B => Layers.middle (B · · = 1) ∈ rows R)
    (fun R C => (fun i => Layers.probe i (C i · = 1)) ∈ columns R) fun B C => ?_
  simp only [← cover, computes, Layers.oddPaths_probe]

/-- **Theorem 8.1.** -/
theorem systems_paths_and_triangles : SystemsPathsAndTriangles := by
  refine fun K _ k _ => ⟨?_, le_NBP_oddPaths⟩
  simp only [List.forall_mem_cons]
  exact ⟨le_AP_feasibleSystem, le_AP_noPath, le_AP_noTriangle, nofun⟩

end Nechiporuk
