import MaxCutOneWay.Background.Exponential
import MaxCutOneWay.Verifier.Triangles
import MerklePuzzles.Graphs.Cuts

/-!
# Williams's algorithm counts the cuts of a given weight (2.1)

Divide the vertices into three equal sets, and describe a cut as one way to split each set. No edge meets all three
sets, so a cut is a triangle in a graph with about `2 ^ (N / 3)` vertices.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles MerklePuzzles.Cuts Finset Exponential

/-- A way to split each of the three sets. The sets are filled up with at most three vertices that have no edges. -/
abbrev Triangle (N : ℕ) : Type := Fin 3 → Fin (cutVertices 3 N)

/-- The cut that a triangle stands for. -/
def cutOf {N : ℕ} (v : Triangle N) : Fin N → Fin 2 := assignment three_pos v

theorem cutOf_surjective (N : ℕ) : Function.Surjective (cutOf (N := N)) := assignment_surjective three_pos (by omega)

scoped instance : Grows (fun N => cutVertices 3 N) (1 / 3) := (grows_cutVertices (fun _ => rfl) 3).mono (by norm_num)

variable [Model] {X : ℕ → Type} [∀ N, Stored (X N)]

scoped instance : Param fun N => cutVertices 3 N := param_cutVertices (fun _ => rfl) 3

/-- The side that a way to split a set gives to one of its vertices is found by dropping bits. -/
theorem local_side : Local fun N (p : Fin (cutVertices 3 N) × Fin N) => p.1.val / 2 ^ (p.2.val / 3) :=
  .div_pow (fun N => N) (.infer fun N => cutVertices 3 N) (fun _ p => p.1.2.le)
    fun _ p => (Nat.div_le_self ..).trans p.2.2.le

@[locality] theorem local_cutOf {v : ∀ N, X N → Triangle N} (h : Local v) : Local fun N x => cutOf (v N x) := by
  have := local_side
  unfold cutOf
  locality

/-- The graph has about `2 ^ (2 N / 3)` edges, and takes no longer than that to write down. -/
theorem fast_graph (Q : ℕ → ℕ) :
    Fast (2 / 3) fun N (x : Terms N (Fin (Q N)) × Fin (Q N)) => graph 3 (cutVertices 3 N) x.1 x.2 := by
  have := local_side
  have weights : Local fun N (x : Terms N (Fin (Q N)) × Fin (Q N)) p p' y y' =>
      (graph 3 (cutVertices 3 N) x.1 x.2 p p' y y').val := by
    simp only [graph]
    locality
  exact .of_local (weights.recode fun _ _ => rfl)

/-- **For weights of `ξ N` bits, the solutions are counted in time about `2 ^ (ξ N) · 2 ^ (ω N / 3)`.** The weights `f`
and the target `t` are given by formulas in the input. -/
theorem count_solutions (input : Sized X 0) (Q : ℕ → ℕ) [Param Q] {ξ a : ℝ} (short : Grows Q ξ) (lt : ξ + ω / 3 < a)
    (f : ∀ N, X N → Terms N ℕ) (t : ∀ N, X N → ℕ) (hf : Local f) (ht : Local t)
    (terms : ∀ N x u v a b, f N x u v a b ≤ Q N) (target : ∀ N x, t N x ≤ Q N) :
    Fast a fun N x => #{v : Triangle N | total (f N x) (cutOf v) = t N x} := by
  have := short.nonneg
  have two : 2 ≤ ω := Shared.two_le_matMulExponent ..
  have edges : 2 / 3 ≤ a := by linarith
  have reading : Fast a fun N x => (fun u v a b => (⟨f N x u v a b, Nat.lt_succ_of_le (terms ..)⟩ : Fin (Q N + 1)),
    (⟨t N x, Nat.lt_succ_of_le (target ..)⟩ : Fin (Q N + 1))) := .of_local ((hf.pair ht).recode fun _ _ => rfl)
  have building := ((fast_graph fun N => Q N + 1).mono edges).comp reading
  have counting := count_triangles (fun N => cutVertices 3 N) (ν := 1 / 3) (fun N => N * N * (Q N + 1) + (Q N + 1))
    (ξ := ξ) (a := a) .infer (by linarith)
  refine (counting.comp building).of_eq fun N x => congrArg card (filter_congr fun v _ => ?_)
  rw [cliqueWeight_graph (by norm_num), sub_eq_zero, Nat.cast_inj]
  rfl

end MaxCutOneWay.Verifier
