import MaxCutOneWay.Definitions.Hardness
import MaxCutOneWay.Verifier.Carries
import MerklePuzzles.Graphs.CliqueCount
import Shared.LinearAlgebra.MatrixMultiplication

/-!
# Counting the triangles of weight zero

In a graph with `n` vertices and integer weights up to `W`, this takes time about `W · n ^ ω`.

The paper keeps track of the weights with polynomials. Here we use the tools of the reduction instead. Guessing the
carries turns the weights into vectors over a small field. The number of triangles whose vector is zero is determined by
the counts for the about `W` linear functions of the vector, and each of these counts takes a few matrix products.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles Finset

section
variable {n W d B q : ℕ} {V : Type}

/-- Weights in `V` on the edges of a graph with three parts of `n` vertices. -/
abbrev Tripartite (n : ℕ) (V : Type) : Type := Fin 3 → Fin 3 → Fin n → Fin n → V

/-- The weight of the triangle that has the vertex `v p` in the part `p`. -/
def triangleWeight [Add V] (Y : Tripartite n V) (v : Fin 3 → Fin n) : V :=
  Y 0 1 (v 0) (v 1) + Y 0 2 (v 0) (v 2) + Y 1 2 (v 1) (v 2)

variable (B q) in
/-- The weights as vectors, for the guess `c`. The sides of a triangle are the terms 0, 1 and 2 of the sum. -/
def vectorGraph (x : Weights 3 n W) (c : Fin d → Fin 3) : Tripartite n (Fin d → ZMod q) :=
  fun p p' y y' => digitVector B q c (Fin.ofNat 3 (p.val + p'.val - 1)) (x p p' y y')

/-- Each triangle of weight zero is counted for one guess. -/
theorem card_triangles_eq_sum (base : 0 < B) (large : 3 * B ≤ q) (enough : 3 * W < B ^ d) (x : Weights 3 n W) :
    #{v | cliqueWeight x v = 0} =
      ∑ c : Fin d → Fin 3, if Proper c then #{v | triangleWeight (vectorGraph B q x c) v = 0} else 0 := by
  let edges (v : Fin 3 → Fin n) := ![x 0 1 (v 0) (v 1), x 0 2 (v 0) (v 2), x 1 2 (v 1) (v 2)]
  have integers (v) : cliqueWeight x v = ∑ t, (edges v t).val := by
    simp [cliqueWeight, pairSum, Fin.sum_univ_three, edges]
  have vectors (c : Fin d → Fin 3) (v) :
      triangleWeight (vectorGraph B q x c) v = ∑ t, digitVector B q c t (edges v t) :=
    (Fin.sum_univ_three fun t => digitVector B q c t (edges v t)).symm
  simp only [card_filter, integers, vectors, ← sum_right_guesses base large (by norm_num) enough]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with proper
  · exact sum_congr rfl fun v _ => if_congr (and_iff_right proper) rfl rfl
  · exact sum_eq_zero fun v _ => ite_eq_right fun h => proper h.1

end

/-- In a large base, the carries are few, and the field is hardly larger than the base. -/
theorem exists_base {ε : ℝ} (pos : 0 < ε) :
    ∃ B q : ℕ, q.Prime ∧ 2 ≤ B ∧ 3 * B ≤ q ∧ ((3 : ℕ) : ℝ) ≤ (B : ℝ) ^ ε ∧ (q : ℝ) ≤ (B : ℝ) ^ (ε + 1) := by
  obtain ⟨B₀, large⟩ : ∃ B₀ : ℕ, ∀ B ≥ B₀, 4 ≤ (B : ℝ) ^ ε := by growth
  obtain ⟨q, ge, prime⟩ := Nat.exists_infinite_primes (3 * B₀ + 9)
  have four : 4 ≤ ((q / 3 : ℕ) : ℝ) ^ ε := large (q / 3) (by omega)
  refine ⟨q / 3, q, prime, by omega, by omega, le_trans (by norm_num) four, ?_⟩
  calc (q : ℝ) ≤ 4 * (q / 3 : ℕ) := by exact_mod_cast (by omega : q ≤ 4 * (q / 3))
    _ ≤ ((q / 3 : ℕ) : ℝ) ^ ε * (q / 3 : ℕ) := by gcongr
    _ = _ := (Real.rpow_add_one (Nat.cast_ne_zero.2 (by omega)) ε).symm

/-! ## The algorithm

Each part has `m` vertices, which is the power `ν` of the scale. -/

variable [Scale] [Model]

/-- Call a subroutine on every entry of a table, and add up the results. -/
theorem fast_sum {X Y J : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Stored (J N)] [∀ N, Numbered (J N)]
    [Index J] [∀ N, Fintype (J N)] {a b c : ℝ} [Count J c] {u : ∀ N, X N → J N → Y N} {g : ∀ N, Y N → ℕ}
    (hu : Fast a u) (hg : Fast b g) (le : c + b ≤ a := by exponents) : Fast a fun N x => ∑ j, g N (u N x j) :=
  ((Fast.total (I := J)).mono (by linarith [hg.nonneg])).comp (hu.each hg le)

variable (m : ℕ → ℕ) [Param m] [∀ N, NeZero (m N)] {ν : ℝ} [vertices : Grows m ν]

section
variable (q : ℕ → ℕ) [∀ N, Fact (q N).Prime] [Param q] [Small q] {w : ℝ} (two : 2 ≤ w) (above : ω < w)
include two above

/-- For weights in a small field, add up the numbers of triangles through each edge. -/
theorem count_scalar_triangles :
    Fast (w * ν) fun N (Y : Tripartite (m N) (ZMod (q N))) => #{v | triangleWeight Y v = 0} := by
  have := vertices.nonneg
  have : 2 * ν ≤ w * ν := by gcongr
  have products := (Fast.zeroTriangles (t := ν) q (fun N => Fin (m N)) two above).call
    fun N (Y : Tripartite (m N) (ZMod (q N))) => (fun u z => Y 0 1 z u, Y 0 2, Y 1 2)
  have throughEdges := products.step fun N _ zeros (e : Fin (m N) × Fin (m N)) => zeros e.1 e.2
  refine (((Fast.total (I := fun N => Fin (m N) × Fin (m N))).mono (b := w * ν)).comp throughEdges).of_eq fun N Y => ?_
  let corners : (Fin (m N) × Fin (m N)) × Fin (m N) ≃ (Fin 3 → Fin (m N)) :=
    { toFun p := ![p.2, p.1.1, p.1.2]
      invFun v := ((v 1, v 2), v 0)
      left_inv _ := rfl
      right_inv v := funext fun s => by fin_cases s <;> rfl }
  simp only [card_filter]
  rw [← Equiv.sum_comp corners]
  exact (Fintype.sum_prod_type fun p => if triangleWeight Y (corners p) = 0 then 1 else 0).symm

variable (d : ℕ → ℕ) [Param d] [Small d] {φ : ℝ} (functions : Grows (fun N => q N ^ d N) φ)
include functions

/-- For weights that are vectors, make one such count for each linear function `μ`. -/
theorem count_vector_triangles :
    Fast (φ + w * ν) fun N (Y : Tripartite (m N) (Fin (d N) → ZMod (q N))) => #{v | triangleWeight Y v = 0} := by
  have := vertices.nonneg
  have := functions.nonneg
  have : 2 * ν ≤ w * ν := by gcongr
  have := Index.param (J := fun N => Fin (d N) → ZMod (q N))
  have := Index.param (J := fun N => Fin 3 → Fin (m N))
  have projections : Fast (φ + w * ν)
    fun N (Y : Tripartite (m N) (Fin (d N) → ZMod (q N))) (μ : Fin (d N) → ZMod (q N)) p p' y y' =>
      μ ⬝ᵥ Y p p' y y' := Fast.of_local
  have zeros := (fast_sum projections (count_scalar_triangles m q two above)).step fun N _ total =>
    (q N * total / count (Fin (d N) → ZMod (q N)) - count (Fin 3 → Fin (m N))) / (q N - 1)
  refine zeros.of_eq fun N Y => ?_
  rw [card_zeros (triangleWeight Y), ZMod.card, card_eq_count, card_eq_count]
  simp only [triangleWeight, dotProduct_add]
  rfl

/-- For integer weights, do this for each guess of the carries. -/
theorem count_integer_triangles (B W : ℕ → ℕ) [Param B] [Param W] (base : ∀ N, 0 < B N) (large : ∀ N, 3 * B N ≤ q N)
    (enough : ∀ N, 3 * W N < B N ^ d N) {g : ℝ} (guesses : Grows (fun N => 3 ^ d N) g) :
    Fast (g + (φ + w * ν)) fun N (x : Weights 3 (m N) (W N)) => #{v | cliqueWeight x v = 0} := by
  have := vertices.nonneg
  have := functions.nonneg
  have := guesses.nonneg
  have : 2 * ν ≤ w * ν := by gcongr
  have : Count (fun N => Fin (d N) → Fin 3) g := ⟨guesses⟩
  have := local_digitVector (K := fun _ => 3) (B := B) (q := q) (W := W) (d := d)
  have graphs : Fast (g + (φ + w * ν)) fun N (x : Weights 3 (m N) (W N)) (c : Fin (d N) → Fin 3) =>
    vectorGraph (B N) (q N) x c := Fast.of_local (by unfold vectorGraph; locality)
  have counts := (graphs.each (count_vector_triangles m q two above d functions)).step
    (fun N _ counts (c : Fin (d N) → Fin 3) => if Proper c then counts c else 0) (by unfold Proper; locality)
  exact (((Fast.total (I := fun N => Fin (d N) → Fin 3)).mono (by linarith)).comp counts).of_eq
    fun N x => (card_triangles_eq_sum (base N) (large N) (enough N) x).symm

end

/-- **Williams's algorithm,** for triangles. The base is a large constant. -/
theorem count_triangles (W : ℕ → ℕ) [Param W] {ξ a : ℝ} (weights : Grows W ξ) (lt : ξ + ω * ν < a) :
    Fast a fun N (x : Weights 3 (m N) (W N)) => #{v | cliqueWeight x v = 0} := by
  have := weights.nonneg
  obtain ⟨ε, pos, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) (2 * ξ + ν)
  obtain ⟨B, q, prime, base, large, carries, field⟩ := exists_base pos
  have := Fact.mk prime
  have two : 2 ≤ ω + ε := le_add_of_le_of_nonneg (Shared.two_le_matMulExponent ..) pos.le
  -- With `d` digits, `B ^ d` is about `W`. So there are `W ^ (ε + 1)` linear functions and `W ^ ε` guesses.
  have := param_digitCount (fun _ => B) (fun N => 3 * W N) fun _ => by omega
  have digits : Grows (fun N => B ^ digitCount B (3 * W N)) ξ := Grows.round_up (fun _ => B) .infer
  have functions := grows_of_le_rpow digits (add_pos pos one_pos) (.of_forall fun _ => pow_le_pow_rpow field _)
  have guesses := grows_of_le_rpow digits pos (.of_forall fun _ => pow_le_pow_rpow carries _)
  exact (count_integer_triangles m (fun _ => q) two (lt_add_of_pos_right ω pos) (fun N => digitCount B (3 * W N))
    functions (fun _ => B) W (fun _ => by omega) (fun _ => large) (fun _ => lt_pow_digitCount (by omega) _)
    guesses).mono (by linarith)

end MaxCutOneWay.Verifier
