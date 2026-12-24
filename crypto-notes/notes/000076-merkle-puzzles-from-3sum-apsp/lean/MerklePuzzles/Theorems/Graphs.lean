import MerklePuzzles.Balance
import MerklePuzzles.Gap
import MerklePuzzles.Graphs.Cliques
import MerklePuzzles.Graphs.Cuts
import MerklePuzzles.Graphs.Paths
import MerklePuzzles.Graphs.WithoutCoins
import MerklePuzzles.Weakening
import Shared.LinearAlgebra.MatrixMultiplication

/-!
# The theorems for shortest paths, cliques and cuts (Sections 12.3 to 12.5)

All these problems reduce to questions about cliques of weight zero, which `Graphs/Cliques` answers by counting and
listing. `Gap` turns this into the security of Merkle's protocol on graphs of the size of a piece, and `Balance` chooses
that size.
-/

noncomputable section
namespace MerklePuzzles
open Filter Set

section
variable [Scale] {k h : ℕ} [Fact (2 ≤ k)] {σ : ℚ} {ρ u τ μ E : ℝ} {problems : Set (ℕ → Problem)}

/-- A part of `v ≤ n ^ ρ` vertices is covered by `n ^ (ρ - σ)` groups of about `n ^ σ` vertices. -/
theorem exists_groups [Model] (v : ℕ → ℕ) [Param v] (vertices : Grows v ρ) (nonneg : 0 ≤ (σ : ℝ)) (le : σ ≤ ρ) :
    ∃ a : ℕ → ℕ, Param a ∧ (∀ N, NeZero (a N)) ∧ Grows a (ρ - σ) ∧ ∀ N, v N ≤ a N * approxPow (scale N) σ :=
  have := param_approxPow nonneg
  have := vertices.div_of_rpow_le le (.of_forall fun N => rpow_le_approxPow nonneg (scale N))
  ⟨fun N => v N / approxPow (scale N) σ + 1, inferInstance, inferInstance, .infer,
    fun N => Nat.mul_comm (approxPow (scale N) σ) _ ▸ (Nat.lt_mul_div_succ _ (NeZero.pos _)).le⟩

variable (k σ) in
/-- The graph with `k` parts of about `n ^ σ` vertices. -/
abbrev smallGraph (N : ℕ) := Hypergraph.clique k (approxPow (scale N) σ)

/-- With parts of `b` vertices, the parties' cost `b ^ u` has to cover a table and a list of `b ^ (k / 2)` cliques. -/
theorem affordable_smallGraph (K : ℕ) (nonneg : 0 ≤ (σ : ℝ)) (table : 2 ≤ u) (birthday : k ≤ 2 * u) :
    Affordable (smallGraph k σ) (fieldSize K) (u * σ) (k * σ) := by
  have := grows_approxPow nonneg
  refine ⟨.infer (by linarith [mul_le_mul_of_nonneg_right table nonneg]), .infer,
    by linarith [mul_le_mul_of_nonneg_right birthday nonneg], inferInstance, fun model => ?_⟩
  have := param_approxPow nonneg
  exact { isLocal := Hypergraph.isLocal_clique k _ }

/-- **Lemma 12.9.** The problems reduce to cliques of weight zero in a graph with `k = 3 h` parts of `v ≤ n ^ ρ`
vertices. The pieces have parts of `b = n ^ σ` vertices, and the parties' cost is above `b ^ u`. If both the count and
the listing are faster than the assumed hardness, then there is a gap. -/
theorem gap_of_cliques (parts : k = 3 * h) (v : ℕ → ℕ) (vertices : Grows v ρ) (known : ∀ _ : Model, Param v)
    (nonneg : 0 ≤ (σ : ℝ)) (lt : σ < ρ) (table : 2 ≤ u) (birthday : k ≤ 2 * u) (cost : u * σ < μ) (one : 1 ≤ E)
    (counting : 2 * (k * σ) + ω * (k / 3 * (ρ - σ)) < τ) (listing : k * (ρ - σ) + μ * E < τ)
    (reduction : ∀ [Model] {good : Filter ℕ} {t : ℝ}, good ≤ atTop → 2 * ρ ≤ t → FindsCliques k v good t →
      (k = 3 → FindsTriangles v good t) → ∀ Q ∈ problems, Solvable good t Q) :
    Gap (smallGraph k σ) (fieldSize (Fintype.card (Pair k))) problems τ μ E := by
  have thirds : (k : ℝ) = 3 * h := by exact_mod_cast parts
  have some : (1 : ℝ) ≤ h := Nat.one_le_cast.2 (by have : 2 ≤ k := Fact.out; omega)
  have side : ρ - σ ≤ h * (ρ - σ) := le_mul_of_one_le_left (by linarith) some
  -- There is room to multiply matrices with an exponent `w` above `ω`, and to list a little more slowly than Eve.
  obtain ⟨t, w, L, faster, above, gap, counting, listing⟩ : ∃ t w L, t < τ ∧ ω < w ∧ μ * E < L ∧
      2 * (k * σ) + w * (h * (ρ - σ)) ≤ t ∧ 3 * (h * (ρ - σ)) + L ≤ t := by
    obtain ⟨t, both, faster⟩ := exists_between (max_lt counting listing)
    obtain ⟨counting, listing⟩ := max_lt_iff.1 both
    have pos : 0 < h * (ρ - σ) := by linarith
    rw [thirds] at counting listing ⊢
    exact ⟨t, (t - 2 * (3 * h * σ)) / (h * (ρ - σ)), t - 3 * (h * (ρ - σ)), faster, (lt_div_iff₀ pos).2 (by linarith),
      by linarith, by rw [div_mul_cancel₀ _ pos.ne']; linarith, by linarith⟩
  have two : 2 ≤ w := (Shared.two_le_matMulExponent ℚ).trans above.le
  have := grows_approxPow nonneg
  refine (affordable_smallGraph _ nonneg table birthday).gap (fun model κ _ _ values good lists => ?_)
    cost one gap faster
  -- Each part is covered by `a` groups.
  have := param_approxPow nonneg
  obtain ⟨a, _, _, _, cover⟩ := exists_groups v vertices nonneg lt.le
  refine reduction lists.large ?_ (lists.zeroWeightClique values parts v cover two above counting listing)
    fun three => ?_
  · -- The count takes at least as long as reading the graph.
    rw [thirds] at counting
    linarith [mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ h * (ρ - σ)), mul_le_mul_of_nonneg_right some nonneg]
  · subst three
    obtain rfl : h = 1 := by omega
    push_cast at counting listing
    exact lists.allEdgesTriangle values.mono v cover two above (by linarith) (by linarith)

end

theorem omega_le_three : ω ≤ 3 := Shared.matMulExponent_le_three ℚ

/-! ## Shortest paths and cliques -/

section
attribute [local instance] Scale.polynomial

theorem gap_of_triangles {σ : ℚ} {τ μ E : ℝ} (nonneg : 0 ≤ (σ : ℝ)) (lt : (σ : ℝ) < 1) (cost : 2 * σ < μ) (one : 1 ≤ E)
    (counting : 6 * σ + ω * (1 - σ) < τ) (listing : 3 * (1 - σ) + μ * E < τ) :
    Gap (smallGraph 3 σ) (fieldSize 3) triangleProblems τ μ E := by
  have gap := gap_of_cliques (k := 3) (h := 1) (u := 2) (τ := τ) rfl (fun N => N) Grows.length (fun _ => inferInstance)
    nonneg lt le_rfl (by norm_num) cost one (by push_cast; linarith) (by push_cast; linarith)
    fun _ le triangles edges => triangles_solvable (by linarith) triangles (edges rfl)
  rwa [show Fintype.card (Pair 3) = 3 by decide] at gap

theorem from_shortestPaths : FromShortestPaths := fun _ _ hard below one secure =>
  let ⟨_, nonneg, lt, counting, _, cost, listing⟩ := balance_triangles omega_le_three hard below one secure
  let gap := gap_of_triangles nonneg lt cost one counting listing
  ⟨gap.keyExchange, gap.oneWayFunction⟩

theorem merkle_from_shortestPaths : MerkleFromShortestPaths := fun _ _ _ _ pos lt cost one counting listing =>
  (gap_of_triangles (by exact_mod_cast pos.le) (by exact_mod_cast lt) cost one counting listing).merkle

/-- Eve can try all the triangles. -/
theorem triangles_broken {σ : ℚ} {e : ℝ} (nonneg : 0 ≤ (σ : ℝ)) (lt : 3 * σ < e) :
    BrokenAt id (triangleProtocol σ) (· ^ e) :=
  (affordable_smallGraph (k := 3) 3 nonneg le_rfl (by norm_num)).broken (by push_cast; linarith) (by exact_mod_cast lt)

theorem from_cliques : FromCliques := fun k γ E six ⟨h, parts⟩ hard below one secure => by
  have : Fact (2 ≤ k) := ⟨by omega⟩
  have many : (6 : ℝ) ≤ k := by exact_mod_cast six
  obtain ⟨σ, nonneg, lt, counting, μ, cost, listing⟩ :=
    balance_cliques (k := k) omega_le_three (by linarith) one_pos hard below one secure
  rw [mul_one] at counting listing
  exact (gap_of_cliques (u := k / 2) parts (fun N => N) Grows.length (fun _ => inferInstance) nonneg lt (by linarith)
    (by linarith) cost one counting listing fun _ le cliques _ => cliques_solvable (by linarith) cliques).keyExchange

end

/-! ## Cuts -/

/-- The variables are split into six groups. -/
theorem from_cuts : FromCuts := fun γ E hard below one secure => by
  let _ := Scale.exponential
  have : Fact (2 ≤ 6) := ⟨by omega⟩
  obtain ⟨σ, nonneg, lt, counting, μ, cost, listing⟩ :=
    balance_cliques (k := (6 : ℕ)) (ρ := 1 / (6 : ℕ)) omega_le_three (by norm_num) (by norm_num) hard below one secure
  rw [show γ * (6 : ℕ) * (1 / (6 : ℕ)) = γ by push_cast; ring] at counting listing
  exact (gap_of_cliques (k := 6) (h := 2) rfl _ (grows_cutVertices (fun _ => rfl) 6)
    (fun _ => param_cutVertices (fun _ => rfl) 6) nonneg lt (by norm_num) (by norm_num) cost one counting listing
    fun large le cliques _ =>
      cuts_solvable (fun _ => rfl) large (by norm_num) (by rwa [mul_one_div] at le) cliques).keyExchange

/-- The conditions on `γ` are open, so they still hold a little below it. -/
theorem exists_weaker_hardness {γ E : ℝ} (hard : (12 - ω) / (15 - 2 * ω) < γ) (secure : E < cliqueExponent γ) :
    ∃ γ' < γ, 0 ≤ γ' ∧ (12 - ω) / (15 - 2 * ω) < γ' ∧ E < cliqueExponent γ' := by
  have three := omega_le_three
  have above : 0 < 3 * γ - ω := by
    rw [div_lt_iff₀ (by linarith)] at hard
    nlinarith
  have continuous : ContinuousAt cliqueExponent γ := by unfold cliqueExponent; fun_prop (disch := exact above.ne')
  obtain ⟨γ', lt, hard', secure'⟩ := ((eventually_gt_nhds hard).and (continuous.eventually_const_lt secure)).exists_lt
  exact ⟨γ', lt, (div_nonneg (by linarith) (by linarith)).trans hard'.le, hard', secure'⟩

/-- The coins of a circuit can be removed at an arbitrarily small loss in the exponent. -/
theorem from_cuts_without_coins : FromCutsWithoutCoins := fun γ E hard below one secure => by
  obtain ⟨γ', lt, nonneg, hard', secure'⟩ := exists_weaker_hardness hard secure
  obtain ⟨l, protocol, μ, pos, gap⟩ := from_cuts γ' E hard' (lt.trans below) one secure'
  obtain ⟨x, hx, secure⟩ := gap.2
  refine ⟨l, protocol, μ, pos, gap.weaken (fun _ => Nat.lt_two_pow_self.le) pos Subset.rfl lt.le le_rfl, x, hx,
    fun P problem => ?_⟩
  filter_upwards [(secure P problem).circuits, cuts_without_coins problem nonneg lt] with N secure fixed hard
  refine secure (mt (fun solver => fixed ?_) hard)
  rwa [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]

end MerklePuzzles
