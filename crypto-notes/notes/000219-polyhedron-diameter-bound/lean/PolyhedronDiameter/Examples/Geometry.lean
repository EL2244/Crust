import PolyhedronDiameter.Polyhedra
import PolyhedronDiameter.Recursion

/-!
# Tests of the geometric definitions

The vertices are the extreme points. A system of `n` inequalities has at most `n` facets, so the theorem applies to the
feasible region of every linear program. The graph does not have too many edges: the cube has diameter at least `d`. And
the bound has content for log d in the thousands.
-/

namespace PolyhedronDiameter.Examples
open Finset Module SimpleGraph

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E}

/-- The vertices of a polyhedron are its extreme points. -/
theorem vertices_eq_extremePoints (hQ : IsPolyhedron Q) : vertices Q = Q.extremePoints ℝ := by
  obtain ⟨k, a, β, rfl⟩ := hQ
  have I := Inequalities.ofSystem a β
  refine exposedPoints_subset_extremePoints.antisymm fun v hv =>
    I.mem_vertices.2 ⟨hv.1, (Submodule.eq_bot_iff _).2 fun e he => ?_⟩
  -- Along a direction that keeps the tight inequalities tight, one can move both ways.
  obtain ⟨s, hs, up⟩ := I.exists_move hv.1 he
  obtain ⟨t, ht, down⟩ := I.exists_move hv.1 (Submodule.neg_mem _ he)
  have between : v ∈ openSegment ℝ (v + s • e) (v + t • -e) :=
    mem_openSegment_iff_div.2 ⟨t, s, ht, hs, by match_scalars <;> field⟩
  simpa [hs.ne'] using hv.2 up down between

/-- A system of `n` inequalities has at most `n` facets. -/
theorem facets_le {n : ℕ} (a : Fin n → E →ₗ[ℝ] ℝ) (β : Fin n → ℝ) : (facets {p | ∀ i, a i p ≤ β i}).encard ≤ n := by
  simpa using (Inequalities.ofSystem a β).facets_le_card

end

/-- Lemma 9.2 for the region `A x ≤ b` of a linear program with `d` variables and `n` constraints, with no mention of
dimension or facets. -/
theorem linear_program_diameter {d n : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    (graph {x | A.mulVec x ≤ b}).ediam < F d n := by
  have I : Inequalities {x | A.mulVec x ≤ b} (Fin n) := .ofSystem (fun i => (LinearMap.proj i).comp A.mulVecLin) b
  exact IsLabeling.ediam_lt { I.isLabeling with
    rank := fun v T hT => (I.isLabeling.rank v T hT).trans ((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℝ)) }
    (Fintype.card_fin n).le

/-- The first bound of Theorem 1.1 for a linear program, in Mathlib's terms alone. Any two extreme points of the region
`A x ≤ b` are joined by a chain of at most (2n)^(2010 √log 2d) segments, each of which is a face of the region. -/
theorem linear_program_paths {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    {u v : Fin d → ℝ} (hu : u ∈ {x | A.mulVec x ≤ b}.extremePoints ℝ) (hv : v ∈ {x | A.mulVec x ≤ b}.extremePoints ℝ) :
    ∃ (k : ℕ) (p : ℕ → Fin d → ℝ), k ≤ (2 * n : ℝ) ^ (2010 * √(Real.logb 2 (2 * d))) ∧ p 0 = u ∧ p k = v ∧
      ∀ i < k, IsExposed ℝ {x | A.mulVec x ≤ b} (segment ℝ (p i) (p (i + 1))) := by
  have hQ : IsPolyhedron {x | A.mulVec x ≤ b} := ⟨n, fun i => (LinearMap.proj i).comp A.mulVecLin, b, rfl⟩
  rw [← vertices_eq_extremePoints hQ] at hu hv
  have short := (edist_le_ediam (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).trans_lt (linear_program_diameter A b)
  obtain ⟨p, length⟩ := exists_walk_of_edist_ne_top short.ne_top
  rw [← length, Nat.cast_lt] at short
  refine ⟨p.length, fun i => p.getVert i, (Nat.cast_le.2 short.le).trans (F_le_rpow hd hn), by simp, by simp, fun i hi => ?_⟩
  obtain edge | edge := (p.adj_getVert_succ hi).2
  exacts [edge, by rwa [segment_symm]]

/-! ## The cube -/

variable {d : ℕ}

/-- The unit cube. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc 0 1

theorem mem_cube {p : Fin d → ℝ} : p ∈ cube d ↔ ∀ i, 0 ≤ p i ∧ p i ≤ 1 := forall_and.symm

/-- It is given by `2 * d` inequalities. -/
theorem cube_eq (d : ℕ) :
    ∃ (a : Fin (d + d) → (Fin d → ℝ) →ₗ[ℝ] ℝ) (β : Fin (d + d) → ℝ), cube d = {p | ∀ i, a i p ≤ β i} := by
  refine ⟨Fin.addCases (fun i => -LinearMap.proj i) LinearMap.proj, Fin.addCases 0 1, Set.ext fun p => ?_⟩
  simp only [mem_cube, Set.mem_ofPred_eq, Fin.forall_fin_add, Fin.addCases_left, Fin.addCases_right]
  simp [forall_and]

theorem dim_cube (d : ℕ) : dim (cube d) = d := by
  suffices vectorSpan ℝ (cube d) = ⊤ by rw [dim, this, finrank_top, finrank_fin_fun]
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le, Set.range_subset_iff]
  intro i
  simpa using vsub_mem_vectorSpan ℝ (s := cube d) (p₁ := Pi.single i 1) (p₂ := 0)
    (mem_cube.2 fun j => by by_cases e : j = i <;> simp [e]) ⟨le_rfl, zero_le_one⟩

/-- The origin and the opposite corner are vertices. -/
theorem corner_mem_vertices {t : ℝ} (corner : t = 0 ∨ t = 1) : (fun _ => t) ∈ vertices (cube d) := by
  rw [vertices_eq_extremePoints ⟨_, cube_eq d⟩, cube, ← Set.pi_univ_Icc, extremePoints_pi]
  exact fun _ _ => (Set.extremePoints_Icc zero_le_one).ge corner

/-- Only one coordinate changes along an edge, so the sum of the coordinates changes by at most one. -/
theorem sum_le_of_edge {u v : Fin d → ℝ} (edge : IsExposed ℝ (cube d) (segment ℝ u v)) : |∑ i, v i - ∑ i, u i| ≤ 1 := by
  obtain rfl | ne := eq_or_ne v u
  · simp
  obtain ⟨i, differs⟩ := Function.ne_iff.1 ne
  obtain ⟨c, best⟩ := edge ⟨u, left_mem_segment ℝ u v⟩
  have hu := best.le (left_mem_segment ℝ u v)
  have hv := best.le (right_mem_segment ℝ u v)
  rw [segment_eq_image'] at best
  -- Exchanging the coordinate `i` of the two ends gives two points of the cube with the same sum, hence of the edge.
  have exchange {p q} (hp : p ∈ cube d) (hq : q ∈ cube d) : Function.update p i (q i) ∈ cube d := mem_cube.2 fun j => by
    obtain rfl | other := eq_or_ne j i
    · simpa using mem_cube.1 hq j
    · simpa [other] using mem_cube.1 hp j
  have same : c (Function.update u i (v i)) + c (Function.update v i (u i)) = c u + c v := by
    rw [← map_add, ← map_add]
    refine congrArg c (funext fun j => ?_)
    by_cases e : j = i <;> simp [e, add_comm]
  obtain ⟨s, -, on⟩ := best.ge ⟨exchange hu.1 hv.1, fun q hq => by linarith [hu.2 q hq, hv.2 _ (exchange hv.1 hu.1)]⟩
  obtain rfl : s = 1 := by
    have : u i + s * (v i - u i) = v i := by simpa using congrFun on i
    exact mul_right_cancel₀ (sub_ne_zero.2 differs) (by linarith)
  rw [← sum_sub_distrib, Fintype.sum_eq_single i fun j other => sub_eq_zero.2 (by simpa [other] using congrFun on j), abs_le]
  constructor <;> linarith [mem_cube.1 hu.1 i, mem_cube.1 hv.1 i]

/-- **The cube shows that Δ(d, 2d) ≥ d.** -/
theorem le_Δ (d : ℕ) : d ≤ Δ d (2 * d) := by
  have slow {u v} (p : (graph (cube d)).Walk u v) : ∑ i, v.1 i - ∑ i, u.1 i ≤ p.length := by
    induction p with
    | nil => simp
    | cons edge p ih =>
      rw [Walk.length_cons, Nat.cast_succ]
      rcases edge.2 with edge | edge <;> linarith [(abs_le.1 (sum_le_of_edge edge)).1, (abs_le.1 (sum_le_of_edge edge)).2]
  let origin : vertices (cube d) := ⟨_, corner_mem_vertices (.inl rfl)⟩
  let opposite : vertices (cube d) := ⟨_, corner_mem_vertices (.inr rfl)⟩
  have far : d ≤ (graph (cube d)).edist origin opposite := le_iInf fun p => by simpa [origin, opposite] using slow p
  obtain ⟨a, β, e⟩ := cube_eq d
  refine le_iSup_of_le d <| le_iSup_of_le (cube d) <| le_iSup_of_le ⟨⟨_, a, β, e⟩, ⟨_, origin.2⟩, dim_cube d, ?_⟩ <|
    far.trans edist_le_ediam
  rw [e, two_mul]
  exact facets_le a β

/-- The cube has exactly `2 * d` facets. -/
theorem facets_cube (d : ℕ) : (facets (cube d)).encard = (2 * d : ℕ) := by
  obtain ⟨a, β, e⟩ := cube_eq d
  refine le_antisymm (by rw [e, two_mul]; exact facets_le a β) ?_
  have whole : affineSpan ℝ (cube d) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (Set.nonempty_Icc.2 zero_le_one)).2
      (Submodule.eq_top_of_finrank_eq ((dim_cube d).trans (finrank_fin_fun ℝ).symm))
  let I : Inequalities (cube d) (Fin d ⊕ Fin d) :=
    ⟨Sum.elim (fun i => -LinearMap.proj i) LinearMap.proj, Sum.elim 0 1,
      fun hp => by simpa [forall_and] using mem_cube.1 hp, fun _ all => mem_cube.2 (by simpa [forall_and] using all)⟩
  have needed : I.Irredundant := by
    rintro (i | i)
    · refine ⟨Pi.single i (-1), whole ▸ trivial, by simp [I], ?_⟩
      rintro (j | j) ne
      · have : j ≠ i := by simpa using ne
        simp [I, this]
      · by_cases same : j = i <;> simp [I, same]
    · refine ⟨Pi.single i 2, whole ▸ trivial, by simp [I], ?_⟩
      rintro (j | j) ne
      · by_cases same : j = i <;> simp [I, same]
      · have : j ≠ i := by simpa using ne
        simp [I, this]
  simpa [two_mul] using needed.card_le_facets

/-- With fewer than `d` facets there is no vertex. -/
theorem Δ_eq_zero {d n : ℕ} (few : n < d) : Δ d n = 0 := by
  refine le_antisymm (iSup_le fun _ => iSup_le fun _ => iSup_le fun ⟨hQ, ⟨_, hv⟩, dimension, count⟩ => ?_) bot_le
  exact absurd (dimension ▸ hQ.dim_le count hv) few.not_ge

/-! ## Where the bound overtakes halving -/

/-- Corollary 9.1(a) for n = 2d, when d is a power of two. -/
theorem F_le_two_pow {r s L m : ℕ} (hr : 1 ≤ r) (hs : r ^ 6 ≤ 2 ^ s) (hm : L + 1 < r * m) :
    F (2 ^ L) (2 * 2 ^ L) ≤ 2 ^ (((6 * r + 49 + s) * (5 * r) + L * 5) * m) := by
  have cost : M r (2 ^ L) ≤ 2 ^ ((6 * r + 49 + s) * (5 * r) + L * 5) := by
    rw [M, pow_add _ _ (L * 5), pow_mul 2 _ (5 * r), pow_mul 2 L, pow_add _ _ s]
    gcongr
  have few : 2 * 2 ^ L < (2 ^ r) ^ m := by
    rw [← pow_succ', ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two hm
  exact (F_le_pow hr Nat.one_le_two_pow m _ few).trans ((Nat.pow_le_pow_left cost m).trans_eq (pow_mul ..).symm)

/-- For log d = 4000 and n = 2d, the diameter is less than d^1950. -/
theorem below_halving {L : ℕ} (hL : L = 4000) : Δ (2 ^ L) (2 * 2 ^ L) < ((2 ^ L) ^ 1950 : ℕ) := by
  refine (polyhedron_bound _ _).trans_le (Nat.cast_le.2 ?_)
  rw [← pow_mul]
  exact (F_le_two_pow (r := 25) (s := 28) (m := 161) (by norm_num) (by norm_num) (by omega)).trans
    (Nat.pow_le_pow_right two_pos (by norm_num [hL]))

section
/-! Kalai and Kleitman bound Δ(d + 1, n + 1) by Δ(d, n) + 2 Δ(d + 1, ⌊(n + 1) / 2⌋) + 2, and Δ(d, n) will do when half of
the facets are too few for a vertex. A solution `f` of this recursion may start from any values in dimension three. -/
variable {f : ℕ → ℕ → ℕ} (facet : ∀ d n, 3 ≤ d → f d n ≤ f (d + 1) (n + 1))
  (step : ∀ d n, 3 ≤ d → d + 1 ≤ (n + 1) / 2 → f d n + 2 * f (d + 1) ((n + 1) / 2) + 2 ≤ f (d + 1) (n + 1))
include facet step

/-- Each halving of the excess `e` of facets is made in any of about `2 ^ k` dimensions. -/
theorem le_of_recursion (k : ℕ) : ∀ d e, 4 * 2 ^ k ≤ d → (k + 1) * (8 * 2 ^ k) ≤ e → 2 ^ (k + 1).choose 2 ≤ f d (d + e) := by
  have down {d d'} (e) (low : 3 ≤ d) (le : d ≤ d') : f d (d + e) ≤ f d' (d' + e) := by
    induction d', le using Nat.le_induction with
    | base => rfl
    | succ d' le ih => exact ih.trans (add_right_comm d' e 1 ▸ facet _ _ (low.trans le))
  induction k with
  | zero =>
    intro d e hd he
    have first := step 3 (3 + e) le_rfl (by omega)
    rw [add_right_comm 3 e 1] at first
    exact le_trans (by omega : 1 ≤ f (3 + 1) (3 + 1 + e)) (down e (by norm_num) hd)
  | succ k ih =>
    intro d e hd he
    obtain ⟨a, ha⟩ : ∃ a, a = 4 * 2 ^ k := ⟨_, rfl⟩
    have four : 4 ≤ a := ha ▸ Nat.le_mul_of_pos_right 4 (Nat.two_pow_pos k)
    have room : 2 * ((k + 1) * (8 * 2 ^ k)) + 4 * a ≤ e := le_of_eq_of_le (by rw [ha]; ring) he
    have sum (j) (hj : j ≤ a) : j * 2 ^ (k + 1).choose 2 ≤ f (a + j) (a + j + e) := by
      induction j with
      | zero => simp
      | succ j ih' =>
        have half := ih (a + j + 1) ((a + j + e + 1) / 2 - (a + j + 1)) (by omega) (by omega)
        have := step (a + j) (a + j + e) (by omega) (by omega)
        have := ih' (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at half
        rw [add_mul, ← add_assoc, add_right_comm _ 1 e]
        omega
    refine le_trans ?_ ((sum a le_rfl).trans (down e (by omega) (by omega)))
    rw [Nat.choose_succ_succ' (k + 1), Nat.choose_one_right, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)

/-- For log d = 4000 and n = 2d, the recursion gives nothing below d^1985. -/
theorem le_of_halving_recursion {L : ℕ} (hL : L = 4000) : (2 ^ L) ^ 1985 ≤ f (2 ^ L) (2 * 2 ^ L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 15 := ⟨3985, hL⟩
  rw [two_mul, ← pow_mul]
  refine (Nat.pow_le_pow_right two_pos ?_).trans (le_of_recursion facet step k _ _ (by rw [pow_add]; omega) ?_)
  · obtain rfl : k = 3985 := by omega
    norm_num [Nat.choose_two_right]
  · exact (Nat.mul_le_mul_right _ (show k + 1 ≤ 4096 by omega)).trans_eq (by ring)

end

end PolyhedronDiameter.Examples
