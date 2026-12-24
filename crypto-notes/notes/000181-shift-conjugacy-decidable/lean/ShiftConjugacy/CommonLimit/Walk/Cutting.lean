import ShiftConjugacy.NegativeCoefficients.SafeSteps
/-!
# Cutting loops off a vertex

In a diagonal graph every edge is a loop. Some of the loops at one vertex can be carried to an isolated vertex by four
row operations over 𝒪, and nothing goes negative on the way, so the operations are safe. This one construction serves
both to put an orbit on a vertex of its own, as Lemma 8.5(b) does, and to rotate it afterwards.
-/
namespace ShiftConjugacy.Walks
open PowerSeries Matrix Finset Filter
open Function (update)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {i j : ι} {x : ι → Series}
  {W W' : SeriesMatrix ι} {a b e w z α β γ δ α' β' γ' δ' : Series}

/-! ## Diagonal graphs, and graphs that are diagonal but for two vertices -/

/-- The presentation of the diagonal graph with loops x. -/
def diagonalGraph (x : ι → Series) : SeriesMatrix ι := diagonal fun i => 1 - x i

theorem one_sub_diagonalGraph (x : ι → Series) (i j : ι) : (1 - diagonalGraph x) i j = if i = j then x i else 0 := by
  simp only [diagonalGraph, Matrix.sub_apply, Matrix.one_apply, diagonal_apply]; split_ifs <;> simp

theorem diagonalGraph_mul (h : ∀ i, constantCoeff (x i) = 0) :
    diagonalGraph x * diagonal (fun i => geomSeries (x i)) = 1 := by
  simp only [diagonalGraph, diagonal_mul_diagonal, mul_geomSeries (h _), diagonal_one]

theorem diagonalGraph_inv (h : ∀ i, constantCoeff (x i) = 0) :
    (diagonalGraph x)⁻¹ = diagonal fun i => geomSeries (x i) :=
  inv_eq_right_inv (diagonalGraph_mul h)

/-- The graph with loops x, except for the edges [[α, β], [γ, δ]] among the vertices i and j. -/
def blockGraph (i j : ι) (x : ι → Series) (α β γ δ : Series) : SeriesMatrix ι := 1 - of fun k l =>
  if k = i then (if l = i then α else if l = j then β else 0)
  else if k = j then (if l = i then γ else if l = j then δ else 0) else if k = l then x k else 0

theorem blockGraph_up (h : i ≠ j) (hα : α' = α + z * γ) (hβ : β' = β - z * (1 - δ)) :
    blockGraph i j x α' β' γ δ = 𝐞 i j z * blockGraph i j x α β γ δ := by
  refine Matrix.ext fun k l => ?_
  simp only [letter_mul_apply, blockGraph, Matrix.sub_apply, Matrix.one_apply, of_apply, h.symm, ite_true, ite_false]
  grind

theorem blockGraph_down (h : i ≠ j) (hγ : γ' = γ - z * (1 - α)) (hδ : δ' = δ + z * β) :
    blockGraph i j x α β γ' δ' = 𝐞 j i z * blockGraph i j x α β γ δ := by
  refine Matrix.ext fun k l => ?_
  simp only [letter_mul_apply, blockGraph, Matrix.sub_apply, Matrix.one_apply, of_apply, ite_true]; grind

theorem blockGraph_diag (h : i ≠ j) : blockGraph i j x α 0 0 δ = diagonalGraph (update (update x i α) j δ) := by
  rw [← sub_sub_cancel 1 (diagonalGraph _), blockGraph]
  congr 1
  refine Matrix.ext fun k l => ?_
  simp only [one_sub_diagonalGraph, of_apply, Function.update_apply]; grind

/-- A set of edges of positive length, possibly infinite. -/
structure Pos (z : Series) : Prop where
  nonneg : 0 ≤ z
  const : constantCoeff z = 0

theorem pos_zero : Pos 0 := ⟨le_rfl, map_zero _⟩

theorem pos_X_pow {k : ℕ} (h : 1 ≤ k) : Pos (X ^ k) := ⟨X_pow_nonneg k, const_of_dvd dvd_rfl h⟩

theorem Pos.add (h : Pos a) (h' : Pos b) : Pos (a + b) := ⟨add_nonneg h.nonneg h'.nonneg, by simp [h.const, h'.const]⟩

theorem Pos.sub (h : Pos a) (h' : Pos b) (hle : b ≤ a) : Pos (a - b) :=
  ⟨sub_nonneg.2 hle, by simp [h.const, h'.const]⟩

theorem Pos.mul (h : Pos a) (h' : 0 ≤ b) : Pos (a * b) := ⟨mul_nonneg h.nonneg h', by simp [h.const]⟩

theorem blockGraph_isGraph (h : i ≠ j) (hx : ∀ k, Pos (x k)) (hα : Pos α) (hβ : 0 ≤ β) (hγ : Pos γ) (hδ : Pos δ) :
    EntriesNonneg (1 - blockGraph i j x α β γ δ) ∧ Acyclic (blockGraph i j x α β γ δ) := by
  refine ⟨fun k l => ?_, fun k => if k = i then 1 else 0, fun k l => ?_⟩ <;>
    simp only [blockGraph, sub_sub_cancel, of_apply]
  · split_ifs <;> simp [hα.nonneg, hβ, hγ.nonneg, hδ.nonneg, (hx k).nonneg]
  · split_ifs <;> simp [hα.const, hγ.const, hδ.const, (hx k).const]

/-! ## What is left after a cut -/

/-- The loops that are left when e is cut off z. Each is one of the other loops, followed by any number of loops e. -/
def remainder (z e : Series) : Series := (z - e) * geomSeries e

theorem one_sub_remainder (he : Pos e) : 1 - remainder z e = geomSeries e * (1 - z) := by
  rw [remainder]; linear_combination -mul_geomSeries he.const

theorem Pos.remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) : Pos (remainder z e) :=
  (hz.sub he h).mul (geomSeries_nonneg he.nonneg)

theorem geomSeries_remainder (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    geomSeries (remainder z e) = (1 - e) * geomSeries z := by
  refine (eq_geomSeries (hz.remainder he h).const ?_).symm
  rw [one_sub_remainder he]
  linear_combination (1 - z) * geomSeries z * mul_geomSeries he.const + mul_geomSeries hz.const

theorem geomSeries_remainder_le (hz : Pos z) (he : Pos e) (h : e ≤ z) :
    geomSeries (remainder z e) ≤ geomSeries z := by
  rw [geomSeries_remainder hz he h, sub_mul, one_mul]
  exact sub_le_self _ (mul_nonneg he.nonneg (geomSeries_nonneg hz.nonneg))

theorem all_update {α : Type} [DecidableEq α] {p : Series → Prop} {x : α → Series} (h : ∀ k, p (x k)) (i : α)
    (hz : p z) (k : α) : p (update x i z k) := by
  rw [Function.update_apply]; split_ifs; exacts [hz, h k]

/-! ## Diagonal frames -/

variable [Radius]

/-- The loops at one vertex of a diagonal frame: the paths that they form have finite norm. -/
structure Loop (z : Series) : Prop where
  pos : Pos z
  star : geomSeries z ∈ 𝒪

theorem Loop.mem (h : Loop z) : z ∈ 𝒪 := mem_𝒪_of_le h.star h.pos.nonneg (le_geomSeries h.pos.nonneg h.pos.const)

theorem loop_zero : Loop 0 := ⟨pos_zero, by simp⟩

theorem Loop.of_geomSeries_le (h : Loop z) (he : Pos e) (hle : geomSeries e ≤ geomSeries z) : Loop e :=
  ⟨he, mem_𝒪_of_le h.star (geomSeries_nonneg he.nonneg) hle⟩

theorem Loop.of_le (h : Loop z) (he : Pos e) (hle : e ≤ z) : Loop e :=
  h.of_geomSeries_le he (geomSeries_mono he.nonneg hle)

theorem Loop.remainder (h : Loop z) (he : Pos e) (hle : e ≤ z) : Loop (remainder z e) :=
  h.of_geomSeries_le (h.pos.remainder he hle) (geomSeries_remainder_le h.pos he hle)

theorem frame_diagonalGraph (h : ∀ i, Loop (x i)) : Frame (diagonalGraph x) := by
  have edges (i j) : Pos ((1 - diagonalGraph x) i j) := by
    rw [one_sub_diagonalGraph]; split_ifs; exacts [(h i).pos, pos_zero]
  refine ⟨MatrixIn.diagonal fun i => sub_mem (one_mem _) (h i).mem, fun i j => (edges i j).nonneg,
    acyclic_of_const fun i j => (edges i j).const, ?_⟩
  rw [diagonalGraph_inv fun i => (h i).pos.const]; exact MatrixIn.diagonal fun i => (h i).star

/-- A letter over 𝒪 that takes a frame to a graph takes it to a frame, and so is safe. -/
theorem frame_step (hc : 0 < c) (h : Frame W) (hij : i ≠ j) (hz : z ∈ 𝒪) (graph : EntriesNonneg (1 - W') ∧ Acyclic W')
    (e : W' = 𝐞 i j z * W) : Frame W' ∧ SafeStep c i j z W W' := by
  have frame : Frame W' := ⟨e ▸ (MatrixIn.letter hz).mul h.mem, graph.1, graph.2, by
    rw [e, Matrix.mul_inv_rev, letter_inv hij]; exact h.inv.mul (MatrixIn.letter (neg_mem hz))⟩
  exact ⟨frame, hij, e, h.safe frame hz hc⟩

/-! ## The four moves -/

/-- **Four letters carry the loops ab from the vertex i to an isolated vertex j**, through five frames. This is
Figure 3, except that other loops e may stay behind. -/
theorem five_matrices (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (ha : 0 ≤ a) (hb : Pos b)
    (he : Pos e) (haO : a ∈ 𝒪) (hbO : b ∈ 𝒪) (hi : x i = e + a * b) : ∃ W₁ W₂ W₃,
    SafeStep c j i (-(b * geomSeries (x i))) (diagonalGraph x) W₁ ∧
    SafeStep c i j (-a) W₁ W₂ ∧
    SafeStep c j i (b * geomSeries e) W₂ W₃ ∧
    SafeStep c i j (a * geomSeries (remainder (x i) e)) W₃
      (diagonalGraph (update (update x i e) j (remainder (x i) e))) := by
  have pos k := (hx k).pos
  have hle : e ≤ x i := by rw [hi]; exact le_add_of_nonneg_right (mul_nonneg ha hb.nonneg)
  have stay := (hx i).of_le he hle
  have leave := (hx i).remainder he hle
  have start : diagonalGraph x = blockGraph i j x (x i) 0 0 0 := by
    rw [blockGraph_diag hij, Function.update_eq_self, ← hj, Function.update_eq_self]
  have frame₀ := start ▸ frame_diagonalGraph hx
  rw [← blockGraph_diag hij, start]
  -- Pull an edge b, from j to i, in from infinity.
  obtain ⟨frame₁, step₁⟩ := frame_step hc frame₀ hij.symm (neg_mem (mul_mem hbO (hx i).star))
    (blockGraph_isGraph hij pos (pos i) le_rfl hb pos_zero)
    (blockGraph_down hij (by linear_combination -b * mul_geomSeries (pos i).const) (by ring))
  -- The loops ab become a cycle through j, with sides a and b.
  obtain ⟨frame₂, step₂⟩ := frame_step hc frame₁ hij (neg_mem haO)
    (blockGraph_isGraph hij pos he ha hb pos_zero)
    (blockGraph_up hij (by linear_combination -hi) (by ring))
  -- The cycle becomes loops at j.
  obtain ⟨frame₃, step₃⟩ := frame_step hc frame₂ hij.symm (mul_mem hbO stay.star)
    (blockGraph_isGraph hij pos he ha pos_zero leave.pos)
    (blockGraph_down hij (by linear_combination b * mul_geomSeries he.const) (by rw [remainder, hi]; ring))
  -- Push the edge a off to infinity.
  obtain ⟨-, step₄⟩ := frame_step hc frame₃ hij (mul_mem haO leave.star)
    (blockGraph_isGraph hij pos he le_rfl pos_zero leave.pos)
    (blockGraph_up hij (by ring) (by linear_combination a * mul_geomSeries leave.pos.const))
  exact ⟨_, _, _, step₁, step₂, step₃, step₄⟩

/-- Keep the loops e and move the others to an isolated vertex. -/
theorem walk_keeping (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (he : Pos e) (hle : e ≤ x i) :
    SafeWalk c (diagonalGraph x) (diagonalGraph (update (update x i e) j (remainder (x i) e))) := by
  obtain ⟨_, _, _, step₁, step₂, step₃, step₄⟩ := five_matrices hc hx hij hj zero_le_one ((hx i).pos.sub he hle) he
    (one_mem _) (sub_mem (hx i).mem ((hx i).of_le he hle).mem) (by ring)
  exact (((SafeWalk.refl.step step₁).step step₂).step step₃).step step₄

/-- **Cut the loops e off, to an isolated vertex.** Move all the loops there, and then all but e back. -/
theorem walk_cutting (hc : 0 < c) (hx : ∀ k, Loop (x k)) (hij : i ≠ j) (hj : x j = 0) (he : Pos e) (hle : e ≤ x i) :
    SafeWalk c (diagonalGraph x) (diagonalGraph (update (update x j e) i (remainder (x i) e))) := by
  have there := walk_keeping hc hx hij hj pos_zero (hx i).pos.nonneg
  rw [remainder, sub_zero, geomSeries_zero, mul_one] at there
  have back := walk_keeping (x := update (update x i 0) j (x i)) hc (all_update (all_update hx i loop_zero) j (hx i))
    hij.symm (by simp [hij]) he (by simpa using hle)
  convert there.trans back using 2
  funext k; simp only [Function.update_apply]; grind

end
end ShiftConjugacy.Walks
