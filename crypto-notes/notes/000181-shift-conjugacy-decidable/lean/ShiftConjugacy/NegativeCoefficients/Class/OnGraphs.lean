import ShiftConjugacy.NegativeCoefficients.Class.WellDefined
import ShiftConjugacy.NegativeCoefficients.SafeSteps
/-!
On a rich graph, χ is the class of the graph. The hub can be moved into place by recodings, so that we never leave the
graphs: its edges are pushed far out, and each isolated vertex is put in the middle of a spare loop. In that place
nothing has to be forbidden, and Proposition 6.1(b) applies.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (P : Room f) (mark : Matrix τ (Option ι) Series) {D : Hub ι} {ε : ℝ} {x y : ι → Series}

/-- Every entry is small, and its shortest edge has length `K`. -/
def Thin (K : ℕ) (ε : ℝ) (a : ι → Series) : Prop := ∀ j, X ^ K ∣ a j ∧ X ^ K ≤ a j ∧ NormLE (a j) ε

/-- The paths through the satellites have finite norm and every large length. So the edges out of the hub become thin
when they are pushed far enough. -/
theorem thin_push (h : RichHub D) (hV : MatrixIn 𝒪 D.W⁻¹) (hε : 0 < ε) : ∀ᶠ K in atTop, Thin K ε (D.push K).a := by
  have paths := h.isPolynomial.a.to𝒪.vecMul hV
  have tends := ((converges_truncateVec paths).const_sub paths).vecMul h.W.polys.to𝒪
  rw [sub_self, zero_vecMul] at tends
  refine eventually_all.2 fun j => ?_
  filter_upwards [eventually_ge_atTop 1, (h.row j).eventually_ge_atTop 1, (tends j).normLE (normLE_zero le_rfl) hε]
    with K pos path small
  have nonneg := ((h.push pos).a j).nonneg
  rw [Hub.push_a h.W] at nonneg ⊢
  exact ⟨dvd_front _ _ _ _, X_pow_le nonneg (by rw [h.W.coeff_front]; exact path), small⟩

/-- Two moves at the hub form a chain if there is a graph before, between and after them. -/
theorem chain_hubMove (h0 : PlainHub D) (h1 : PlainHub (D.hubMove x 0)) (h2 : PlainHub (D.hubMove x y))
    (hx : VectorIn polys x) (hy : VectorIn polys y) : Chain D.mat mark (D.hubMove x y).mat (mark * hubCol y) := by
  simpa only [Matrix.mul_one] using
    ((D.move_row hx).chain h0.presentation h1.presentation mark).trans
      ((D.move_col x hy).chain h1.presentation h2.presentation _)

/-- Recoding the edges on both sides of the hub up to a late time makes them thin. -/
theorem eventually_thin (h : RichHub D) (hV : MatrixIn 𝒪 D.W⁻¹) (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∃ x y, VectorIn polys x ∧ VectorIn polys y ∧
      PlainHub (D.hubMove x y) ∧ Chain D.mat mark (D.hubMove x y).mat (mark * hubCol y) ∧
      Thin K ε (D.hubMove x y).a ∧ Thin K ε (D.hubMove x y).b := by
  have hV' : MatrixIn 𝒪 D.Wᵀ⁻¹ := transpose_nonsing_inv D.W ▸ hV.transpose
  filter_upwards [eventually_ge_atTop 1, thin_push h hV hε, thin_push h.flip hV' hε] with K pos exits entrances
  have plain := ((h.push pos).flip.push pos).flip
  rw [Hub.push.eq_1 (Hub.flip _), Hub.flip_hubMove, Hub.flip_row, Hub.push_b] at plain
  change PlainHub ((D.hubMove _ 0).hubMove 0 (truncateVec K (D.W⁻¹ *ᵥ D.b))) at plain
  rw [Hub.hubMove_hubMove, add_zero, zero_add] at plain
  rw [Hub.push, Hub.flip_row, ← Hub.flip_hubMove] at entrances
  exact ⟨_, _, truncateVec_polys _ _, truncateVec_polys _ _, plain,
    chain_hubMove mark h.toPlainHub (h.push pos) plain (truncateVec_polys _ _) (truncateVec_polys _ _),
    exits, entrances⟩

/-- Then the first returns shorter than `K` are loops. -/
theorem Thin.le_loops {K : ℕ} {z : Series} (thin : Thin K ε D.a) (h : PlainHub D) (short : truncate K z = z)
    (le : z ≤ D.firstReturns) : z ≤ D.h := fun k => by
  by_cases hk : k < K
  · rw [← coeff_congr (Hub.dvd_firstReturns_sub fun j => (thin j).1) hk]; exact le k
  · rw [← short, coeff_truncate, ite_eq_right hk]; exact coeff_nonneg h.h.nonneg k

/-- **Proposition 6.1(b).** If a graph has the loops of the room, and light edges at the hub that include the entrances
and exits, then χ is its own class. The pair (0, Z) is suitable too, so nothing need be forbidden. -/
theorem class_of_above {m : ι → ℕ} {B : ℝ} (h : PlainHub D) (hf : D.firstReturns = f) (hB : 1 ≤ B)
    (hV : ∀ i j, NormLE (D.W⁻¹ i j) B)
    (hε : B * ∑ _j : ι, ε ≤ P.δ / 4) (hh : P.g + 2 * X ^ P.p ≤ D.h)
    (ha : ∀ j, X ^ m j ≤ D.a j ∧ NormLE (D.a j) ε) (hb : ∀ j, X ^ m j ≤ D.b j ∧ NormLE (D.b j) ε) :
    signedClass P D mark = chainClass D.mat mark := by
  have side : ∀ a : ι → Series, (∀ j, X ^ m j ≤ a j ∧ NormLE (a j) ε) → Side P (fun _ => ε) m a := fun a h =>
    ⟨fun j => (h j).2, fun j => r_pow_le (h j).1 (h j).2,
      fun j => positivePart_of_nonpos (sub_nonpos.2 (h j).1) (P.bound_pos _).le⟩
  have placed : Placed P (P.δ / 4) (fun _ => ε) m m D :=
    ⟨h.isPolynomial, h.W.acyclic, hf, ⟨B, hB, hε, hV⟩, side _ ha, side _ hb,
      fun i j => h.W.nonneg.positivePart i j (P.bound_pos _).le⟩
  have hm := placed.a.length_pos placed.full.weight_lt_one
  have le : ∀ {u v : Series} {k : ℕ}, u ≤ v → u - v ≤ X ^ k * P.geomSum 0 := fun h =>
    (sub_nonpos.2 h).trans (mul_nonneg (X_pow_nonneg _) (P.geomSum_nonneg 0))
  have without_Y := P.suitable h.isPolynomial placed.full.acyclic_mat hm hm (le hh) (fun j => le (ha j).1)
    (fun j => le (hb j).1)
    fun i j => le (sub_nonneg.1 (h.W.nonneg i j))
  rw [P.Y_zero] at without_Y
  rw [placed.class_eq]
  exact Set.ext fun _ => (eventually_congr (placed.full.suitable.mono fun _ d => by
    rw [(d.chain_to_presentation without_Y h.presentation mark).class_eq])).trans eventually_const

theorem edges_padVec {a : ι → Series} (h : ∀ j, Edges (a j)) (e : ι ↪ κ) (k : κ) : Edges (padVec e a k) := by
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rw [padVec_apply]; exact h i
  · rw [padVec_out e a hk]; exact .zero

/-! ## Isolated vertices -/

/-- Loops u · u at the hub can be led through the isolated vertices, with the edges `u` there and back. -/
theorem insert_isolated (h : PlainHub D) (e : ι ↪ κ) {u : κ → Series} (hu : ∀ k, Edges (u k)) (h0 : ∀ i, u (e i) = 0)
    (hh : u ⬝ᵥ u ≤ D.h) :
    (D.pad e).hubMove (-u) (-u) = ⟨D.h - u ⬝ᵥ u, padVec e D.a + u, padVec e D.b + u, pad e D.W⟩ ∧
    PlainHub ((D.pad e).hubMove (-u) (-u)) ∧
    Chain D.mat mark ((D.pad e).hubMove (-u) (-u)).mat (padCols e.optionMap mark * hubCol (-u)) := by
  -- The vector `u` lives on the isolated vertices, so it meets nothing in the old graph.
  have apart : u ᵥ* inclusion e = 0 := funext fun i => by simp [vecMul, dotProduct, inclusion, h0]
  have uW (N) : u ᵥ* pad e N = u := by
    simp only [pad, vecMul_add, ← vecMul_vecMul, apart, zero_vecMul, vecMul_one, add_zero]
  have Wu : pad e D.W *ᵥ u = u := by rw [← vecMul_transpose, ← pad_transpose, uW]
  have ub (b) : u ⬝ᵥ padVec e b = 0 := by rw [padVec, dotProduct_mulVec, apart, zero_dotProduct]
  have au : padVec e D.a ⬝ᵥ u = 0 := by rw [dotProduct_comm, ub]
  have row : (D.pad e).hubMove (-u) 0 = ⟨D.h, padVec e D.a + u, padVec e D.b, pad e D.W⟩ := by
    simp [Hub.hubMove, Hub.pad, neg_vecMul, uW, ub]
  have col : (D.pad e).hubMove (-u) (-u) = ⟨D.h - u ⬝ᵥ u, padVec e D.a + u, padVec e D.b + u, pad e D.W⟩ := by
    simp [Hub.hubMove, Hub.pad, neg_vecMul, mulVec_neg, uW, Wu, ub, au, sub_eq_add_neg]
  have loops : Edges (u ⬝ᵥ u) := edges_sum fun k => (hu k).mul (hu k)
  have before : PlainHub (D.pad e) := ⟨h.h, edges_padVec h.a e, edges_padVec h.b e, h.W.pad e⟩
  have between : PlainHub ((D.pad e).hubMove (-u) 0) := by
    rw [row]; exact ⟨h.h, fun k => (before.a k).add (hu k), before.b, before.W⟩
  have after : PlainHub ((D.pad e).hubMove (-u) (-u)) := by
    rw [col]
    exact ⟨⟨sub_mem h.h.mem loops.mem, sub_nonneg.2 hh, by simp [h.h.const, loops.const]⟩,
      fun k => (before.a k).add (hu k), fun k => (before.b k).add (hu k), before.W⟩
  have polynomial : VectorIn polys (-u) := VectorIn.neg fun k => (hu k).mem
  exact ⟨col, after, Chain.trans (D.mat_pad e ▸ Chain.pad _ h.presentation)
    (chain_hubMove _ before between after polynomial polynomial)⟩

/-- An edge of length `n` for each isolated vertex. -/
def newEdges (e : ι ↪ κ) (n : ℕ) (k : κ) : Series := if ∃ i, e i = k then 0 else X ^ n

/-- The numbers of first returns grow, so at a large length there is one to spare for each isolated vertex. -/
theorem eventually_spare_returns (grows : Grows f) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, P.g + 2 * X ^ P.p + newEdges e n ⬝ᵥ newEdges e n ≤ f := by
  have reserved : P.g + 2 * X ^ P.p ∈ polys := by have := P.edges.mem; rw [two_mul]; mem
  obtain ⟨n₀, late⟩ := eventually_atTop.1 ((mem_polys.1 reserved).and (grows.eventually_ge_atTop (Fintype.card κ)))
  refine (eventually_ge_atTop n₀).mono fun n hn k => ?_
  have needed : newEdges e n ⬝ᵥ newEdges e n ≤ ∑ _k : κ, X ^ (n + n) := sum_le_sum fun k _ => by
    rw [newEdges]; split_ifs <;> simp [← pow_add]
  have needed := le_iff_coeff.1 needed k
  have := le_iff_coeff.1 P.le k
  have := late k
  rw [map_sum, sum_const, coeff_X_pow, card_univ, nsmul_eq_mul] at needed
  rw [map_add]
  split_ifs at needed <;> omega

/-- With the new edges, every satellite has a light edge at the hub, of a known length. -/
theorem Thin.add_newEdges {K n : ℕ} {a : ι → Series} (thin : Thin K (r ^ n) a) (e : ι ↪ κ) (k : κ) :
    X ^ (if ∃ i, e i = k then K else n) ≤ (padVec e a + newEdges e n) k ∧
      NormLE ((padVec e a + newEdges e n) k) (r ^ n) := by
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · simpa [newEdges] using (thin i).2
  · simpa [newEdges, padVec_out e a hk, hk] using normLE_X_pow n

/-- **On a rich hub, with any number of isolated vertices added, χ is the class of the graph.** -/
theorem class_of_richHub (h : RichHub D) (hf : D.firstReturns = f) (hV : MatrixIn 𝒪 D.W⁻¹) (e : ι ↪ κ) :
    signedClass P (D.pad e) (padCols e.optionMap mark) = chainClass D.mat mark := by
  obtain ⟨B, hB, paths⟩ := ((eventually_ge_atTop 1).and (hV.pad e).eventually_normLE).exists
  rw [← pad_inv h.W.acyclic.unit] at paths
  -- Choose n so large that edges of weight r^n are light enough, and that there are spare first returns of length 2n.
  have tends := (tendsto_finsetSum (univ : Finset κ) fun _ _ =>
    tendsto_pow_atTop_nhds_zero_of_lt_one Radius.pos.le Radius.lt_one).const_mul B
  rw [sum_const_zero, mul_zero] at tends
  obtain ⟨n, pos, spare, light⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_spare_returns P (hf ▸ h.firstReturns) e).and <|
    tends.eventually (gt_mem_nhds (div_pos P.δ_pos four_pos))).exists
  have edges (k) : Edges (newEdges e n k) := Edges.zero.ite (edges_X_pow pos)
  have new : VectorIn polys (newEdges e n) := fun k => (edges k).mem
  have reserved : Edges (P.g + 2 * X ^ P.p) := by
    rw [two_mul]; exact P.edges.add ((edges_X_pow P.p_pos).add (edges_X_pow P.p_pos))
  -- Push the edges at the hub out until they are that light, and all the first returns that we need are loops.
  obtain ⟨K, short, x, y, hx, hy, plain, pushing, exits, entrances⟩ :=
    ((truncate_eq_self (add_mem reserved.mem (new.dot new))).and (eventually_thin mark h hV (r_pow_pos n))).exists
  have returns := (Hub.firstReturns_hubMove h.W.acyclic.unit x y).trans hf
  have loops := exits.le_loops plain short (spare.trans_eq returns.symm)
  -- Lead the spare loops through the isolated vertices.
  obtain ⟨result, plain', inserting⟩ := insert_isolated (mark * hubCol y) plain e edges (fun i => by simp [newEdges])
    ((le_add_of_nonneg_left reserved.nonneg).trans loops)
  -- These were moves at the hub, which keep χ, and they form a chain, which keeps the class of the graph.
  rw [pushing.class_eq, inserting.class_eq, ← class_hubMove P _ _ (hx.padVec e) (hy.padVec e), ← Hub.pad_hubMove,
    padCols_mul_hubCol, ← class_hubMove P _ _ new.neg new.neg]
  refine class_of_above P _ (m := fun k => if ∃ i, e i = k then K else n) plain'
    ((Hub.firstReturns_hubMove (D := (D.hubMove x y).pad e) plain'.W.acyclic.unit _ _).trans
      ((Hub.firstReturns_pad plain.W.acyclic.unit e).trans returns)) hB paths light.le ?_ ?_ ?_ <;> rw [result]
  exacts [le_sub_iff_add_le.2 loops, exits.add_newEdges e, entrances.add_newEdges e]

end
end ShiftConjugacy.Signed
