import RigidMatrices.Claims.Values
import RigidMatrices.RankCode

/-!
# Running the tests of the rank-metric code

The program computes the syndrome of a matrix exactly, and the condensed norm form up to low rank, block by block.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset RankCode

variable {K α : Type} [Field K] [Fintype K] {κ : Constants K} {P : Run κ α → Prop} {e : Run κ α → ℕ} {j j' T A B : ℕ}
  {M M' : ∀ r : Run κ α, Matrix ℕ ℕ r.L}

/-- Every block that the tests look at is approximated. -/
def BlocksApproximated (P : Run κ α → Prop) (e : Run κ α → ℕ) (j : ℕ) (M : ∀ r : Run κ α, Matrix ℕ ℕ r.L) : Prop :=
  ∀ a < κ.grid.size, ∀ b < κ.grid.size, Approximated P e j fun r => block r.N (M r) a b

namespace BlocksApproximated

/-! ## Computing block by block -/

theorem layout {y : κ.grid.Slot → ∀ r : Run κ α, Square r.N r.L} (h : ∀ i, Approximated P e j (y i))
    (room : j ≤ κ.length) (t : ℕ) : BlocksApproximated P e j fun r => κ.grid.layout (y · r) t := fun a _ b _ => by
  simp only [Grid.layout, block_ofBlocks]
  split_ifs
  exacts [h _, .zero room]

theorem add (h : BlocksApproximated P e j M) (h' : BlocksApproximated P e j M') :
    BlocksApproximated P e j fun r => M r + M' r := fun a ha b hb => (h a ha b hb).add (h' a ha b hb)

theorem sub (h : BlocksApproximated P e j M) (h' : BlocksApproximated P e j M') :
    BlocksApproximated P e j fun r => M r - M' r := fun a ha b hb =>
  ((h a ha b hb).add (h' a ha b hb).neg).congr fun _ => block_sub.trans (sub_eq_add_neg _ _)

theorem raise (h : BlocksApproximated P e j M) (le : j ≤ j') (room : j' ≤ κ.length) : BlocksApproximated P e j' M :=
  fun a ha b hb => (h a ha b hb).raise le room

/-- A product is approximated if all the products of its blocks are. -/
theorem of_products (le : T ≤ κ.grid.size) (room : j ≤ κ.length)
    (h : ∀ a < κ.grid.size, ∀ c < κ.grid.size, ∀ b < κ.grid.size,
      Approximated P e j fun r => block r.N (M r) a c * block r.N (M' r) c b) :
    BlocksApproximated P e j fun r => mulBelow (T * r.N) (M r) (M' r) := fun a ha b hb =>
  (Approximated.sum (range T) (fun c hc => h a ha c ((mem_range.1 hc).trans_le le) b hb) room).congr
    fun _ => block_mulBelow

theorem mul (h : BlocksApproximated P Run.error j M) (h' : BlocksApproximated P Run.error j M')
    (room : j + j ≤ κ.length) :
    BlocksApproximated P Run.error (j + j) fun r => mulBelow (κ.grid.rows * r.N) (M r) (M' r) :=
  of_products (Nat.le_add_right _ _) room fun a ha c hc b hb => (h a ha c hc).mul (h' c hc b hb) room

/-- Multiplication by fixed matrices on both sides. -/
theorem between (h : BlocksApproximated P e j M) (left right : Fin 4) (le : T ≤ κ.grid.size)
    (room : j + 2 * (κ.stages * κ.σ.full) ≤ κ.length) : BlocksApproximated P e (j + 2 * (κ.stages * κ.σ.full)) fun r =>
      mulBelow (κ.grid.rows * r.N) (r.code.fixed left) (mulBelow (T * r.N) (M r) (r.code.fixed right)) := by
  rw [two_mul, ← add_assoc] at room ⊢
  have inner : BlocksApproximated P e (j + κ.stages * κ.σ.full) fun r =>
      mulBelow (T * r.N) (M r) (r.code.fixed right) :=
    of_products le (by omega) fun a ha c hc b hb => ((h a ha c hc).fixed_mul right hc hb (by omega)).2
  exact of_products (Nat.le_add_right _ _) room fun a ha c hc b hb => ((inner c hc b hb).fixed_mul left ha hc room).1

/-- The quadratic form at most triples the level. -/
theorem quadraticForm (h : BlocksApproximated P Run.error j M) (h' : BlocksApproximated P Run.error j M')
    (high : κ.σ.full ≤ j) (room : 3 * j ≤ κ.length) :
    BlocksApproximated P Run.error (3 * j) fun r => quadraticForm (κ.grid.rows * r.N) r.code.γ (M r) (M' r) := by
  refine (((h.mul h (by omega)).add (h.mul h' (by omega))).raise (by omega) room).add fun a ha b hb => ?_
  have last := (h'.mul h' (by omega) a ha b hb).stored_mul (·.setting.explains.gamma) (by omega)
  exact (last.raise (by omega) room).congr fun r => Matrix.ext fun u v => by rw [Matrix.diagonal_mul]; rfl

/-- So the norm form multiplies it by at most `3 ^ k`. -/
theorem normForm {M : ℕ → ∀ r : Run κ α, Matrix ℕ ℕ r.L} (h : ∀ t, BlocksApproximated P Run.error j (M t))
    (high : κ.σ.full ≤ j) (k : ℕ) (room : 3 ^ k * j ≤ κ.length) :
    BlocksApproximated P Run.error (3 ^ k * j) fun r => normForm (κ.grid.rows * r.N) r.code.γ k (M · r) := by
  induction k generalizing M with
  | zero => rw [pow_zero, one_mul]; exact h 0
  | succ k ih =>
    rw [pow_succ', mul_assoc] at room ⊢
    exact (ih h (by omega)).quadraticForm (ih (fun t => h (2 ^ k + t)) (by omega))
      (high.trans (Nat.le_mul_of_pos_left _ (by positivity))) room

/-! ## The tests, as claims -/

/-- One claim for each block shows that the chosen blocks are zero. -/
theorem test_zero (h : BlocksApproximated P 0 j M) (room : j + κ.σ.slack ≤ κ.precision) (hA : A ≤ κ.grid.size)
    (hB : B ≤ κ.grid.size) (chosen : ℕ → ℕ → Prop) :
    CostsUnder P (fun r => ∀ a < A, ∀ b < B, chosen a b → block r.N (M r) a b = 0) (A * B) := by
  have one (a) (ha : a < A) (b) (hb : b < B) : CostsUnder P (fun r => chosen a b → block r.N (M r) a b = 0) 1 := by
    by_cases yes : chosen a b
    · simpa only [yes, forall_true_left] using (h a (by omega) b (by omega)).test_zero room
    · exact Reduces.of_forall fun _ _ => (absurd · yes)
  simpa only [Nat.mul_one] using ReducesUnder.all_lt fun a ha => .all_lt (one a ha)

/-- Two claims for each block show that all blocks have low rank. -/
theorem test_rank (h : BlocksApproximated P Run.error j M) (room : j + κ.σ.full + κ.σ.slack ≤ κ.precision)
    (hA : A ≤ κ.grid.size) {D : ℕ} (pos : 0 < D) : ReducesUnder P (fun r => ∀ a < A, ∀ b < A, block r.N (M r) a b = 0)
      (fun r => ∀ a < A, ∀ b < A, (block r.N (M r) a b).rank ≤ r.N / D) (A * (A * 2)) :=
  have one (a) (_ : a < A) (b) (_ : b < A) := (h a (by omega) b (by omega)).test_rank room pos
  .all_lt fun a ha => .all_lt (one a ha)

/-- The membership test, on a matrix that is known to be banded. -/
theorem test_syndrome (h : BlocksApproximated P 0 j M) (low : j ≤ κ.σ.level) :
    CostsUnder P (fun r => r.code.NoSyndrome (M r)) ((κ.grid.rows - 3 * κ.grid.band) * κ.grid.band) :=
  have sizes := κ.sizes
  have grid := κ.grid.sizes
  ((h.between 0 1 le_rfl (by omega)).test_zero (by omega) (by omega) (by omega) fun _ _ => True).imp
    (fun _ _ h a ha b hb _ => h a ha b hb) fun _ _ h a ha b hb => h a ha b hb trivial

/-- The whole membership test. -/
theorem test_membership (h : BlocksApproximated P 0 j M) (low : j ≤ κ.σ.level) :
    CostsUnder P (fun r => r.code.Passes (M r))
      (κ.grid.rows * κ.grid.size + (κ.grid.rows - 3 * κ.grid.band) * κ.grid.band) :=
  have sizes := κ.sizes
  have banded := h.test_zero (by omega) (Nat.le_add_right _ _) le_rfl fun a b => b ≤ a ∨ a + κ.grid.band ≤ b
  (banded.and (h.test_syndrome low)).imp (fun _ _ h => ⟨h.banded, h.syndrome⟩) fun _ _ h => ⟨h.1, h.2⟩

/-- The norm test. -/
theorem test_norm {M : ℕ → ∀ r : Run κ α, Matrix ℕ ℕ r.L} (h : ∀ t, BlocksApproximated P Run.error κ.σ.level (M t)) :
    ReducesUnder P (fun r => r.code.norm (M · r) = 0)
      (fun r => ∀ a < 16 * κ.grid.band, ∀ b < 16 * κ.grid.band,
        (block r.N (r.code.norm (M · r)) a b).rank ≤ r.N / (64 * κ.grid.band))
      (16 * κ.grid.band * (16 * κ.grid.band * 2)) := by
  have sizes := κ.sizes
  have grid := κ.grid.sizes
  have room : 3 ^ κ.grid.depth * κ.σ.level + 2 * (κ.stages * κ.σ.full) + 2 * κ.σ.level ≤ _ := κ.precision_ge
  have norm := (normForm h (by omega) κ.grid.depth (by omega)).between 2 3 (T := κ.grid.rows) (by omega) (by omega)
  exact (norm.test_rank (by omega) (by omega) (by omega)).imp (fun r _ zero a _ b _ => congrArg (block r.N · a b) zero)
    fun _ _ => id

/-- The product test, on three matrices that are supposed to encode a product. -/
theorem test_product {W : ∀ r : Run κ α, Fin 3 → Matrix ℕ ℕ r.L} (h : ∀ e i, BlocksApproximated P e κ.σ.full (W · i)) :
    ∃ v, ReducesUnder P (fun r => r.code.Encodes (W r 0) (W r 1) (W r 2) ∧
        VanishesBelow (κ.grid.rows * r.N) (mulBelow (κ.grid.rows * r.N) (W r 0) (W r 1) - W r 2))
      (fun r => block r.N (W r 0) 0 2 * block r.N (W r 1) 2 4 = block r.N (W r 2) 0 4) v := by
  have sizes := κ.sizes
  have grid := κ.grid.sizes
  have member (i) := (h 0 i).test_membership (by omega)
  have row := (h 0 0).test_zero (A := 1) (B := κ.grid.rows) (by omega) (by omega) (by omega) fun _ b => b ≠ 2
  have difference := ((h _ 0).mul (h _ 1) (by omega)).sub ((h _ 2).raise (by omega) (by omega))
  have rank := difference.test_rank (A := κ.grid.rows) (D := κ.grid.rows * κ.grid.rows) (by omega) (by omega)
    (Nat.mul_pos (by omega) (by omega))
  refine ⟨_, ((member 0).and <| (member 1).and <| (member 2).and <| row.and rank).imp ?_ ?_⟩
  · rintro r - ⟨⟨left, right, last, row⟩, product⟩
    exact ⟨left, right, last, fun a ha => by rw [Nat.lt_one_iff.1 ha]; exact row, vanishesBelow_iff_blocks.1 product⟩
  · rintro r - ⟨left, right, last, row, rank⟩
    exact Code.product_test ⟨left, right, last, row 0 Nat.one_pos⟩ rank (by rw [← mul_assoc]; exact Nat.mul_div_le _ _)

end BlocksApproximated

end RigidMatrices.Claims
