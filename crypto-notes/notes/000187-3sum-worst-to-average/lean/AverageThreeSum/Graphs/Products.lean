import AverageThreeSum.Cost.Exponents
import AverageThreeSum.Graphs.Bilinear
import MerklePuzzles.Graphs.MatrixProduct

/-!
# A thin enough product is computed as fast as its result can be written out

The paper carries out the recursion of a bilinear algorithm modulo a prime. We clear the algorithm's denominators, which
multiplies its result by an integer `Δ`, and that of `d` levels of recursion by `Δ ^ d`. We work modulo a number so
large that this factor can be divided out at the end.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles

variable {m l R : ℕ} {d : ℕ → ℕ} {α e t u w : ℝ}

/-- Matrices with `N ^ t` rows and `N ^ u` columns are thin enough. -/
def Thin (t u : ℝ) : Prop := ∃ α > 0, ThinProducts α ∧ u ≤ α * t

theorem Thin.narrower : Thin t u → w ≤ u → Thin t w
  | ⟨α, pos, products, thin⟩, le => ⟨α, pos, products, le.trans thin⟩

theorem Thin.le : Thin t u → 0 ≤ t → u ≤ t
  | ⟨_, _, products, thin⟩, nonneg => thin.trans (mul_le_of_le_one_left nonneg products.le_one)

/-- A `T × U` matrix and a `U × T` matrix, with entries in `V`. -/
abbrev Factors (T U V : Type) : Type := (T → U → V) × (U → T → V)

variable [Scale]

theorem grows_pow_of_le (h : Grows (fun N => m ^ d N) t) (pos : 0 < w) (le : (R : ℝ) ≤ (m : ℝ) ^ w) :
    Grows (fun N => R ^ d N) (w * t) :=
  h.of_le_rpow pos fun N => by
    push_cast
    rw [← Real.rpow_natCast_mul m.cast_nonneg, mul_comm, Real.rpow_mul_natCast m.cast_nonneg]
    gcongr

/-- There are at most `R ^ d` strings of `d` letters from an alphabet of at most `R`. -/
theorem count_strings (h : Grows (fun N => R ^ d N) e) (C : Type) [Numbered C] (le : count C ≤ R) :
    Count (fun N => Fin (d N) → C) e := ⟨h.of_le fun _ => Nat.pow_le_pow_left le _⟩

variable [Model]

/-- If the inner dimension is at most the power `α` of the outer one, then it needs no deeper recursion. -/
theorem exists_depth {outer inner : ℕ → ℕ} [Param outer] [Param inner] (rows : Grows outer t)
    (thin : Grows inner (α * t)) (pos : 0 < α) (hm : 2 ≤ m) (hl : 2 ≤ l) (shape : (m : ℝ) ^ α ≤ l) :
    ∃ d, Param d ∧ Small d ∧ Grows (fun N => m ^ d N) t ∧ (∀ N, outer N ≤ m ^ d N) ∧ ∀ N, inner N ≤ l ^ d N := by
  obtain ⟨d, _, _, tall, enough⟩ := exists_pow_ge (fun _ => m) outer rows fun _ => hm
  obtain ⟨d', _, _, wide, enough'⟩ := exists_pow_ge (fun _ => l) inner thin fun _ => hl
  have root : (m : ℝ) ≤ (l : ℝ) ^ α⁻¹ := (Real.le_rpow_inv_iff_of_pos m.cast_nonneg l.cast_nonneg pos).2 shape
  have shallow : Grows (fun N => m ^ d' N) t :=
    (grows_pow_of_le wide (inv_pos.2 pos) root).mono (inv_mul_cancel_left₀ pos.ne' t).le
  have both : Grows (fun N => m ^ d N + m ^ d' N) t := .infer
  -- Take the larger of the two depths.
  refine ⟨fun N => d N + (d' N - d N), inferInstance, inferInstance, both.of_le fun N => ?_,
    fun N => (enough N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)),
    fun N => (enough' N).trans (Nat.pow_le_pow_right (by omega) le_add_tsub)⟩
  rcases le_total (d N) (d' N) with le | le <;> simp [le]

/-- The recursion costs about as much as its `R ^ d` multiplications. -/
theorem ThinBilinear.fast [NeZero m] [NeZero l] (A : ThinBilinear m l R) [Param d] [Small d]
    (products : Grows (fun N => R ^ d N) e) (Q : ℕ → ℕ) [Param Q] [∀ N, NeZero (Q N)] :
    Fast e fun N (Y : ((Fin (d N) → Fin m × Fin l) → ZMod (Q N)) × ((Fin (d N) → Fin l × Fin m) → ZMod (Q N))) =>
      kronecker (fun z s => A.c s z) fun s => kronecker A.a Y.1 s * kronecker A.b Y.2 s := by
  have := products.nonneg
  have : NeZero R := ⟨((NeZero.pos (m * m)).trans_le A.result_le).ne'⟩
  have transposed : l * m ≤ R := (Nat.mul_comm l m).trans_le A.factor_le
  have := count_strings products (Fin R) le_rfl
  have := count_strings products (Fin m × Fin l) A.factor_le
  have := count_strings products (Fin l × Fin m) transposed
  have := count_strings products (Fin m × Fin m) A.result_le
  -- Encode both factors, and multiply.
  have left := Fast.kronecker (c := e) d Q A.factor_le A.a
  have right := Fast.kronecker (c := e) d Q transposed A.b
  have both := left.input.prod right.input
  have encoded := (left.comp (Local.id.fst.fast both left.input)).pair (right.comp (Local.id.snd.fast both right.input))
  have multiplied := encoded.step fun _ _ p s => p.1 s * p.2 s
  -- Decode. The digits of the result are held in the larger alphabet `Fin R`.
  obtain ⟨ι, π, -, -, inverse⟩ :=
    exists_local_retraction (T := fun _ => Fin m × Fin m) (U := fun _ => Fin R) fun _ => A.result_le
  have : Local fun _ (p : Fin m × Fin m) => ι 0 p := Local.cases (fun p _ _ => ι 0 p) (fun _ => .const _) .id
  have decoded := (Fast.kronecker (c := e) d Q le_rfl fun z s => A.c s (π 0 z)).comp multiplied
  refine (decoded.step fun N _ Z (z : Fin (d N) → Fin m × Fin m) => Z fun i => ι 0 (z i)).of_eq fun N Y => ?_
  funext z
  rw [MerklePuzzles.kronecker, MerklePuzzles.kronecker]
  simp only [inverse]

variable {T U : ℕ → Type} [∀ N, Stored (T N)] [∀ N, Numbered (T N)] [Index T] [∀ N, Nonempty (T N)] [rows : Count T t]
  [∀ N, Stored (U N)] [∀ N, Numbered (U N)] [Index U] [∀ N, Nonempty (U N)] [∀ N, Fintype (U N)] [inner : Count U u]

/-- For matrices of any size, number the rows and columns by strings of `d` digits, and pad with zeros. -/
theorem ThinBilinear.fast_padded [NeZero m] [NeZero l] (A : ThinBilinear m l R) [Param d] [Small d]
    (products : Grows (fun N => R ^ d N) e) (tall : ∀ N, count (T N) ≤ m ^ d N) (wide : ∀ N, count (U N) ≤ l ^ d N)
    (thin : u ≤ t) (writing : 2 * t ≤ e) (Q : ℕ → ℕ) [Param Q] [∀ N, NeZero (Q N)] :
    Fast e fun N (Y : Factors (T N) (U N) (ZMod (Q N))) x y =>
      ((A.Δ ^ d N : ℕ) : ZMod (Q N)) * ∑ z, Y.1 x z * Y.2 z y := by
  have := count_strings products (Fin m) ((Nat.le_mul_self m).trans A.result_le)
  have := count_strings products (Fin l) ((Nat.le_mul_of_pos_left l (NeZero.pos m)).trans A.factor_le)
  have := count_strings products (Fin m × Fin l) A.factor_le
  have := count_strings products (Fin l × Fin m) ((Nat.mul_comm l m).trans_le A.factor_le)
  have := count_strings products (Fin m × Fin m) A.result_le
  obtain ⟨ι, π, _, _, inverse⟩ := exists_local_retraction (T := T) (U := fun N => Fin (d N) → Fin m) tall
  obtain ⟨ι', π', _, _, inverse'⟩ := exists_local_retraction (T := U) (U := fun N => Fin (d N) → Fin l) wide
  have padded : Local fun N (Y : Factors (T N) (U N) (ZMod (Q N))) =>
      (interleaved fun x z => if ι' N (π' N z) = z then Y.1 (π N x) (π' N z) else 0,
        interleaved fun z y => Y.2 (π' N z) (π N y)) := by
    unfold interleaved
    dsimp only
    locality
  have recursion := A.fast products Q
  refine ((recursion.comp (padded.fast .infer recursion.input)).step
    fun N _ Z (x y : T N) => Z fun i => (ι N y i, ι N x i)).of_eq fun N Y => ?_
  funext x y
  dsimp only
  rw [A.recursion, Nat.cast_pow]
  exact congrArg _ (Fintype.sum_of_injective (ι' N) (Function.LeftInverse.injective (inverse' N)) _ _
    (fun z other => by rw [ite_eq_right fun eq => other ⟨_, eq⟩, zero_mul]) fun z => by simp [inverse, inverse']).symm

/-- A known multiple of a thin product, modulo any number. -/
theorem Thin.fast_multiple (h : Thin t u) (lt : 2 * t < e) :
    ∃ Δ, Param Δ ∧ (∀ N, 0 < Δ N) ∧ ∀ (Q : ℕ → ℕ) [Param Q] [∀ N, NeZero (Q N)],
      Fast e fun N (Y : Factors (T N) (U N) (ZMod (Q N))) x y => (Δ N : ZMod (Q N)) * ∑ z, Y.1 x z * Y.2 z y := by
  have := Index.param (J := T)
  have := Index.param (J := U)
  have narrow := h.le (Count.nonneg T)
  obtain ⟨α, pos, products, thin⟩ := h
  obtain ⟨δ, _, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) t
  obtain ⟨m, l, R, A, hm, hl, shape, rank⟩ := products.exists_algorithm (w := 2 + δ) pos.le (by linarith)
  obtain ⟨d, _, _, strings, tall, wide⟩ := exists_depth rows.grows (inner.grows.mono thin) pos hm hl shape
  have : NeZero m := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  have multiplications : Grows (fun N => R ^ d N) e := (grows_pow_of_le strings (by linarith) rank).mono (by linarith)
  have factor : Poly fun N => A.Δ ^ d N := (Grows.pow (hf := strings) A.Δ).poly.of_le fun N => by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self hm).le _
  exact ⟨fun N => A.Δ ^ d N, Param.pow (m := fun _ => A.Δ) factor, fun N => pow_pos A.pos _,
    A.fast_padded multiplications tall wide narrow lt.le⟩

/-- **Thin products** of matrices of zeros and ones, over the integers: the bound on `MM (A, A')` in Section 7. -/
theorem Thin.fast_product (h : Thin t u) (lt : 2 * t < e) :
    Fast e fun N (Y : Factors (T N) (U N) Bool) x y => ∑ z, if Y.1 x z ∧ Y.2 z y then 1 else (0 : ℕ) := by
  have := Index.param (J := U)
  have := Count.nonneg T
  have := h.le this
  obtain ⟨Δ, _, pos, multiple⟩ := h.fast_multiple (T := T) (U := U) lt
  -- The entries of the product are at most `|U|`, so nothing is lost modulo `Δ (|U| + 1)`.
  have (N : ℕ) : NeZero (Δ N * (count (U N) + 1)) := ⟨(Nat.mul_pos (pos N) (Nat.succ_pos _)).ne'⟩
  have residues := (multiple fun N => Δ N * (count (U N) + 1)).call fun N (Y : Factors (T N) (U N) Bool) =>
    (fun x z => if Y.1 x z then 1 else 0, fun z y => if Y.2 z y then 1 else 0)
  refine (residues.step fun N _ Z x y => (Z x y).val / Δ N).of_eq fun N Y => ?_
  funext x y
  have few : (∑ z, if Y.1 x z ∧ Y.2 z y then 1 else 0) < count (U N) + 1 :=
    Nat.lt_succ_of_le ((Finset.card_filter ..).symm.trans_le ((Finset.card_le_univ _).trans_eq (card_eq_count _)))
  refine .trans ?_ (Nat.mul_div_cancel_left _ (pos N))
  rw [← ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left few (pos N)), Nat.cast_mul, Nat.cast_sum]
  congr 3
  exact Finset.sum_congr rfl fun z _ => by by_cases one : Y.1 x z <;> simp [one]

end AverageThreeSum
