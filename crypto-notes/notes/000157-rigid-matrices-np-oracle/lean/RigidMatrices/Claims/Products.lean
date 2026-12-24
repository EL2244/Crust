import RigidMatrices.Claims.Blocks

/-!
# From a product equation to claims

To show that `X Y = Z` at all places at once, the prover lifts the three matrices to functions of low level. Such
functions are determined by their values, so it is enough to check one product over the large field. That product is
encoded in the rank-metric code, where it is enough to know it up to low rank.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset PowerSeries RankCode

variable {K α : Type} [Fintype K] {N n : ℕ}

/-- For each of the three matrices, the prover supplies its lift (`none`) and the blocks of its codeword. -/
abbrev Constants.Helper (κ : Constants K) : Type := Fin 3 × Option (Fin κ.grid.size × Fin κ.grid.size)

variable {κ : Constants K}

/-- The level of the functions in a helper. The lift of the product has twice the level of the lifts of the factors. -/
def Constants.Helper.level : κ.Helper → ℕ
  | (i, none) => if i = 2 then κ.σ.slack + κ.σ.slack else κ.σ.slack
  | (_, some _) => κ.σ.full

/-- The block of the codeword that is the value of a helper. -/
def Constants.Helper.position : κ.Helper → ℕ × ℕ
  | (i, none) => (if i = 1 then 2 else 0, if i = 0 then 2 else 4)
  | (_, some (a, b)) => (a, b)

theorem Constants.Helper.level_le (h : κ.Helper) : h.level ≤ κ.σ.full := by
  have sizes := κ.sizes
  obtain ⟨i, _ | _⟩ := h
  · simp only [level]
    split_ifs <;> omega
  · exact le_rfl

theorem Constants.Helper.position_lt (h : κ.Helper) : h.position.1 < κ.grid.size ∧ h.position.2 < κ.grid.size := by
  have : 7 ≤ κ.grid.size := Nat.le_add_left_of_le κ.grid.band_ge
  obtain ⟨i, _ | ⟨a, b⟩⟩ := h
  · simp only [position]
    split_ifs <;> omega
  · exact ⟨a.2, b.2⟩

variable [Field K] {T : Tables K κ.format N n} {L : Type} [Field L]

/-- The helpers `H` are right for the matrices `x`, and `W` are the codewords. -/
structure Encoded (J : Jets K κ.σ κ.length n L) (c : Code κ.grid N L) (x : Fin 3 → Square N (Fin n → K))
    (H : κ.Helper → Square N (Series K n)) (W : Fin 3 → Matrix ℕ ℕ L) : Prop where
  values : ∀ h : κ.Helper, Represents J h.level κ.length (H h) (block N (W h.1) h.position.1 h.position.2)
  leading : ∀ i, coefficient 0 (H (i, none)) = x i
  encodes : c.Encodes (W 0) (W 1) (W 2)
  product : VanishesBelow (κ.grid.rows * N) (mulBelow (κ.grid.rows * N) (W 0) (W 1) - W 2)

/-- **A true product has helpers.** -/
theorem Setting.exists_encoded (S : Setting κ T L) {x : Fin 3 → Square N (Fin n → K)} (product : x 0 * x 1 = x 2) :
    ∃ H W, Encoded S.jets S.code x H W := by
  have sizes := κ.sizes
  choose f y lifts leading using IsJet.exists_leading S.jets
  choose g jets using IsJet.exists_series S.jets
  have lifted (i) : Represents S.jets κ.σ.slack κ.length ((x i).map f) ((x i).map y) := fun _ _ => lifts _
  have first (i) : coefficient 0 ((x i).map f) = x i := Matrix.ext fun _ _ => leading _
  obtain ⟨X, Y, Z, encodes, left, right, vanishes⟩ := S.code.exists_encoding ((x 0).map y) ((x 1).map y)
  have result := Code.product_test (r := 0) encodes
    (fun a ha b hb => by rw [vanishesBelow_iff_blocks.1 vanishes a ha b hb, Matrix.rank_zero]) (Nat.zero_le N)
  -- The factors are lifted entry by entry, and the product is lifted to the product of their lifts.
  have liftX := left ▸ lifted 0
  have liftY := right ▸ lifted 1
  have liftZ := result ▸ liftX.mul liftY (by omega)
  have last : coefficient 0 ((x 0).map f * (x 1).map f) = x 2 := by
    rw [coefficient_mul, sum_range_one, first, first, product]
  let W := ![X, Y, Z]
  let lift := ![(x 0).map f, (x 1).map f, (x 0).map f * (x 1).map f]
  refine ⟨fun h => h.2.elim (lift h.1) fun b => (block N (W h.1) b.1 b.2).map g, W, ?_,
    (fun | 0 => first 0 | 1 => first 1 | 2 => last), encodes, vanishes⟩
  rintro ⟨i, _ | ⟨a, b⟩⟩
  · exact match i with | 0 => liftX | 1 => liftY | 2 => liftZ
  · exact fun u v => jets (block N (W i) a b u v)

/-- A product over the large field gives the products at all places. -/
theorem product_of_values {J : Jets K κ.σ κ.length n L} {X Y Z : Square N (Series K n)} {x y : Square N L}
    (hX : Represents J κ.σ.slack κ.length X x) (hY : Represents J κ.σ.slack κ.length Y y)
    (hZ : Represents J (κ.σ.slack + κ.σ.slack) κ.length Z (x * y)) :
    coefficient 0 X * coefficient 0 Y = coefficient 0 Z := by
  have sizes := κ.sizes
  refine Eq.trans (by rw [coefficient_mul, sum_range_one]) (Matrix.ext fun u v => ?_ : coefficient 0 (X * Y) = _)
  have := (hX.mul hY (by omega) u v).sub (hZ u v)
  rw [sub_self] at this
  exact sub_eq_zero.1 ((map_sub ..).symm.trans (this.leading_eq_zero (by omega) (by omega)))

/-- If the helpers are matrices of functions, then their values are the blocks of some matrices `W`. If the helpers are
right, we may take these to be the codewords. -/
theorem exists_codewords (J : Jets K κ.σ κ.length n L) (c : Code κ.grid N L) (x : Fin 3 → Square N (Fin n → K))
    (H : κ.Helper → Square N (Series K n)) : ∃ W, ((∃ W, Encoded J c x H W) → Encoded J c x H W) ∧
      ((∀ h : κ.Helper, ∃ y, Represents J h.level κ.length (H h) y) →
        ∀ i a b, Represents J κ.σ.full κ.length (H (i, some (a, b))) (block N (W i) a b)) := by
  by_cases honest : ∃ W, Encoded J c x H W
  · exact honest.imp fun W h => ⟨fun _ => h, fun _ i a b => h.values (i, some (a, b))⟩
  choose! y hy using fun (p : ∀ h : κ.Helper, ∃ y, Represents J h.level κ.length (H h) y) => p
  exact ⟨fun i => ofBlocks fun a b => if h : a < _ ∧ b < _ then y (i, some (⟨a, h.1⟩, ⟨b, h.2⟩)) else 0,
    (absurd · honest), fun p i a b => by rw [block_ofBlocks, dite_eq_left ⟨a.2, b.2⟩]; exact hy p (i, some (a, b))⟩

variable {x : Fin 3 → ∀ r : Run κ α, Square r.N (Fin r.n → K)} {H : κ.Helper → Quantity κ α}

/-- Claims about the helpers alone show that the leading coefficients of the three lifts form a product. -/
theorem reduces_lifts (hH : ∀ h, Computed (H h)) :
    ∃ s v, Reduces (fun r => ∃ W, Encoded r.jets r.code (x · r) (H · r) W)
      (fun r => coefficient 0 (H (0, none) r) * coefficient 0 (H (1, none) r) = coefficient 0 (H (2, none) r)) s v := by
  have sizes := κ.sizes
  have low := Constants.Helper.level_le (κ := κ)
  have inside (i) := Constants.Helper.position_lt (κ := κ) (i, none)
  -- The promise is that all helpers are matrices of functions. Let `W` and `z` be their values.
  let P (r : Run κ α) := ∀ h : κ.Helper, ∃ y, Represents r.jets h.level κ.length (H h r) y
  have promise := Reduces.all fun h => (hH h).costs_function (low h)
  choose W honest represents using fun r : Run κ α => exists_codewords r.jets r.code (x · r) (H · r)
  choose! z hz using fun r (p : P r) i => p (i, none)
  have blocks (e i) : BlocksApproximated P e κ.σ.full (W · i) := fun a ha b hb =>
    (hH _).approximated fun r p => (represents r p i ⟨a, ha⟩ ⟨b, hb⟩).mono κ.precision_le
  have lifted (i) : Approximated P 0 κ.σ.full (z · i) :=
    .raise ((hH (i, none)).approximated fun r p => (hz r p i).mono κ.precision_le) (low (i, none)) (by omega)
  -- Claim that each `z i` is the right block of `W i`, and that these blocks form a product.
  have lifts := ReducesUnder.all fun i =>
    ((lifted i).add (blocks 0 i _ (inside i).1 _ (inside i).2).neg).test_zero (by omega)
  simp only [add_neg_eq_zero] at lifts
  obtain ⟨v, product⟩ := BlocksApproximated.test_product blocks
  refine ⟨_, _, ((lifts.and product).imp (fun r p h => ?_) ?_).keep promise fun _ ⟨_, h⟩ i => ⟨_, h.values i⟩⟩
  · obtain ⟨values, -, encodes, product⟩ := honest r h
    exact ⟨fun i => (hz r p i).unique (values (i, none)) (by have := low (i, none); omega), encodes, product⟩
  · rintro r p ⟨lifts, product⟩
    have product : z r 0 * z r 1 = z r 2 := by rw [lifts, lifts, lifts]; exact product
    exact product_of_values (J := r.jets) (hz r p 0) (hz r p 1) (by rw [product]; exact hz r p 2)

/-- **A product equation reduces to claims.** -/
theorem reduces_product (hx : ∀ i, ComputedMatrix (x i)) (hH : ∀ h, Computed (H h)) :
    ∃ s v, Reduces (fun r => ∃ W, Encoded r.jets r.code (x · r) (H · r) W) (fun r => x 0 r * x 1 r = x 2 r) s v := by
  obtain ⟨s, v, product⟩ := reduces_lifts (x := x) hH
  have leading := Reduces.all fun i => (hH (i, none) 0).costs_eq (hx i)
  exact ⟨_, _, (leading.and product).imp (fun _ ⟨W, h⟩ => ⟨h.leading, W, h⟩)
    fun _ ⟨leading, product⟩ => by rwa [leading, leading, leading] at product⟩

end RigidMatrices.Claims
