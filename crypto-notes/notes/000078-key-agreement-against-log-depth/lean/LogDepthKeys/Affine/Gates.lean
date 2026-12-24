import LogDepthKeys.Affine.Words
import LogDepthKeys.Affine.Reader

/-!
# A kind of computation that we can handle again (Definition 11.3)

Our decoding circuits have one kind of gate. It computes a codeword by small formulas, and adds it up over the cube.
This covers both the arithmetic gates and the summation gates of the paper.

A batch of labels of such a gate is replaced at a discount. Each old label is then a weighted sum of new ones. The
weights extend to codewords, and so do the new labels, so that the weighted sum is the sum of one codeword over the
cube. That is a gate of the same kind, with a slightly larger degree and slightly deeper formulas.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {Y : Type} {A B new : Set (Y → F2)} {f : Y → F2} {n q w D D' t t' s Δ : ℕ}

/-! ## Cutting a formula into layers -/

/-- A formula reads few hints, so a small circuit computes them. -/
theorem HasDepth.exists_hints {kind : GateKind Y} (h : HasDepth (new ∪ B) t f) (hB : ∀ g ∈ B, Computes kind A s Δ {g}) :
    ∃ hints, Computes kind A (2 ^ t * s) Δ hints ∧ HasDepth (new ∪ hints) t f := by
  induction h with
  | @input t f hf =>
    obtain hf | hf := hf
    · exact ⟨∅, .of_subset (Set.empty_subset _), .input (.inl hf)⟩
    · exact ⟨{f}, (hB f hf).mono (Nat.le_mul_of_pos_left s (Nat.two_pow_pos t)) le_rfl, .input (.inr rfl)⟩
  | const c => exact ⟨∅, .of_subset (Set.empty_subset _), .const c⟩
  | gate op _ _ ihf ihg =>
    obtain ⟨H, circuit, hf⟩ := ihf
    obtain ⟨H', circuit', hg⟩ := ihg
    exact ⟨H ∪ H', (circuit.union circuit').mono (le_of_eq (by ring)) le_rfl,
      .gate op (hf.of_subset (Set.union_subset_union_right _ Set.subset_union_left))
        (hg.of_subset (Set.union_subset_union_right _ Set.subset_union_right))⟩

/-- The top `t` levels of a formula read formulas. -/
theorem HasDepth.top (h : HasDepth A (s + t) f) : HasDepth (formulas A s) t f := by
  induction t generalizing f with
  | zero => exact .input h
  | succ t ih =>
    cases h with
    | input hf => exact .input (.input hf)
    | const c => exact .const c
    | gate op hf hg => exact .gate op (ih hf) (ih hg)

/-- A formula of depth `Δ w` is cut into `Δ` layers of formulas of depth `w`. -/
theorem HasDepth.layers (h : HasDepth A (Δ * w) f) : Computes (formula w) A (2 ^ (Δ * (w + 1))) Δ {f} := by
  induction Δ generalizing f with
  | zero => exact ⟨∅, by simp, forall_eq.2 (.of_formulas (fun _ => .input) (h.mono (by omega)))⟩
  | succ Δ ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨hints, circuit, top⟩ := (h.top.of_subset Set.subset_union_right).exists_hints (new := ∅) fun _ => ih
    rw [Set.empty_union] at top
    exact (Computes.comp (.gate top) circuit).mono (Size.add (b := 0) (pow_add ..).ge le_rfl (by grind)) le_rfl

/-! ## The gates -/

/-- A code as in Lemma 11.2: the cube has `2 ^ q` points, and up to the degree `n` a batch costs `2 ^ w` labels of each
entry. The bound `q ≤ w²` says that a sum over the cube is no deeper than the weights. -/
structure DiscountCode (n q w : ℕ) where
  K : Type
  Γ : Type
  [field : Field K]
  [finiteField : Fintype K]
  [algebra : Algebra F2 K]
  [finiteGrid : Fintype Γ]
  code : Code K Γ
  χ : K →+ F2
  χ_one : χ 1 = 1
  card_cube : #code.cube = 2 ^ q
  small : 5 * w ≤ q
  large : q ≤ w ^ 2
  hasDiscount : code.HasDiscount χ n w

namespace DiscountCode

attribute [instance] field finiteField algebra finiteGrid

variable (𝒟 : DiscountCode n q w)

instance : Nonempty 𝒟.code.cube := (card_pos.1 (𝒟.card_cube ▸ Nat.two_pow_pos q)).to_subtype

include 𝒟 in
theorem one_le : 1 ≤ w := Nat.pos_of_ne_zero fun h =>
  Fintype.one_lt_card.not_ge (𝒟.hasDiscount.card_field.trans (by simp [h]))

theorem card_grid : Fintype.card 𝒟.Γ ≤ 2 ^ (w + q) := by
  obtain ⟨π, -, cover⟩ := 𝒟.hasDiscount.cover
  refine (Fintype.card_le_of_surjective (fun p : _ × 𝒟.code.cube => π p.1 p.2) fun x => ?_).trans
    (by simp [𝒟.card_cube, pow_add])
  obtain ⟨i, c, hc, h⟩ := cover x
  exact ⟨(i, ⟨c, hc⟩), h⟩

theorem card_bits : Fintype.card (𝒟.K × 𝒟.Γ) ≤ 2 ^ (w + (w + q)) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul 𝒟.hasDiscount.card_field 𝒟.card_grid

/-- The gate of a decoding circuit: a bit of the sum over the cube of a codeword of degree `D`, whose bits are formulas
of depth `t` in the arguments. -/
def gate (D t : ℕ) : GateKind Y := fun A f =>
  ∃ G, 𝒟.code.IsWord 𝒟.χ D t A G ∧ ∀ y, f y = 𝒟.χ (∑ c ∈ 𝒟.code.cube, G y c)

variable {𝒟}

theorem gate_mono (h : 𝒟.gate D t A f) (hD : D ≤ D') (ht : t ≤ t') : 𝒟.gate D' t' A f :=
  h.imp fun _ => And.imp_left (·.mono hD ht subset_rfl)

/-- A formula is a gate: multiply it by a codeword whose sum is 1. -/
theorem gate_of_hasDepth (h : HasDepth A t f) (hD : 1 ≤ D) : 𝒟.gate D t A f := by
  classical
  obtain ⟨c, hc⟩ := Classical.arbitrary 𝒟.code.cube
  obtain ⟨mem, unit⟩ := 𝒟.code.unit_spec c
  refine ⟨_, .bit_mul h (𝒟.code.degree_mono hD mem), fun y => ?_⟩
  rw [← mul_sum, sum_congr rfl unit]
  simp [hc, bit_algebraMap 𝒟.χ_one]

theorem hasDepth_of_gate (h : 𝒟.gate D t A f) : HasDepth A (t + q) f :=
  let ⟨_, word, sum⟩ := h
  (HasDepth.sum 𝒟.card_cube.le fun c _ => word.bits 1 c).congr (by simp [sum])

/-- Hints of depth `Δ w` take only `Δ` layers, since one gate evaluates a formula of depth `w`. -/
theorem hinted_of_gate (h : 𝒟.gate D t (new ∪ formulas A (Δ * w)) f) (hD : 1 ≤ D) (ht : w ≤ t)
    (hs : w + (w + q) + (t + Δ * (w + 1)) ≤ s) : Hinted (𝒟.gate D t) s Δ A new f := by
  obtain ⟨G, word, sum⟩ := h
  choose hints circuit bits using fun p : 𝒟.K × 𝒟.Γ => (word.bits p.1 p.2).exists_hints (kind := 𝒟.gate D t)
    fun _ hint => (HasDepth.layers hint).mono_kind fun _ _ h => gate_of_hasDepth (HasDepth.mono h ht) hD
  exact ⟨⋃ p, hints p, (Computes.iUnion circuit).mono (Size.mul 𝒟.card_bits (pow_add ..).ge hs) le_rfl, G,
    ⟨word.mem, fun γ x => (bits (γ, x)).of_subset (Set.union_subset_union_right _ (Set.subset_iUnion hints _))⟩, sum⟩

/-- Lemma 11.2, with the grid cut into subcubes. A batch of labels of a gate is replaced by labels on the cubes of a few
codewords. -/
theorem replaceable_by_cubes (h : 𝒟.gate D t A f) (hD : D ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (G : I → Y → 𝒟.Γ → 𝒟.K), Fintype.card I ≤ 2 ^ (3 * w) ∧
      (∀ i, 𝒟.code.IsWord 𝒟.χ D t A (G i)) ∧
      Weighted A (t + w ^ 2) (fun _ : 𝒟.code.cube => f) fun (p : I × 𝒟.code.cube) y => 𝒟.χ (G p.1 y p.2) := by
  obtain ⟨G, word, sum⟩ := h
  obtain rfl := funext sum
  obtain ⟨π, symmetry, cover⟩ := 𝒟.hasDiscount.cover
  choose which point mem cover using cover
  have discount := (𝒟.hasDiscount.discount Y G fun y => 𝒟.code.degree_mono hD (word.mem y)).mono
    (Set.forall_mem_range.2 fun p => word.bits p.1 p.2) le_rfl
  refine ⟨Fin (2 ^ w) × 𝒟.K × Fin (2 ^ w), inferInstance, fun i y x => i.2.1 * G y (π i.2.2 x), ?_,
    fun i => (word.comp (symmetry _)).const_mul _, discount.pad (.refl _)
      ⟨fun p => ((p.1, p.2.1, which p.2.2), ⟨point p.2.2, mem _⟩), fun p p' h => ?_⟩ (fun _ => rfl) fun p => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    exact Size.mul le_rfl (Size.mul 𝒟.hasDiscount.card_field le_rfl le_rfl) (by omega)
  · simpa only [cover] using congrArg (fun p : (_ × _ × _) × 𝒟.code.cube => (p.1.1, p.1.2.1, π p.1.2.2 p.2)) h
  · exact congrArg (fun x y => 𝒟.χ (p.2.1 * G y x)) (cover p.2.2)

/-- A weighted sum of the entries of codewords on the cube is one gate: extend the weights, and multiply. -/
theorem gate_of_weighted_sum {I : Type} [Fintype I] (hI : Fintype.card I ≤ 2 ^ (3 * w)) {E : I → Y → 𝒟.Γ → 𝒟.K}
    {W : I × 𝒟.code.cube → Y → F2} {d : ℕ} (hE : ∀ i, 𝒟.code.IsWord 𝒟.χ D t (new ∪ formulas A Δ) (E i))
    (hW : ∀ p, HasDepth A d (W p)) (hΔ : d + q ≤ Δ) (sum : ∀ y, f y = ∑ p, W p y * 𝒟.χ (E p.1 y p.2)) :
    𝒟.gate (1 + D) (t + 1 + w + 1 + w + 3 * w) (new ∪ formulas A Δ) f := by
  have extended (i : I) :
      𝒟.code.IsWord 𝒟.χ 1 t (new ∪ formulas A Δ) fun y => 𝒟.code.extend fun c => algebraMap F2 _ (W (i, c) y) := by
    have word := Code.IsWord.sum (χ := 𝒟.χ) (k := q) (fun c => .bit_mul (hW (i, c)) (𝒟.code.unit_spec c).1)
      (by simp [𝒟.card_cube])
    exact ⟨word.mem, fun γ x => .input (.inr ((word.bits γ x).mono hΔ))⟩
  refine ⟨_, .sum (fun i => .mul 𝒟.χ_one 𝒟.hasDiscount.card_field (extended i) (hE i)) hI, fun y => ?_⟩
  rw [sum, Fintype.sum_prod_type_right, ← sum_coe_sort 𝒟.code.cube]
  simp only [map_sum, Code.extend_apply, bit_algebraMap_mul]

variable (𝒟) in
/-- **The gates decode themselves.** Labels of a gate are decoded by gates whose degree is larger by 2 and whose
formulas are deeper by `9 w`, with `3 w` layers of hints. -/
theorem selfDecoding (hD : D ≤ n) (ht : t ≤ q) :
    DecodedBy (Y := Y) (𝒟.gate D t) (𝒟.gate (D + 2) (t + 9 * w)) 𝒟.code.cube (t + 6 * w) (8 * w ^ 2) (3 * w) := by
  have positive := 𝒟.one_le
  have small := 𝒟.small
  have large := 𝒟.large
  refine ⟨fun A f gate => ?_, fun _ _ h => gate_mono h (by omega) (by omega),
    fun _ _ h => gate_of_hasDepth (.input h) (by omega)⟩
  -- Take the discount.
  obtain ⟨I, _, G, hI, words, R, weights⟩ := replaceable_by_cubes gate hD
  choose W shallow weighted using weights
  -- Send the labels on each cube as a codeword.
  refine (ReplacedBy.pi fun i => (words i).replacedBy 𝒟.χ_one 𝒟.hasDiscount.card_field).after R ?_
    fun a b new hab codewords o => ?_
  · calc _ ≤ 2 ^ (3 * w) * (2 ^ (w + (w + q)) * 2 ^ (w + t)) := Nat.mul_le_mul hI (Nat.mul_le_mul_right _ 𝒟.card_bits)
      _ = _ := by rw [Fintype.card_coe, 𝒟.card_cube]; ring
  -- Extend the weights too. The weighted sum is then one gate, and the extended weights are among its hints.
  choose E hE same using codewords
  have decoded := gate_of_weighted_sum (Δ := 3 * w * w) (f := fun y => sent a y o) hI
    (fun i => (hE i).mono le_rfl le_rfl (Set.union_subset_union_right new fun _ h => HasDepth.mono h (by linarith)))
    (shallow o) (by linarith) fun y =>
      (weighted o _ _ (hab y) y).trans (sum_congr rfl fun p _ => congrArg _ (same p.1 y p.2))
  exact hinted_of_gate (gate_mono decoded (by omega) (by omega)) (by omega) (by omega) (by linarith)

end DiscountCode

end LogDepthKeys
