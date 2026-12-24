import LogDepthKeys.Affine.Gates

/-!
# A long sum as a nest of short sums (Section 11.3)

The decoding circuit holds each plain message as a codeword in `a` blocks of variables. Each bit of the next such
codeword is a secret affine form in the last message. Its terms are sent as a random codeword with the right sum, which
the decoder adds up one block at a time, as in the sumcheck protocol.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {Y ι : Type} [Fintype ι] {n q w : ℕ}

/-- A list of functions is replaced by fixed linear combinations of them, which include the functions themselves. -/
def Replacement.combinations {μ : Type} {A B : Submodule F2 (Y → F2)} (T : μ → ι → F2)
    (systematic : ∀ i, ∃ p, ∀ x : ι → F2, ∑ i, x i * T p i = x i) (le : A ≤ B) :
    Replacement (fun _ : ι => A) fun _ : μ => B where
  rel a b := (∀ i, a i ∈ A) ∧ ∀ p y, b p y = ∑ i, a i y * T p i
  mem_old h := h.1
  mem_new {a b} h p := by
    have combination : b p = ∑ i, T p i • a i := funext fun y => by simp [h.2, Finset.sum_apply, mul_comm]
    rw [combination]
    exact B.sum_mem fun i _ => B.smul_mem _ (le (h.1 i))
  total _ ha := ⟨_, ha, fun _ _ => rfl⟩
  add h h' := ⟨fun i => A.add_mem (h.1 i) (h'.1 i), fun p y => by
    simp only [Pi.add_apply, h.2, h'.2, add_mul, sum_add_distrib]⟩
  correct {a b} h y zero i :=
    let ⟨p, hp⟩ := systematic i
    (hp (a · y)).symm.trans ((h.2 p y).symm.trans (zero p))
  hides h y _ ha' same := ⟨_, ⟨ha', fun _ _ => rfl⟩, fun p => by simp only [h.2, same]⟩

namespace Code

variable {K Γ : Type} [Field K] [Algebra F2 K] (𝒞 : Code K Γ) (χ : K →+ F2) (e : ι ↪ 𝒞.cube)

/-- The low-degree extension of a string that `e` places on the cube. -/
def extension (v : ι → F2) (x : Γ) : K := ∑ i, algebraMap F2 K (v i) * 𝒞.unit (e i) x

/-- The bits of the entries of the extension. -/
def extensionBits (v : ι → F2) (p : K × Γ) : F2 := χ (p.1 * 𝒞.extension e v p.2)

theorem extensionBits_eq_sum (v : ι → F2) (p : K × Γ) :
    𝒞.extensionBits χ e v p = ∑ i, v i * χ (p.1 * 𝒞.unit (e i) p.2) := by
  simp only [extensionBits, extension, mul_sum, map_sum, mul_left_comm p.1, bit_algebraMap_mul]

variable {χ}

theorem extensionBits_cube (hχ : χ 1 = 1) (v : ι → F2) (i : ι) : 𝒞.extensionBits χ e v (1, e i) = v i := by
  classical
  simp [extensionBits, extension, fun j => (𝒞.unit_spec (e j)).2 _ (e i).2, Subtype.coe_inj, bit_algebraMap hχ]

/-- A secret affine image of `v` is replaced by labels of the extension of `v`. They form codewords, whose sums over the
cube are the bits of the extension of the image. -/
theorem replacedBy_sums [Fintype K] [Fintype Γ] [Nonempty 𝒞.cube] (hχ : χ 1 = 1) (hK : Fintype.card K ≤ 2 ^ w)
    (v : Y → ι → F2) :
    let known := formulas (bitsOf fun y => 𝒞.extensionBits χ e (v y)) 0
    ReplacedBy (fun _ : ι => affineForms fun i y => v y i) known (Fintype.card (K × Γ) * (Fintype.card (K × Γ) * 2 ^ w))
      fun new old => ∀ p, ∃ E, 𝒞.IsWord χ 2 (1 + w) (new ∪ known) E ∧
        ∀ y, χ (∑ c ∈ 𝒞.cube, E y c) = 𝒞.extensionBits χ e (old y) p := by
  intro known
  have word : 𝒞.IsWord χ 1 0 (bitsOf fun y => 𝒞.extensionBits χ e (v y)) fun y => 𝒞.extension e (v y) :=
    ⟨fun _ => 𝒞.sum_mul_mem _ _ fun _ => (𝒞.unit_spec _).1, fun γ x => .input ⟨(γ, x), rfl⟩⟩
  let onCube (c : 𝒞.cube) (y : Y) := χ (𝒞.extension e (v y) c)
  have longer : affineForms (fun i y => v y i) ≤ affineForms onCube :=
    Submodule.span_mono <| Set.insert_subset_insert <| Set.range_subset_iff.2 fun i =>
      ⟨e i, funext fun y => by simpa only [extensionBits, one_mul] using 𝒞.extensionBits_cube e hχ (v y) i⟩
  -- Extend the new message, split each of its bits into terms, and send the terms as a codeword.
  let extended := Replacement.combinations (fun (p : K × Γ) i => χ (p.1 * 𝒞.unit (e i) p.2))
    (fun i => ⟨(1, e i), fun x => (𝒞.extensionBits_eq_sum ..).symm.trans (𝒞.extensionBits_cube e hχ x i)⟩) longer
  refine (ReplacedBy.pi fun _ : K × Γ => word.replacedBy hχ hK).after (extended.trans (.terms fun _ => onCube)) le_rfl
    fun old terms new (related : ∀ y, ∃ _, _ ∧ _) codewords p => ?_
  obtain ⟨E, hE, same⟩ := codewords p
  refine ⟨E, hE, fun y => ?_⟩
  obtain ⟨b, ⟨-, combined⟩, -, split⟩ := related y
  calc χ (∑ c ∈ 𝒞.cube, E y c) = ∑ c : 𝒞.cube, χ (E y c) := by rw [map_sum, ← sum_coe_sort]
    _ = ∑ c, terms y (p, c) y := sum_congr rfl fun c _ => (same y c).symm
    _ = b p y := (split p y).symm
    _ = _ := (combined p y).trans (𝒞.extensionBits_eq_sum ..).symm

end Code

namespace DiscountCode

variable (𝒟 : DiscountCode n q w)

/-- In `a` blocks of variables, the sum of a codeword over the cube takes `a + 1` layers of gates. -/
theorem exists_power (a : ℕ) : ∃ (Γ : Type) (_ : Fintype Γ) (𝒞 : Code 𝒟.K Γ),
    #𝒞.cube = 2 ^ (q * a) ∧ Fintype.card Γ ≤ 2 ^ ((w + q) * a) ∧
    ∀ {Y : Type} {t : ℕ} {A : Set (Y → F2)} {G : Y → Γ → 𝒟.K}, 𝒞.IsWord 𝒟.χ 2 t A G →
      Computes (𝒟.gate 2 t) A (2 ^ ((3 * w + q) * a)) (a + 1) {fun y => 𝒟.χ (∑ c ∈ 𝒞.cube, G y c)} := by
  have hw := 𝒟.one_le
  induction a with
  | zero =>
    exact ⟨Unit, inferInstance, .point _, by simp [Code.point], by simp, fun word =>
      .gate (gate_of_hasDepth ((word.bits 1 ()).congr (by simp [Code.point])) one_le_two)⟩
  | succ a ih =>
    obtain ⟨Γ, _, 𝒞, cube, grid, sums⟩ := ih
    refine ⟨𝒟.Γ × Γ, inferInstance, 𝒟.code.prod 𝒞, ?_, ?_, fun {Y t A G} word => ?_⟩
    · rw [Code.prod_cube, card_product, 𝒟.card_cube, cube]
      ring
    · exact (Fintype.card_prod ..).trans_le (Size.mul 𝒟.card_grid grid (by linarith))
    -- Sum each row over the other blocks. These sums form a codeword, which one more gate adds up.
    let rowSum (p : 𝒟.K × 𝒟.Γ) (y : Y) := 𝒟.χ (∑ c ∈ 𝒞.cube, p.1 * G y (p.2, c))
    have row (x : 𝒟.Γ) : 𝒞.IsWord 𝒟.χ 2 t A fun y c => G y (x, c) :=
      ⟨fun y => (Code.mem_prod.1 (word.mem y)).2 x, fun γ c => word.bits γ (x, c)⟩
    have rows := Computes.range (f := rowSum) fun p => sums ((row p.2).const_mul p.1)
    have total : 𝒟.gate 2 t (Set.range rowSum) fun y => 𝒟.χ (∑ c ∈ (𝒟.code.prod 𝒞).cube, G y c) :=
      ⟨fun y x => ∑ c ∈ 𝒞.cube, G y (x, c),
        ⟨fun y => Code.partialSum_mem (word.mem y), fun γ x => .input ⟨(γ, x), by simp only [rowSum, mul_sum]⟩⟩,
        fun y => by simp only [Code.prod_cube, sum_product]⟩
    exact (Computes.comp (.gate total) rows).mono
      (Size.add (b := 0) (Size.mul 𝒟.card_bits le_rfl le_rfl) le_rfl (by rw [Nat.mul_succ]; omega)) le_rfl

variable (ι) in
/-- **One more affine message.** Let `ext v` list the bits of the low-degree extension of `v`. A secret affine image of
`v` is replaced by polynomially many labels of `ext v`, from which `a + 1` layers of gates compute its extension. -/
theorem exists_extension {a : ℕ} (ha : 1 ≤ a) (hι : Fintype.card ι ≤ 2 ^ (q * a)) :
    ∃ (μ : Type) (ext : (ι → F2) → μ → F2), (∀ i, ∃ p, ∀ v, ext v p = v i) ∧ ∀ {Y : Type} (v : Y → ι → F2),
      let known := formulas (bitsOf fun y => ext (v y)) 0
      ReplacedBy (fun _ : ι => affineForms fun i y => v y i) known (2 ^ (3 * (q * a))) fun new old =>
        Computes (𝒟.gate 2 (1 + w)) (new ∪ known) (2 ^ (3 * (q * a))) (a + 1) (bitsOf fun y => ext (old y)) := by
  obtain ⟨Γ, _, 𝒞, cube, grid, sums⟩ := 𝒟.exists_power a
  have : Nonempty 𝒞.cube := (card_pos.1 ((Nat.two_pow_pos _).trans_eq cube.symm)).to_subtype
  obtain ⟨e⟩ : Nonempty (ι ↪ 𝒞.cube) := Function.Embedding.nonempty_of_card_le (by simpa [cube] using hι)
  have field := 𝒟.hasDiscount.card_field
  have bits := (Fintype.card_prod ..).trans_le (Size.mul field grid le_rfl)
  have small := Nat.mul_le_mul_right a 𝒟.small
  have := Nat.le_mul_of_pos_right w ha
  refine ⟨_, 𝒞.extensionBits 𝒟.χ e, fun i => ⟨_, fun v => 𝒞.extensionBits_cube e 𝒟.χ_one v i⟩, fun v => ?_⟩
  refine ReplacedBy.mono (𝒞.replacedBy_sums e 𝒟.χ_one field v) subset_rfl
    (Size.mul bits (Size.mul bits le_rfl le_rfl) (by linarith)) fun new old codewords => ?_
  choose E words same using codewords
  exact ((Computes.range fun p => sums (words p)).mono (Size.mul bits le_rfl (by linarith))
    le_rfl).mono_outputs (Set.range_subset_iff.2 fun p => ⟨p, funext (same p)⟩)

end DiscountCode

end LogDepthKeys
