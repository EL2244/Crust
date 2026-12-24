import LogDepthKeys.Affine.Weights

/-!
# Codes that multiply, and the discount on a batch

Section 11 uses few properties of Reed–Muller codes. Any values on a cube extend to a codeword, codewords can be
multiplied, and many labels of the sum over the cube can be replaced by few labels of each entry.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

/-- The bits of the entries of `G`. We call `χ (γ * x)`, for all `γ`, the bits of a field element `x`. -/
def valueBits {Y K Γ : Type} [Field K] (χ : K →+ F2) (G : Y → Γ → K) (p : K × Γ) (y : Y) : F2 := χ (p.1 * G y p.2)

/-- Linear codes on the grid `Γ` that behave like the polynomials of each degree. The unit of degree is the degree that
it takes to interpolate on the cube. -/
structure Code (K Γ : Type) [Field K] where
  cube : Finset Γ
  degree : ℕ → Submodule K (Γ → K)
  one_mem : ∀ D, 1 ∈ degree D
  mul_mem : ∀ {D D' G H}, G ∈ degree D → H ∈ degree D' → G * H ∈ degree (D + D')
  exists_extension : ∀ v : Γ → K, ∃ G ∈ degree 1, ∀ c ∈ cube, G c = v c

namespace Code

variable {K Γ Γ' : Type} [Field K] (𝒞 : Code K Γ) (𝒞' : Code K Γ') {D D' : ℕ}

theorem degree_mono (h : D ≤ D') : 𝒞.degree D ≤ 𝒞.degree D' := fun G hG => by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using 𝒞.mul_mem hG (𝒞.one_mem e)

open Classical in
/-- A codeword that is 1 at `c` and 0 on the rest of the cube. -/
def unit (c : Γ) : Γ → K := (𝒞.exists_extension fun x => if x = c then 1 else 0).choose

open Classical in
theorem unit_spec (c : Γ) : 𝒞.unit c ∈ 𝒞.degree 1 ∧ ∀ x ∈ 𝒞.cube, 𝒞.unit c x = if x = c then 1 else 0 :=
  (𝒞.exists_extension fun x => if x = c then 1 else 0).choose_spec

/-- The low-degree extension of a function on the cube. -/
def extend (v : 𝒞.cube → K) (x : Γ) : K := ∑ c, v c * 𝒞.unit c x

theorem sum_mul_mem {ι : Type} (s : Finset ι) (v : ι → K) {G : ι → Γ → K} (h : ∀ i, G i ∈ 𝒞.degree D) :
    (fun x => ∑ i ∈ s, v i * G i x) ∈ 𝒞.degree D := by
  rw [← sum_fn]
  exact Submodule.sum_smul_mem _ v fun i _ => h i

theorem extend_mem (v : 𝒞.cube → K) : 𝒞.extend v ∈ 𝒞.degree 1 :=
  𝒞.sum_mul_mem univ v fun c => (𝒞.unit_spec c).1

@[simp] theorem extend_apply (v : 𝒞.cube → K) (c : 𝒞.cube) : 𝒞.extend v c = v c := by
  rw [extend, sum_eq_single c, (𝒞.unit_spec _).2 c c.2, ite_eq_left rfl, mul_one]
  · exact fun c' _ h => by rw [(𝒞.unit_spec _).2 c c.2, ite_eq_right fun e => h (Subtype.ext e.symm), mul_zero]
  · simp

/-- Polynomials in two blocks of variables: all rows and all columns are codewords. -/
def prod : Code K (Γ × Γ') where
  cube := 𝒞.cube ×ˢ 𝒞'.cube
  degree D :=
    { carrier := {G | (∀ x', (fun x => G (x, x')) ∈ 𝒞.degree D) ∧ ∀ x, (fun x' => G (x, x')) ∈ 𝒞'.degree D}
      zero_mem' := ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' h h' := ⟨fun x' => add_mem (h.1 x') (h'.1 x'), fun x => add_mem (h.2 x) (h'.2 x)⟩
      smul_mem' c _ h := ⟨fun x' => Submodule.smul_mem _ c (h.1 x'), fun x => Submodule.smul_mem _ c (h.2 x)⟩ }
  one_mem D := ⟨fun _ => 𝒞.one_mem D, fun _ => 𝒞'.one_mem D⟩
  mul_mem h h' := ⟨fun x' => 𝒞.mul_mem (h.1 x') (h'.1 x'), fun x => 𝒞'.mul_mem (h.2 x) (h'.2 x)⟩
  exists_extension v := by
    -- Extend each row, and then each column.
    choose row mem agrees using fun c : Γ => 𝒞'.exists_extension fun c' => v (c, c')
    refine ⟨fun x => 𝒞.extend (fun c => row c x.2) x.1, ⟨fun x' => 𝒞.extend_mem fun c => row c x', fun x => ?_⟩,
      fun c hc => ?_⟩
    · simpa only [extend, mul_comm (𝒞.unit _ x)] using
        𝒞'.sum_mul_mem univ (fun c : 𝒞.cube => 𝒞.unit c x) fun c => mem c
    · obtain ⟨h, h'⟩ := mem_product.1 hc
      exact (𝒞.extend_apply (fun x => row x c.2) ⟨c.1, h⟩).trans (agrees c.1 c.2 h')

@[simp] theorem prod_cube : (𝒞.prod 𝒞').cube = 𝒞.cube ×ˢ 𝒞'.cube := rfl

variable {𝒞 𝒞'} in
theorem mem_prod {G : Γ × Γ' → K} : G ∈ (𝒞.prod 𝒞').degree D ↔
    (∀ x', (fun x => G (x, x')) ∈ 𝒞.degree D) ∧ ∀ x, (fun x' => G (x, x')) ∈ 𝒞'.degree D := Iff.rfl

variable {𝒞 𝒞'} in
/-- Summing over one block of variables leaves a codeword in the other, as in the sumcheck protocol. -/
theorem partialSum_mem {G : Γ × Γ' → K} (h : G ∈ (𝒞.prod 𝒞').degree D) :
    (fun x => ∑ c ∈ 𝒞'.cube, G (x, c)) ∈ 𝒞.degree D := by
  simpa using 𝒞.sum_mul_mem 𝒞'.cube (fun _ => 1) (mem_prod.1 h).1

variable (K) in
/-- Polynomials in no variables. -/
def point : Code K Unit where
  cube := univ
  degree _ := ⊤
  one_mem _ := trivial
  mul_mem _ _ := trivial
  exists_extension v := ⟨v, trivial, fun _ _ => rfl⟩

/-- `π` maps codewords to codewords, as a translation does. -/
def IsSymmetry (π : Γ → Γ) : Prop := ∀ D, ∀ G ∈ 𝒞.degree D, (fun x => G (π x)) ∈ 𝒞.degree D

/-- The grid is covered by `n` copies of the cube, the subcubes. -/
def Covers (n : ℕ) : Prop := ∃ π : Fin n → Γ → Γ, (∀ i, 𝒞.IsSymmetry (π i)) ∧ ∀ x, ∃ i, ∃ c ∈ 𝒞.cube, π i c = x

section
variable {𝒞 𝒞'} {n n' : ℕ}

theorem Covers.of_family {I : Type} [Fintype I] (π : I → Γ → Γ) (symmetric : ∀ i, 𝒞.IsSymmetry (π i))
    (covers : ∀ x, ∃ i, ∃ c ∈ 𝒞.cube, π i c = x) (hI : Fintype.card I ≤ n) : 𝒞.Covers n := by
  have : Nonempty {π // 𝒞.IsSymmetry π} := ⟨id, fun _ _ => id⟩
  obtain ⟨e, π', he⟩ := exists_fill (fun i => (⟨π i, symmetric i⟩ : {π // 𝒞.IsSymmetry π})) hI
  exact ⟨fun i => π' i, fun i => (π' i).2, fun x => let ⟨i, h⟩ := covers x; ⟨e i, by simpa only [he] using h⟩⟩

theorem Covers.mono (h : 𝒞.Covers n) (hn : n ≤ n') : 𝒞.Covers n' :=
  let ⟨π, symmetric, covers⟩ := h
  .of_family π symmetric covers ((Fintype.card_fin n).trans_le hn)

theorem Covers.prod (h : 𝒞.Covers n) (h' : 𝒞'.Covers n') : (𝒞.prod 𝒞').Covers (n * n') := by
  obtain ⟨π, symmetric, covers⟩ := h
  obtain ⟨π', symmetric', covers'⟩ := h'
  refine .of_family (fun (i : Fin n × Fin n') x => (π i.1 x.1, π' i.2 x.2)) (fun i D G hG => ?_) (fun x => ?_) (by simp)
  · obtain ⟨columns, rows⟩ := mem_prod.1 hG
    exact mem_prod.2 ⟨fun x' => symmetric i.1 D _ (columns (π' i.2 x')), fun x => symmetric' i.2 D _ (rows (π i.1 x))⟩
  · obtain ⟨i, c, hc, e⟩ := covers x.1
    obtain ⟨i', c', hc', e'⟩ := covers' x.2
    exact ⟨(i, i'), (c, c'), mem_product.2 ⟨hc, hc'⟩, Prod.ext e e'⟩

end

/-- **The discount on a batch** (the conclusion of Lemma 11.2). Labels of a bit of the sum over the cube, as many as the
cube has points, cost only `2 ^ w` labels of each bit of each entry, and the weights that decode them have depth `w²`.
The field is small, and a few copies of the cube cover the grid. -/
structure HasDiscount [Fintype K] [Fintype Γ] (χ : K →+ F2) (D w : ℕ) : Prop where
  card_field : Fintype.card K ≤ 2 ^ w
  cover : 𝒞.Covers (2 ^ w)
  discount : ∀ (Y : Type) (G : Y → Γ → K), (∀ y, G y ∈ 𝒞.degree D) →
    Weighted (Set.range (valueBits χ G)) (w ^ 2) (fun (_ : 𝒞.cube) y => χ (∑ c ∈ 𝒞.cube, G y c))
      fun p : Fin (2 ^ w) × K × Γ => valueBits χ G p.2

end Code

end LogDepthKeys
