import Mathlib

/-!
# Farkas' lemma

Theorems of the alternative over an ordered field, first for linear functionals on any vector space and then for
matrices. The proof eliminates one inequality at a time.
-/

open Finset Matrix

variable {K V ι m n : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

/-! ## Linear functionals -/

/-- Farkas' lemma: a functional that is nonnegative wherever the `a i` are is a nonnegative combination of them. -/
theorem farkas_finset (s : Finset ι) (a : ι → V →ₗ[K] K) (b : V →ₗ[K] K)
    (h : ∀ x, (∀ i ∈ s, 0 ≤ a i x) → 0 ≤ b x) : ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∀ x, b x = ∑ i ∈ s, y i * a i x := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x (by simp)
    have h2 := h (-x) (by simp)
    rw [map_neg] at h2
    rw [sum_empty]
    exact le_antisymm (neg_nonneg.1 h2) h1
  | insert j s hj ih =>
    suffices ∃ (t : K) (y : ι → K), 0 ≤ t ∧ (∀ i, 0 ≤ y i) ∧ ∀ x, b x = t * a j x + ∑ i ∈ s, y i * a i x by
      obtain ⟨t, y, ht, hy, e⟩ := this
      refine ⟨fun i => if i = j then t else y i, fun i => ?_, fun x => ?_⟩
      · by_cases hi : i = j <;> simp [hi, ht, hy]
      · rw [sum_insert hj, e]
        congr 1
        · simp
        · exact sum_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
    by_cases hs : ∀ x, (∀ i ∈ s, 0 ≤ a i x) → 0 ≤ b x
    · obtain ⟨y, hy, e⟩ := ih a b hs
      exact ⟨0, y, le_rfl, hy, fun x => by rw [e, zero_mul, zero_add]⟩
    push Not at hs
    obtain ⟨z, hz, hb⟩ := hs
    have haz : a j z < 0 := not_le.1 fun h0 => hb.not_ge (h z ((forall_mem_insert _ _ _).2 ⟨h0, hz⟩))
    -- project along `z` onto the hyperplane `a j = 0`
    have proj (f : V →ₗ[K] K) (x : V) : (f - (f z / a j z) • a j) x = f (x - (a j x / a j z) • z) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
      ring
    obtain ⟨y, hy, e⟩ := ih (fun i => a i - (a i z / a j z) • a j) (b - (b z / a j z) • a j) fun x hx => by
      simp only [proj] at hx ⊢
      refine h _ ((forall_mem_insert _ _ _).2 ⟨?_, hx⟩)
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ haz.ne, sub_self]
    refine ⟨(b z - ∑ i ∈ s, y i * a i z) / a j z, y, div_nonneg_of_nonpos ?_ haz.le, hy, fun x => ?_⟩
    · exact sub_nonpos.2 (hb.le.trans (sum_nonneg fun i hi => mul_nonneg (hy i) (hz i hi)))
    · have ex := e x
      simp only [proj] at ex
      simp only [map_sub, map_smul, smul_eq_mul, mul_sub, sum_sub_distrib, mul_left_comm (y _), ← mul_sum] at ex
      linear_combination ex

variable [Fintype ι] [Fintype m] [Fintype n]

/-- Farkas' lemma for a finite family of functionals. -/
theorem farkas_linear (a : ι → V →ₗ[K] K) (b : V →ₗ[K] K) (h : ∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) :
    ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∀ x, b x = ∑ i, y i * a i x :=
  farkas_finset univ a b fun x hx => h x fun i => hx i (mem_univ i)

/-- Farkas' lemma for the cone over a polyhedron. -/
theorem farkas_homogenized (a : ι → V →ₗ[K] K) (b : ι → K) (c : V →ₗ[K] K) (d : K)
    (h : ∀ x t, 0 ≤ t → (∀ i, a i x ≤ b i * t) → c x ≤ d * t) :
    ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ x, ∑ i, y i * a i x = c x) ∧ ∑ i, y i * b i ≤ d := by
  have slack (f : V →ₗ[K] K) (r : K) : ∃ g : V × K →ₗ[K] K, ∀ p, g p = r * p.2 - f p.1 :=
    ⟨r • LinearMap.snd K V K - f.comp (LinearMap.fst K V K), fun _ => rfl⟩
  choose g hg using slack
  obtain ⟨y, hy, e⟩ := farkas_linear (fun o : Option ι => o.elim (g 0 1) fun i => g (a i) (b i)) (g c d) fun p hp => by
    rw [hg, sub_nonneg]
    exact h p.1 p.2 (by simpa [hg] using hp none) fun i => by simpa [hg] using hp (some i)
  refine ⟨fun i => y (some i), fun i => hy _, fun x => ?_, ?_⟩
  · have := e (x, 0)
    simpa [hg, Fintype.sum_option] using this.symm
  · have : d = y none + ∑ i, y (some i) * b i := by simpa [hg, Fintype.sum_option] using e (0, 1)
    exact (le_add_of_nonneg_left (hy none)).trans this.ge

/-- A system `a i x ≤ b i` has a solution, or a nonnegative combination of it says that zero is negative. -/
theorem farkas_affine (a : ι → V →ₗ[K] K) (b : ι → K) :
    (∃ x, ∀ i, a i x ≤ b i) ∨ ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ x, ∑ i, y i * a i x = 0) ∧ ∑ i, y i * b i < 0 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨y, hy, e, lt⟩ := farkas_homogenized a b 0 (-1) fun x t ht hx => by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact (h ⟨t⁻¹ • x, fun i => by rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_comm]; exact hx i⟩).elim
  exact ⟨y, hy, e, lt.trans_lt neg_one_lt_zero⟩

/-- Every inequality that holds on a nonempty polyhedron follows from a nonnegative combination of its constraints. -/
theorem farkas_affine_implied (a : ι → V →ₗ[K] K) (b : ι → K) (c : V →ₗ[K] K) (d : K)
    (feasible : ∃ x, ∀ i, a i x ≤ b i) (h : ∀ x, (∀ i, a i x ≤ b i) → c x ≤ d) :
    ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ (∀ x, ∑ i, y i * a i x = c x) ∧ ∑ i, y i * b i ≤ d := by
  refine farkas_homogenized a b c d fun x t ht hx => ?_
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨z, hz⟩ := feasible
    simp only [mul_zero] at hx ⊢
    by_contra! hc
    have hr : 0 ≤ (d - c z + 1) / c x := div_nonneg (add_nonneg (sub_nonneg.2 (h z hz)) zero_le_one) hc.le
    have := h (z + ((d - c z + 1) / c x) • x) fun i => by
      rw [map_add, map_smul, smul_eq_mul]
      exact add_le_of_le_of_nonpos (hz i) (mul_nonpos_of_nonneg_of_nonpos hr (hx i))
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc.ne'] at this
    linarith
  · have := h (t⁻¹ • x) fun i => by rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_comm]; exact hx i
    rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_comm] at this

/-- Gordan's theorem: the functionals are all positive at some point, or a convex combination of them is zero. -/
theorem gordan (a : ι → V →ₗ[K] K) :
    (∃ x, ∀ i, 0 < a i x) ∨ ∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ x, ∑ i, y i * a i x = 0 := by
  rcases farkas_affine a fun _ => -1 with ⟨x, hx⟩ | ⟨y, hy, e, lt⟩
  · exact .inl ⟨-x, fun i => by rw [map_neg]; linarith [hx i]⟩
  · have pos : 0 < ∑ i, y i := by simpa using lt
    refine .inr ⟨fun i => y i / ∑ i, y i, fun i => div_nonneg (hy i) pos.le, ?_, fun x => ?_⟩
    · rw [← sum_div, div_self pos.ne']
    · simp only [div_mul_eq_mul_div, ← sum_div, e, zero_div]

/-! ## Vectors and matrices -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem exists_dot : ∃ f : (n → K) → (n → K) →ₗ[K] K, ∀ v x, f v x = v ⬝ᵥ x :=
  ⟨dotProductBilin K K, fun _ _ => rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem vecMul_eq {A : Matrix m n K} {y : m → K} {c : n → K} (h : ∀ x, ∑ i, y i * (A i ⬝ᵥ x) = c ⬝ᵥ x) :
    y ᵥ* A = c := by
  classical
  funext j
  have := h (Pi.single j 1)
  simp only [dotProduct_single, mul_one] at this
  exact this

/-- A vector lies in the cone generated by the `v i`, or a hyperplane through the origin separates it from them. -/
theorem farkas_cone (v : ι → n → K) (b : n → K) :
    (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * v i j = b j) ∨ ∃ w, (∀ i, 0 ≤ w ⬝ᵥ v i) ∧ w ⬝ᵥ b < 0 := by
  obtain ⟨f, hf⟩ := exists_dot (K := K) (n := n)
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨y, hy, e⟩ := farkas_linear (fun i => f (v i)) (f b) fun x => by
    simpa only [hf, dotProduct_comm _ x] using h x
  simp only [hf] at e
  exact ⟨y, hy, congrFun (vecMul_eq (A := Matrix.of v) fun x => (e x).symm)⟩

/-- A vector is a convex combination of the `v i`, or a hyperplane strictly separates it from them. -/
theorem farkas_polytope (v : ι → n → K) (b : n → K) :
    (∃ y : ι → K, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ j, ∑ i, y i * v i j = b j) ∨
      ∃ w c, (∀ i, c ≤ w ⬝ᵥ v i) ∧ w ⬝ᵥ b < c := by
  rcases farkas_cone (fun i (o : Option n) => o.elim 1 (v i)) (fun o => o.elim 1 b) with ⟨y, hy, e⟩ | ⟨w, hw, lt⟩
  · exact .inl ⟨y, hy, by simpa using e none, fun j => e (some j)⟩
  · have split (x : n → K) : (w ⬝ᵥ fun o => o.elim 1 x) = w none + (fun j => w (some j)) ⬝ᵥ x := by
      simp [dotProduct, Fintype.sum_option]
    simp only [split] at hw lt
    exact .inr ⟨fun j => w (some j), -w none, fun i => by linarith [hw i], by linarith⟩

/-- Farkas' lemma for `A x = b`, `x ≥ 0`. -/
theorem farkas_eq_nonneg (A : Matrix m n K) (b : m → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ∨ ∃ y, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0 := by
  rcases farkas_cone (fun j i => A i j) b with ⟨x, hx, e⟩ | ⟨y, hy, lt⟩
  · exact .inl ⟨x, hx, funext fun i => (dotProduct_comm _ _).trans (e i)⟩
  · exact .inr ⟨y, hy, lt⟩

/-- Farkas' lemma for `A x ≤ b`. -/
theorem farkas_le (A : Matrix m n K) (b : m → K) : (∃ x, A *ᵥ x ≤ b) ∨ ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  obtain ⟨f, hf⟩ := exists_dot (K := K) (n := n)
  have := farkas_affine (fun i => f (A i)) b
  simp only [hf] at this
  rcases this with ⟨x, hx⟩ | ⟨y, hy, e, lt⟩
  · exact .inl ⟨x, hx⟩
  · exact .inr ⟨y, hy, vecMul_eq fun x => by rw [e, zero_dotProduct], lt⟩

/-- Every inequality implied by a solvable system `A x ≤ b` follows from a nonnegative combination of its rows. -/
theorem farkas_implied (A : Matrix m n K) (b : m → K) (c : n → K) (d : K) (feasible : ∃ x, A *ᵥ x ≤ b)
    (h : ∀ x, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d) : ∃ y, 0 ≤ y ∧ y ᵥ* A = c ∧ y ⬝ᵥ b ≤ d := by
  obtain ⟨f, hf⟩ := exists_dot (K := K) (n := n)
  have := farkas_affine_implied (fun i => f (A i)) b (f c) d
  simp only [hf] at this
  obtain ⟨y, hy, e, le⟩ := this feasible h
  exact ⟨y, hy, vecMul_eq e, le⟩

/-- The constraints `x ≥ 0` can be written as further rows. -/
private theorem exists_stack (A : Matrix m n K) (b : m → K) : ∃ (A' : Matrix (m ⊕ n) n K) (b' : m ⊕ n → K),
    (∀ x, A' *ᵥ x ≤ b' ↔ 0 ≤ x ∧ A *ᵥ x ≤ b) ∧ ∀ y', 0 ≤ y' → ∃ y, 0 ≤ y ∧ y' ᵥ* A' ≤ y ᵥ* A ∧ y ⬝ᵥ b = y' ⬝ᵥ b' := by
  classical
  refine ⟨Matrix.of (Sum.elim (fun i j => A i j) fun k j => if k = j then -1 else 0), Sum.elim b 0, fun x => ?_,
    fun y hy => ⟨fun i => y (.inl i), fun i => hy _, fun j => ?_, ?_⟩⟩
  · simp [Pi.le_def, mulVec, dotProduct, and_comm]
  · simpa [vecMul, dotProduct, Fintype.sum_sum_type] using hy (.inr j)
  · simp [dotProduct, Fintype.sum_sum_type]

/-- Farkas' lemma for `A x ≤ b`, `x ≥ 0`. -/
theorem farkas_le_nonneg (A : Matrix m n K) (b : m → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ∨ ∃ y, 0 ≤ y ∧ 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0 := by
  obtain ⟨A', b', primal, dual⟩ := exists_stack A b
  rcases farkas_le A' b' with ⟨x, hx⟩ | ⟨y', hy', e, lt⟩
  · exact .inl ⟨x, (primal x).1 hx⟩
  · obtain ⟨y, hy, le, eq⟩ := dual y' hy'
    exact .inr ⟨y, hy, e ▸ le, eq ▸ lt⟩

/-- The inequalities implied by a solvable system `A x ≤ b`, `x ≥ 0`. -/
theorem farkas_implied_nonneg (A : Matrix m n K) (b : m → K) (c : n → K) (d : K) (feasible : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (h : ∀ x, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d) : ∃ y, 0 ≤ y ∧ c ≤ y ᵥ* A ∧ y ⬝ᵥ b ≤ d := by
  obtain ⟨A', b', primal, dual⟩ := exists_stack A b
  obtain ⟨y', hy', e, le'⟩ := farkas_implied A' b' c d (feasible.imp fun x => (primal x).2)
    fun x hx => h x ((primal x).1 hx).1 ((primal x).1 hx).2
  obtain ⟨y, hy, le, eq⟩ := dual y' hy'
  exact ⟨y, hy, e ▸ le, eq ▸ le'⟩
