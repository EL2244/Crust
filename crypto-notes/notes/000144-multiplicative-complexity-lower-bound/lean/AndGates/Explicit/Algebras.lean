import AndGates.Explicit.Polynomials

/-!
# Linear algebra in the ring 𝔽₂[X] / (f)

Sums and products in this ring take polynomial time. By Gaussian elimination, so does finding the kernel of a linear map,
or the polynomial of least degree that annihilates an element.
-/

noncomputable section

namespace AndGates.Shoup

open Complexity Matrix Polynomial

variable {α : Type} {e : α → Tree} {R : α → Type} [∀ a, Coded (R a)]

/-- Repeated squaring. -/
theorem ptime_pow_two_pow [∀ a, CommMonoid (R a)] {x : ∀ a, R a} {k : α → ℕ} (mul : PMul e R) (hx : PTime e x)
    (hk : PTime e k) : PTime e fun a => x a ^ 2 ^ k a :=
  .recurrence (σ := fun a i => x a ^ 2 ^ i) (f := fun _ _ y => y * y) mul.bounded
    (fun _ _ _ => by rw [pow_succ, pow_mul, sq]) hk (hx.congr fun _ => pow_one _) (by polytime)

variable [∀ a, CommRing (R a)] [∀ a, Algebra 𝔽₂ (R a)]

variable (e R) in
/-- In the rings `R a`, one can add, multiply, and pass to and from coordinates in polynomial time. -/
structure ComputedAlgebra : Prop where
  add : PAdd e R
  mul : PMul e R
  coordinates : ∃ (n : α → ℕ) (φ : ∀ a, R a ≃ₗ[𝔽₂] Vec (n a)), PTime e n ∧ (PTime (ext e R) fun p => φ p.1 p.2) ∧
    PTime (ext e fun a => Vec (n a)) fun p => (φ p.1).symm p.2

/-- The ring `𝔽₂[X] / (f)` is of this kind when it is written in the basis `1, X, X², …`. -/
theorem computedAlgebra_adjoinRoot {f : α → 𝔽₂[X]} (hf : PTime e f) (nonconstant : ∀ a, 0 < (f a).natDegree) :
    ∃ _ : ∀ a, Coded (AdjoinRoot (f a)),
      ComputedAlgebra e (fun a => AdjoinRoot (f a)) ∧ PTime e fun a => AdjoinRoot.root (f a) := by
  obtain ⟨n, c, hn, hc, pos, rfl⟩ : ∃ (n : α → ℕ) (c : ∀ a, Vec (n a)),
      PTime e n ∧ PTime e c ∧ (∀ a, 0 < n a) ∧ f = fun a => monicWith (c a) :=
    ⟨fun a => (f a).natDegree, fun a i => (f a).coeff i, by polytime, by polytime, nonconstant,
      funext fun a => (monicWith_coeff (monic_of_ne_zero (ne_zero_of_natDegree_gt (nonconstant a))) rfl).symm⟩
  have root (a) : aeval (AdjoinRoot.root (monicWith (c a))) (monicWith (c a)) = 0 := by simp
  have vectors : PAdd e fun a => Vec (n a) := by polytime
  have := vectors.bounded
  have product : PTime (ext e fun a => Vec (n a) × Vec (n a)) fun p => mulCoordinates (c p.1) p.2.1 p.2.2 := by
    polytime [PTime.neg']
  have unit : PTime e fun a => (Pi.single ⟨0, pos a⟩ 1 : Vec (n a)) := by polytime
  have generator : PTime e fun a => if h : 1 < n a then Pi.single ⟨1, h⟩ 1 else -c a := by polytime [PTime.neg']
  let φ (a) := LinearEquiv.ofBijective _ (ofCoordinates_bijective (c a))
  let _ (a) : Coded (AdjoinRoot (monicWith (c a))) := .comap (φ a).symm (φ a).symm.injective
  -- An element is computed if its coordinates are.
  have via {β : Type} {e' : β → Tree} (ψ : β → α) {v : ∀ b, Vec (n (ψ b))} {x : ∀ b, AdjoinRoot (monicWith (c (ψ b)))}
      (hv : PTime e' v) (eq : ∀ b, φ _ (v b) = x b) : PTime e' x :=
    hv.congr (g := fun b => (φ _).symm (x b)) fun b => (φ _).symm_apply_eq.2 (eq b).symm
  have single (a i) : φ a (Pi.single i 1) = AdjoinRoot.root _ ^ i.val := by
    simp [φ, ofCoordinates_apply, Pi.single_apply]
  have bounded := vectors.bounded.of_codes (fun a => (φ a).symm) fun _ _ => rfl
  let both (p : Σ a, AdjoinRoot (monicWith (c a)) × AdjoinRoot (monicWith (c a))) : Σ a, Vec (n a) × Vec (n a) :=
    ⟨p.1, (φ p.1).symm p.2.1, (φ p.1).symm p.2.2⟩
  refine ⟨_, ⟨⟨bounded, ?zero, ?add⟩, ⟨bounded, ?one, ?mul⟩, n, fun a => (φ a).symm, hn, PTree.self.snd, ?back⟩, ?root⟩
  case zero => exact via id vectors.zero fun _ => map_zero _
  case one => exact via id unit fun _ => (single ..).trans (pow_zero _)
  case back => exact via Sigma.fst PTime.var fun _ => rfl
  case add => exact via Sigma.fst (vectors.add.pull both .self) (by simp [both])
  case mul =>
    exact via Sigma.fst (product.pull both .self) fun p =>
      (ofCoordinates_mul (root _) ..).trans (congrArg₂ _ ((φ _).apply_symm_apply _) ((φ _).apply_symm_apply _))
  case root =>
    refine via (fun a => a) generator fun a => ?_
    split_ifs with h
    · exact (single ..).trans (pow_one _)
    · have one : n a = 1 := by have := pos a; omega
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, ← root a]
      conv_rhs => arg 2; rw [monicWith]
      simp [φ, ofCoordinates_apply, Algebra.smul_def, one]

namespace ComputedAlgebra

variable {x w : ∀ a, R a}

theorem finite (h : ComputedAlgebra e R) (a : α) : Finite (R a) :=
  let ⟨_, φ, _⟩ := h.coordinates
  .of_injective _ (φ a).injective

theorem ptime_aeval {f : α → 𝔽₂[X]} (add : PAdd e R) (mul : PMul e R) (hx : PTime e x) (hf : PTime e f) :
    PTime e fun a => aeval (x a) (f a) := by
  simp only [aeval_eq_sum_range]
  polytime

/-- A list that spans the kernel of a linear map can be computed. -/
theorem exists_kernel (h : ComputedAlgebra e R) (T : ∀ a, R a →ₗ[𝔽₂] R a) (hT : PTime (ext e R) fun p => T p.1 p.2) :
    ∃ l : ∀ a, List (R a), PTime e l ∧
      ∀ a, (∀ x ∈ l a, T a x = 0) ∧ ∀ x, T a x = 0 → x ∈ Submodule.span 𝔽₂ {x | x ∈ l a} := by
  obtain ⟨n, φ, hn, hφ, hφ'⟩ := h.coordinates
  obtain ⟨A, hA, matrix⟩ : ∃ A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) 𝔽₂, PTime e A ∧
      ∀ a v, A a *ᵥ v = φ a (T a ((φ a).symm v)) :=
    ⟨fun a => .of fun i j => φ a (T a ((φ a).symm (Pi.single j 1))) i, by polytime, fun a v =>
      LinearMap.toMatrix'_mulVec ((φ a).toLinearMap ∘ₗ T a ∘ₗ (φ a).symm.toLinearMap) v⟩
  refine ⟨fun a => List.ofFn fun j => (φ a).symm (kernelProjection (A a) *ᵥ Pi.single j 1), by polytime,
    fun a => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    rw [← (φ a).map_eq_zero_iff, ← matrix, mulVec_mulVec, mul_kernelProjection, zero_mulVec]
  · have fixed := kernelProjection_mulVec (A a) (x := φ a x) (by simp [matrix, hx])
    rw [← (φ a).symm_apply_apply x, ← fixed, pi_eq_sum_univ' (φ a x)]
    simp only [mulVec_sum, mulVec_smul, map_sum, map_smul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_ofFn.2 ⟨j, rfl⟩))

/-- The polynomials `p` with `p(x) w = 0` are the multiples of one polynomial, and it can be computed. For each degree we
solve a linear system, and we take the least degree for which there is a solution. -/
theorem exists_annihilator (h : ComputedAlgebra e R) (hx : PTime e x) (hw : PTime e w) :
    ∃ g : α → 𝔽₂[X], PTime e g ∧ ∀ a, g a ≠ 0 ∧ ∀ p, g a ∣ p ↔ aeval (x a) p * w a = 0 := by
  obtain ⟨add, mul, n, φ, hn, hφ, -⟩ := h
  obtain ⟨c, hc, solves⟩ := PTime.exists_mulVec_eq (e := ext e fun _ => ℕ) (K := fun _ => 𝔽₂)
    (A := fun p => .of fun i (j : Fin p.2) => φ p.1 (x p.1 ^ j.val * w p.1) i) (b := fun p => -φ p.1 (x p.1 ^ p.2 * w p.1))
    (.const _) (by polytime) (by polytime) (by polytime)
  have system (a) {k} (c : Vec k) : aeval (x a) (monicWith c) * w a = 0 ↔
      (Matrix.of fun i (j : Fin k) => φ a (x a ^ j.val * w a) i) *ᵥ c = -φ a (x a ^ k * w a) := by
    rw [← (φ a).map_eq_zero_iff, eq_neg_iff_add_eq_zero, add_comm]
    simp [monicWith, ← Algebra.smul_def, add_mul, Finset.sum_mul, funext_iff, mulVec, dotProduct, mul_comm (c _)]
  let Works (a k) : Prop := aeval (x a) (monicWith (c ⟨a, k⟩)) * w a = 0
  have works {a} {p : 𝔽₂[X]} (ne : p ≠ 0) (hp : aeval (x a) p * w a = 0) : Works a p.natDegree :=
    (system ..).2 (solves ⟨a, _⟩ ⟨_, (system a _).1 ((monicWith_coeff (monic_of_ne_zero ne) rfl).symm ▸ hp)⟩)
  have least (a) : ∃ k : Fin (n a + 1), Works a k ∧ ∀ j < k.val, ¬Works a j := by
    classical
    have := Module.Finite.equiv (φ a).symm
    have some := works (minpoly.ne_zero (IsIntegral.of_finite 𝔽₂ (x a))) (a := a) (by simp)
    have small := (minpoly.natDegree_le (A := 𝔽₂) (x a)).trans (φ a).finrank_eq.le
    exact ⟨⟨Nat.find ⟨_, some⟩, (Nat.find_min' _ some).trans_lt (Nat.lt_succ_of_le (by simpa using small))⟩,
      Nat.find_spec ⟨_, some⟩, fun j => Nat.find_min _⟩
  obtain ⟨k, hk, least⟩ := PDec.exists_ptime (.fin hn.succ) (by polytime [ptime_aeval]) least
  refine ⟨fun a => monicWith (c ⟨a, k a⟩), by polytime, fun a => ⟨(monic_monicWith _).ne_zero, fun p => ?_⟩⟩
  have multiple (q) : aeval (x a) (monicWith (c ⟨a, k a⟩) * q) * w a = 0 := by
    rw [map_mul, mul_right_comm, (least a).1, zero_mul]
  refine ⟨fun ⟨q, hq⟩ => hq ▸ multiple q, fun hp => (modByMonic_eq_zero_iff_dvd (monic_monicWith _)).1 ?_⟩
  by_contra ne
  refine (least a).2 _ ?_ (works ne (by rw [modByMonic_eq_sub_mul_div, map_sub, sub_mul, hp, multiple, sub_self]))
  exact (natDegree_lt_iff_degree_lt ne).2 ((degree_modByMonic_lt p (monic_monicWith _)).trans_eq (degree_monicWith _))

/-- Minimal polynomials can be computed. -/
theorem ptime_minpoly (h : ComputedAlgebra e R) (hx : PTime e x) : PTime e fun a => minpoly 𝔽₂ (x a) := by
  obtain ⟨g, hg, spec⟩ := h.exists_annihilator hx h.mul.one
  simp only [mul_one] at spec
  exact hg.congr fun a => (minpoly.unique _ _ (monic_of_ne_zero (spec a).1) (((spec a).2 _).1 dvd_rfl)
    fun q monic root => degree_le_of_dvd (((spec a).2 q).2 root) monic.ne_zero).symm

end ComputedAlgebra

end AndGates.Shoup
