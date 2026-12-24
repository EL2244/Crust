import PolynomialFactoring.Linear.Squaring

/-!
# A set to start from (Lemma 14.7)

Squaring needs a density below one. Suppose that the quadric has only one generic type, also when any vector is fixed.
Then all pairs `(u, y)` with `u` generic in the quadric and `y` generic in the quadric over `u` have one type. Take
three such vectors in turn, and then `y`. A phase that is invariant over `y` has one value at the seven nonempty sums of
the three, and since its third derivative is trivial, that value is one. So `u` lies in the quadric over `y`, and
`(u, y)` has the type of `(y, u)`. (No matchings) for objects forbids this.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω V B : Type} [Fintype Ω] [Fintype V] [AddCommGroup V] [Coding Ω V] [Coding Ω B] {ℓ : ℕ} [Fact ℓ.Prime]
  [Module (ZMod ℓ) V] {M : Coloring Ω} [M.Hides V]

variable (M ℓ) in
/-- `x` is a generic vector of the quadric over `b`. -/
structure Generic (b : B) (x : V) : Prop where
  mem : x ∈ M.quadric V ℓ b
  rk : M.rk x b = 1

variable [M.Short 280 B] {b : B} {x y u : V}

/-- Of two generic types, the smaller fills at most half of the quadric. -/
theorem Generic.same (hx : M.Generic ℓ b x) (hy : M.Generic ℓ b y) (none : ¬ M.HasSparseSet V ℓ b (1 / 2)) :
    M.Same (x, b) (y, b) := by
  have most {x} (h : M.Generic ℓ b x) : 1 / 2 * (#(M.quadric V ℓ b) : ℝ) < #(M.tp x b) := not_le.1 fun le =>
    none ⟨_, (invariant_quadric b).tp_subset h.mem, invariant_tp x b, ⟨x, M.self_mem_tp x b, h.rk⟩, le⟩
  by_contra apart
  have := card_le_card (union_subset ((invariant_quadric b).tp_subset hx.mem) ((invariant_quadric b).tp_subset hy.mem))
  rw [card_union_of_disjoint (disjoint_left.2 fun _ h k => apart ((mem_tp.1 h).trans (mem_tp.1 k).symm)),
    ← Nat.cast_le (α := ℝ), Nat.cast_add] at this
  linarith [most hx, most hy]

theorem Generic.mono {C : Type} [Coding Ω C] [M.Short 280 C] {c : C} (h : M.Generic ℓ b x) (finer : M.Determines b c) :
    M.Generic ℓ c x := ⟨finer.quadric_subset h.mem, by ranks [h.rk, M.rk_le_one x c]⟩

theorem Generic.add (hx : M.Generic ℓ b x) (hu : M.Generic ℓ () u) (named : M.Determines b u) :
    M.Generic ℓ () (x + u) := by
  have : M.Determines (x + u, b) x := by simpa using (by determined : M.Determines (x + u, b) (x + u - u))
  exact ⟨add_mem_quadric (by determined) hu.mem hx.mem, by ranks [hx.rk, M.rk_le_one (x + u) ()]⟩

variable (M V ℓ) in
theorem exists_generic_vector (b : B) : ∃ x : V, M.Generic ℓ b x :=
  (M.exists_generic_of_dense b (M.dense_quadric V ℓ b)).imp fun _ h => ⟨h.1, h.2⟩

variable (M V ℓ) in
/-- With at most one vector fixed, the quadric has an invariant subset of rank one and density at most one half. -/
theorem exists_start : M.HasSparseSet V ℓ () (1 / 2) ∨ ∃ u : V, M.HasSparseSet V ℓ u (1 / 2) := by
  by_contra! none
  have pairs {u y u' y' : V} (hu : M.Generic ℓ () u) (hy : M.Generic ℓ u y) (hu' : M.Generic ℓ () u')
      (hy' : M.Generic ℓ u' y') : M.Same (u, y) (u', y') := by
    obtain ⟨z, same⟩ := Same.extend (show M.Same u u' by rearrange hu.same hu' none.1) y
    have hz : M.Generic ℓ u' z := ⟨((invariant_mem_quadric (ℓ := ℓ)).eq_of_same same).mp hy.mem,
      (Same.rk_eq (by rearrange same.symm)).trans hy.rk⟩
    exact same.trans (by rearrange hz.same hy' (none.2 u'))
  obtain ⟨x₁, h₁⟩ := M.exists_generic_vector V ℓ ()
  obtain ⟨x₂, h₂⟩ := M.exists_generic_vector V ℓ x₁
  obtain ⟨x₃, h₃⟩ := M.exists_generic_vector V ℓ (x₁, x₂)
  obtain ⟨y, hy⟩ := M.exists_generic_vector V ℓ (x₁, x₂, x₃)
  -- The seven sums have one type over `y`.
  have alike {u : V} (hu : M.Generic ℓ () u) (named : M.Determines (x₁, x₂, x₃) u) : M.Same (x₁, y) (u, y) :=
    pairs h₁ (hy.mono (by determined)) hu (hy.mono named)
  have g₂ : M.Generic ℓ () x₂ := h₂.mono (by determined)
  have g₁₂ := h₂.add h₁ (by determined)
  have s₂ := alike g₂ (by determined)
  have s₁₂ := alike g₁₂ (by determined)
  have s₃ := alike (h₃.mono (.unit M _ ())) (by determined)
  have s₁₃ := alike (h₃.add h₁ (by determined)) (by determined)
  have s₂₃ := alike (h₃.add g₂ (by determined)) (by determined)
  have s₁₂₃ := alike (h₃.add g₁₂ (by determined)) (by determined)
  have inside : x₁ ∈ M.core V y := by simpa using (s₁₂.symm.trans s₂).sub_mem_core
  have back : M.Generic ℓ y x₁ := by
    refine ⟨mem_quadric.2 fun χ hχ => ?_, by ranks only [h₁.rk, hy.rk, M.rk_le_one y ()]⟩
    obtain ⟨β, phase⟩ := hχ.1
    have cube : χ (x₃ + (x₂ + x₁)) * χ x₁ * χ x₂ * χ x₃ = χ (x₂ + x₁) * χ (x₃ + x₁) * χ (x₃ + x₂) := by
      simp only [phase.add, map_add, AddMonoidHom.add_apply, AddChar.map_add_eq_mul]
      ring
    have value {u : V} := hχ.eq_of_same (z := u) inside
    rw [← value s₂, ← value s₃, ← value s₁₂, ← value s₁₃, ← value s₂₃, ← value s₁₂₃] at cube
    exact mul_left_cancel₀ (pow_ne_zero 3 (phase.ne_zero x₁)) (by linear_combination cube)
  have swap := pairs h₁ (hy.mono (by determined)) (hy.mono (.unit M _ ())) back
  obtain rfl : x₁ = y := congrArg Prod.fst
    (Same.eq_of_determines (show M.Same ((x₁, y), ()) ((y, x₁), ()) by rearrange swap) (by determined))
  exact absurd ((Determines.refl M x₁).rk_eq_zero.symm.trans back.rk) (by omega)

end PolynomialFactoring.Coloring
