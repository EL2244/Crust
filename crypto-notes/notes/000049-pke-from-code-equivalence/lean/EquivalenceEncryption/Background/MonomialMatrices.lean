import EquivalenceEncryption.Background.CountingCodes

/-! # Monomial matrices, and what a random instance looks like -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Equiv
variable {G : Symmetry} {p : OddPrime} {n : ℕ} {a b : 𝔽 p} {M N : Table p n} {I : Instance p n}

/-! ## The entries -/

theorem Symmetry.allows_one (G : Symmetry) : G.Allows (1 : 𝔽 p) := by cases G <;> simp [Allows]

namespace Symmetry.Allows

theorem ne_zero (h : G.Allows a) : a ≠ 0 := by
  rintro rfl
  cases G <;> simp [Allows] at h

theorem sign (h : G.Allows a) (hG : G ≠ .monomial) : a = 1 ∨ a = -1 := by
  cases G
  exacts [.inl h, h, absurd rfl hG]

theorem mul_self (h : G.Allows a) (hG : G ≠ .monomial) : a * a = 1 := by rcases h.sign hG with rfl | rfl <;> simp

theorem mul (ha : G.Allows a) (hb : G.Allows b) : G.Allows (a * b) := by
  cases G
  · rw [show a = 1 from ha, one_mul]; exact hb
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Allows]
  · exact mul_ne_zero ha hb

theorem inv (h : G.Allows a) : G.Allows a⁻¹ := by
  by_cases hG : G = .monomial
  · subst hG; exact inv_ne_zero h
  · rwa [inv_eq_of_mul_eq_one_left (h.mul_self hG)]

end Symmetry.Allows

/-! ## The matrices -/

section
variable (π σ : Perm (Fin n)) (d e : Fin n → 𝔽 p)

theorem monomialMatrix_apply (i j : Fin n) : monomialMatrix π d i j = if j = π i then d i else 0 := by
  simp [monomialMatrix, eq_comm]

theorem monomialMatrix_one : monomialMatrix 1 d = diagonal d := by simp [monomialMatrix]

theorem monomialMatrix_mul_apply (X : Table p n) (i j : Fin n) : (monomialMatrix π d * X) i j = d i * X (π i) j := by
  simp [Matrix.mul_apply, monomialMatrix_apply]

theorem monomialMatrix_mul : monomialMatrix π d * monomialMatrix σ e = monomialMatrix (σ * π) fun i => d i * e (π i) := by
  ext i j
  by_cases h : j = σ (π i) <;> simp [monomialMatrix_mul_apply, monomialMatrix_apply, h]

theorem smul_monomialMatrix (a : 𝔽 p) : a • monomialMatrix π d = monomialMatrix π fun i => a * d i := by
  ext i j
  simp [monomialMatrix_apply]

theorem monomialMatrix_mul_transpose : monomialMatrix π d * (monomialMatrix π e)ᵀ = diagonal fun i => d i * e i := by
  ext i j
  by_cases h : i = j <;> simp [monomialMatrix_mul_apply, monomialMatrix_apply, h]

end

theorem Symmetry.contains_monomialMatrix (π : Perm (Fin n)) {d : Fin n → 𝔽 p} (hd : ∀ i, G.Allows (d i)) :
    G.Contains (monomialMatrix π d) := ⟨π, d, hd, rfl⟩

theorem Symmetry.Contains.mul (hM : G.Contains M) (hN : G.Contains N) : G.Contains (M * N) := by
  obtain ⟨π, d, hd, rfl⟩ := hM
  obtain ⟨σ, e, he, rfl⟩ := hN
  exact monomialMatrix_mul π σ d e ▸ contains_monomialMatrix _ fun i => (hd i).mul (he _)

/-- A signed permutation is orthogonal. -/
theorem Symmetry.Contains.mul_transpose (h : G.Contains M) (hG : G ≠ .monomial) : M * Mᵀ = 1 := by
  obtain ⟨π, d, hd, rfl⟩ := h
  simp [monomialMatrix_mul_transpose, (hd _).mul_self hG]

theorem Solves.selfDual (h : Solves G I M) (hG : G ≠ .monomial) (hC : SelfDual I.1) : SelfDual I.2 :=
  h.2 ▸ hC.image (h.1.mul_transpose hG)

/-! ## Random instances -/

theorem Symmetry.pr_contains_pos (G : Symmetry) (p : OddPrime) (n : ℕ) : 0 < (unif (Table p n)).pr G.Contains :=
  pr_unif_pos ⟨_, contains_monomialMatrix 1 fun _ => G.allows_one⟩

theorem Symmetry.mem_support_uniform : M ∈ (G.uniform p n).support ↔ G.Contains M :=
  (Law.mem_support_cond (G.pr_contains_pos p n)).trans (and_iff_right (mem_support_unif M))

theorem of_mem_randomInstance (four : 4 ∣ n) {x : Instance p n × Table p n} (h : x ∈ (randomInstance G p n).support) :
    SelfDual x.1.1 ∧ Solves G x.1 x.2 := by
  obtain ⟨C, hC, hx⟩ := Law.mem_support_bind.1 h
  obtain ⟨M, hM, rfl⟩ := Law.mem_support_map.1 hx
  exact ⟨(mem_support_uniformSelfDual four).1 hC, Symmetry.mem_support_uniform.1 hM, rfl⟩

/-- The first code of a random instance is uniform. -/
theorem pr_randomInstance_code (G : Symmetry) (E : Code p n → Prop) :
    ((randomInstance G p n).pr fun x => E x.1.1) = (uniformSelfDual p n).pr E := by
  have code : (randomInstance G p n).map (·.1.1) = uniformSelfDual p n := by simp [randomInstance]
  rw [← code, Law.pr_map]

theorem success_le_add (G : Symmetry) {A A' : Instance p n → Law (Table p n)} {δ : ℝ} (h : ∀ I, Close δ (A I) (A' I)) :
    success G A ≤ success G A' + δ :=
  ((randomInstance G p n).ex_mono fun x => (h x.1).pr_le _).trans_eq (by rw [Law.ex_add, Law.ex_const, success])

theorem success_nonneg (G : Symmetry) (A : Instance p n → Law (Table p n)) : 0 ≤ success G A :=
  Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

end EquivalenceEncryption
