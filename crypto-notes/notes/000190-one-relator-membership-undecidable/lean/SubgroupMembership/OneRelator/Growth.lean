import SubgroupMembership.OneRelator.FreeByCyclic

/-!
# Quadratic growth (Section 3)

Conjugation by `s y₀` acts on the basis `v, w, y₀` of `F₃` as `v ↦ v`, `w ↦ v w`, `y₀ ↦ y₀⁻¹ w`. Its `n`-th power takes `w`
to `vⁿ w`, and so the length of the image of `y₀` is a sum of `n` terms that grow linearly.
-/

namespace SubgroupMembership

open FreeGroup (of lift mk norm invRev)
open Multiplicative (ofAdd)
open SemidirectProduct (inl inr)

/-- A change of basis and an inner automorphism do not change the mapping torus. -/
theorem MappingTorus.nonempty_mulEquiv_of_conj {N : Type} [Group N] {φ ψ : MulAut N} (β : MulAut N) (c : N)
    (h : ∀ n, β (ψ n) = c * φ (β n) * c⁻¹) : Nonempty (MappingTorus φ ≃* MappingTorus ψ) := by
  have acts (θ : MulAut N) (n) : (inl (θ n) : MappingTorus θ) = inr (ofAdd 1) * inl n * (inr (ofAdd 1))⁻¹ := by
    simp [← map_inv, ← SemidirectProduct.inl_aut]
  let back := extend ψ (inl.comp β.toMonoidHom) (inl c * inr (ofAdd 1) : MappingTorus φ) fun n => by
    simp [h, acts φ, mul_assoc]
  let there := extend φ (inl.comp β.symm.toMonoidHom) ((inl (β.symm c))⁻¹ * inr (ofAdd 1) : MappingTorus ψ) fun n => by
    obtain ⟨n, rfl⟩ := β.surjective n
    have : φ (β n) = c⁻¹ * β (ψ n) * c := by simp [h, mul_assoc]
    simp [this, acts ψ, mul_assoc]
  refine ⟨there.toMulEquiv back ?_ ?_⟩ <;>
    refine SemidirectProduct.hom_ext (MonoidHom.ext fun n => ?_) (MonoidHom.ext_mint ?_) <;>
    simp [there, back, extend]

namespace Growth

/-- Conjugation by `s y₀` on the basis `v, w, y₀`. -/
def ψ : MulAut (F 3) :=
  Nielsen.substitution ![of 0, of 0 * of 1, (of 2)⁻¹ * of 1] ![of 0, (of 0)⁻¹ * of 1, (of 0)⁻¹ * of 1 * (of 2)⁻¹]

/-- The basis `v = y₁ y₋₁⁻¹`, `w = y₁ y₀`, `y₀`. -/
def basis : MulAut (F 3) :=
  Nielsen.substitution ![of 2 * (of 0)⁻¹, of 2 * of 1, of 1] ![(of 0)⁻¹ * of 1 * (of 2)⁻¹, of 2, of 1 * (of 2)⁻¹]

theorem basis_ψ (g : F 3) : basis (ψ g) = (of 1)⁻¹ * E.monodromy (basis g) * (of 1)⁻¹⁻¹ := by
  have : basis.toMonoidHom.comp ψ.toMonoidHom =
      (MulAut.conj (of 1)⁻¹ * E.monodromy).toMonoidHom.comp basis.toMonoidHom := FreeGroup.ext_hom _ _ (by decide +kernel)
  exact DFunLike.congr_fun this g

/-! ## At most quadratic -/

theorem pow_v (n : ℕ) : (ψ ^ n) (of 0) = of 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pow_succ, ψ] using ih

theorem pow_w (n : ℕ) : (ψ ^ n) (of 1) = of 0 ^ n * of 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ψ (of 1) = of 0 * of 1 := by simp [ψ]
    rw [pow_succ, MulAut.mul_apply, this, map_mul, pow_v, ih, pow_succ', mul_assoc]

theorem pow_y (n : ℕ) : (ψ ^ (n + 1)) (of 2) = ((ψ ^ n) (of 2))⁻¹ * (of 0 ^ n * of 1) := by
  have : ψ (of 2) = (of 2)⁻¹ * of 1 := by simp [ψ]
  rw [pow_succ, MulAut.mul_apply, this, map_mul, map_inv, pow_w]

theorem norm_w (n : ℕ) : norm (of 0 ^ n * of 1 : F 3) ≤ n + 1 := by
  simpa using FreeGroup.norm_mul_le (of 0 ^ n : F 3) (of 1)

theorem norm_le (n : ℕ) (i : Fin 3) : norm ((ψ ^ n) (of i)) ≤ (n + 1) ^ 2 := by
  have y : norm ((ψ ^ n) (of 2)) ≤ (n + 1) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := FreeGroup.norm_mul_le ((ψ ^ n) (of 2))⁻¹ (of 0 ^ n * of 1)
      have := norm_w n
      rw [pow_y]
      rw [FreeGroup.norm_inv_eq] at *
      nlinarith
  have := norm_w n
  match i with
  | 0 => rw [pow_v, FreeGroup.norm_of]; nlinarith
  | 1 => rw [pow_w]; nlinarith
  | 2 => exact y

/-! ## At least quadratic -/

/-- The word `vᵉ w vᵉ⁺² w ⋯` with `m` letters `w`. -/
def stairs (e : ℕ) : ℕ → Word 3
  | 0 => []
  | m + 1 => stairs e m ++ (List.replicate (2 * m + e) (0, true) ++ [(1, true)])

theorem mk_stairs (e m : ℕ) : mk (stairs e (m + 1)) = mk (stairs e m) * (of 0 ^ (2 * m + e) * of 1) := by
  have (k : ℕ) : mk (List.replicate k ((0 : Fin 3), true)) = of 0 ^ k := by
    rw [← FreeGroup.toWord_of_pow, FreeGroup.mk_toWord]
  rw [stairs, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, this]
  rfl

theorem pow_even (m : ℕ) : (ψ ^ (2 * m)) (of 2) = (mk (stairs 0 m))⁻¹ * of 2 * mk (stairs 1 m) := by
  induction m with
  | zero => simp [stairs, ← FreeGroup.one_eq_mk]
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, pow_y, pow_y, ih, mk_stairs, mk_stairs]; group

theorem mem_stairs {e m : ℕ} {l} (h : l ∈ stairs e m) : l = (0, true) ∨ l = (1, true) := by
  induction m with
  | zero => cases h
  | succ m ih => grind [stairs]

theorem length_stairs (e m : ℕ) : (stairs e m).length = m * (m + e) := by
  induction m with
  | zero => simp [stairs]
  | succ m ih => simp [stairs, ih]; ring

/-- No conjugate of a cyclically reduced word is shorter. -/
theorem length_le_norm_conj {L : Word 3} (reduced : FreeGroup.IsCyclicallyReduced L) (h : F 3) :
    L.length ≤ norm (h * mk L * h⁻¹) := by
  have powers (g : F 3) (k : ℕ) : norm (g ^ k) ≤ k * norm g := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (FreeGroup.norm_mul_le ..).trans (by omega)
  have exact (k : ℕ) : norm (mk L ^ k) = k * L.length := by
    rw [FreeGroup.pow_mk, FreeGroup.norm, FreeGroup.toWord_mk, (reduced.flatten_replicate k).isReduced.reduce_eq]
    simp
  have bound (k : ℕ) : k * L.length ≤ k * norm (h * mk L * h⁻¹) + 2 * norm h := by
    have := FreeGroup.norm_mul_le (h⁻¹ * (h * mk L * h⁻¹) ^ k) h
    have := FreeGroup.norm_mul_le h⁻¹ ((h * mk L * h⁻¹) ^ k)
    have := powers (h * mk L * h⁻¹) k
    have eq : h⁻¹ * (h * mk L * h⁻¹) ^ k * h = mk L ^ k := by rw [conj_pow]; group
    rw [← exact, ← eq]
    rw [FreeGroup.norm_inv_eq] at *
    omega
  by_contra! short
  have := bound (2 * norm h + 1)
  nlinarith

/-- Up to conjugation, the even iterates of `y₀` are cyclically reduced words of quadratic length. -/
theorem le_norm (n : ℕ) (h : F 3) : n ^ 2 ≤ norm (h * (ψ ^ (2 * n)) (of 2) * h⁻¹) := by
  obtain _ | m := n
  · simp
  let L : Word 3 := ((2, true) :: (stairs 1 m ++ [(0, true)])) ++ invRev (stairs 0 m)
  have conj : (ψ ^ (2 * (m + 1))) (of 2) = (mk (stairs 0 (m + 1)))⁻¹ * mk L * mk (stairs 0 (m + 1)) := by
    have : mk L = of 2 * (mk (stairs 1 m) * of 0) * (mk (stairs 0 m))⁻¹ := by
      simp only [L, FreeGroup.inv_mk, FreeGroup.of, FreeGroup.mul_mk]; rfl
    rw [pow_even, this, mk_stairs, mk_stairs]; group
  have negative {l} (hl : l ∈ invRev (stairs 0 m)) : l = (0, false) ∨ l = (1, false) := by
    simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hl
    obtain ⟨_, hl, rfl⟩ := hl
    obtain rfl | rfl := mem_stairs hl <;> simp
  have reduced : FreeGroup.IsCyclicallyReduced L := by
    refine ⟨List.IsChain.append (List.Pairwise.isChain (List.pairwise_of_forall_mem_list ?_))
      (List.Pairwise.isChain (List.pairwise_of_forall_mem_list ?_)) ?_, ?_⟩
    · grind [mem_stairs]
    · grind
    · cases m <;> simp [stairs, FreeGroup.invRev, List.getLast?_cons]
    · intro a ha b hb
      obtain rfl : (2, true) = b := by simpa [L] using hb
      have := List.mem_of_getLast? ha
      grind [mem_stairs]
  have long := length_le_norm_conj reduced (h * (mk (stairs 0 (m + 1)))⁻¹)
  have : L.length = 2 * m * m + m + 2 := by simp [L, length_stairs]; ring
  rw [conj]
  simp only [mul_inv_rev, inv_inv, mul_assoc] at long ⊢
  rcases m with _ | m <;> nlinarith

end Growth

/-- **Section 3.** The automorphism grows quadratically. -/
theorem E.quadraticGrowth : QuadraticGrowth :=
  let ⟨e⟩ := E.mappingTorus
  let ⟨e'⟩ := MappingTorus.nonempty_mulEquiv_of_conj _ _ Growth.basis_ψ
  ⟨Growth.ψ, ⟨e.trans e'⟩, Growth.norm_le, of 2, Growth.le_norm⟩

end SubgroupMembership
