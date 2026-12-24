import Lueck.Groups.Congruence
import Lueck.ManySolutions.Extension
import Lueck.Matrix

/-!
# Section 5: quotients with many solutions

Write the matrices modulo `z ^ m` as matrices over `F`, and apply `Step.exists_extension`. The exponent `h` in `u₁`
makes its two conditions, `2h ≤ d` and `2q ≤ dh`, hold with equality.
-/

noncomputable section

open Module Polynomial

namespace Lueck.Setting

variable {S : Setting}

/-- A `2 × 2` matrix modulo `z ^ m` is a `2m × 2m` matrix over `F`, with a block for each entry. -/
theorem exists_blocks (F : Type) [Field F] (m : ℕ) :
    ∃ L : Matrix (Fin 2) (Fin 2) (AdjoinRoot (X ^ m : F[X])) →ₐ[F] Matrix (Fin (2 * m)) (Fin (2 * m)) F,
      Function.Injective L :=
  let basis := (AdjoinRoot.powerBasis' (monic_X_pow (R := F) m)).basis.reindex (finCongr (natDegree_X_pow m))
  let flatten := (Matrix.compAlgEquiv (Fin 2) (Fin m) F F).trans (Matrix.reindexAlgEquiv F F finProdFinEquiv)
  ⟨flatten.toAlgHom.comp (Algebra.leftMulMatrix basis).mapMatrix,
    flatten.injective.comp (Matrix.map_injective (Algebra.leftMulMatrix_injective basis))⟩

/-- The elements of `G / Nₘ` as `2m × 2m` matrices over `F`. -/
theorem exists_representation (m : ℕ) :
    ∃ (ρ : S.G →* Matrix (Fin (2 * m)) (Fin (2 * m)) S.F) (u v : Step S.p S.F (Fin (2 * m))),
      S.N m = ρ.ker ∧ u.e = S.h ∧ v.e = 1 ∧ (∀ t, ρ (S.u₁ t) = u.eval t) ∧ ∀ t, ρ (S.u₂ t) = v.eval t := by
  let n := Fin (2 * m)
  obtain ⟨blocks, injective⟩ := exists_blocks S.F m
  obtain ⟨L, kernel⟩ : ∃ L : Matrix (Fin 2) (Fin 2) S.F[X] →ₐ[S.F] Matrix n n S.F,
      ∀ g, g ∈ S.N m ↔ L (S.toMatrix g) = 1 :=
    ⟨blocks.comp (AdjoinRoot.mkₐ _).mapMatrix, fun g => Subtype.ext_iff.trans (map_eq_one_iff blocks injective).symm⟩
  have step (E : Matrix (Fin 2) (Fin 2) S.F[X]) (square : E * E = 0) (e : ℕ) (he : ∃ i, e = S.p ^ i) :
      ∃ u : Step S.p S.F n, u.e = e ∧ ∀ t : S.F, L (1 + t ^ e • E) = u.eval t :=
    ⟨⟨L E, e, by rw [← map_mul, square, map_zero], he⟩, rfl, fun t => by rw [map_add, map_one, map_smul]; rfl⟩
  obtain ⟨u, hu, eu⟩ := step !![0, X; 0, 0] (by ext1 i j; fin_cases i <;> fin_cases j <;> simp) S.h S.h_eq_pow
  obtain ⟨v, hv, ev⟩ := step !![0, 0; X, 0] (by ext1 i j; fin_cases i <;> fin_cases j <;> simp) 1 ⟨0, rfl⟩
  refine ⟨L.toMonoidHom.comp (Matrix.SpecialLinearGroup.coeMonoidHom.comp S.toMatrix), u, v,
    Subgroup.ext kernel, hu, hv, fun t => ?_, fun t => ?_⟩
  · refine (congrArg L ((toMatrix_u₁ t).trans ?_)).trans (eu t)
    ext1 i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_C_mul]
  · refine (congrArg L ((toMatrix_u₂ t).trans ?_)).trans (ev t)
    ext1 i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_C_mul]

/-- **Proposition 5.1.** Every function on the points above the origin extends to a solution. -/
theorem exists_solution {m : ℕ} (hm : 2 ≤ m) (φ : S.H ⧸ (S.N m).subgroupOf S.H → S.F) :
    ∃ f ∈ S.solutions (S.N m), ∀ g : S.H, f g.val = φ g := by
  obtain ⟨ρ, u, v, kernel, hu, hv, ρ_u₁, ρ_u₂⟩ := exists_representation (S := S) m
  have same (g g' : S.G) : ρ g = ρ g' ↔ g⁻¹ * g' ∈ S.N m := by rw [kernel, ← ρ.eq_iff, eq_comm]
  -- The given function is a function `ψ` of the matrix.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (Fin (2 * m)) (Fin (2 * m)) S.F → S.F, ∀ g : S.H, ψ (ρ g) = φ g :=
    ⟨fun A => φ (Function.invFun (fun g : S.H => ρ g) A : S.H), fun g =>
      congrArg φ (QuotientGroup.eq.2 ((same _ _).1 (Function.invFun_eq (f := fun g : S.H => ρ g) ⟨g, rfl⟩)))⟩
  obtain ⟨f, origin, rows, columns⟩ := u.exists_extension (d := S.d) v (by simp [hu, hv, d])
    (by simp [hu, hv, d, card_F, sq, mul_assoc]) ψ
  -- The matrix and the position of a walk depend only on its end in the cover.
  refine ⟨Quotient.lift (fun g => f (ρ g) (x g) (y g)) fun g g' e => ?_,
    QuotientGroup.forall_mk.2 fun g => ⟨?_, ?_⟩, fun g => ?_⟩
  · have mem := QuotientGroup.leftRel_apply.1 e
    obtain ⟨ex, ey⟩ : x g = x g' ∧ y g = y g' := by simpa [mem_H, neg_add_eq_zero] using N_le_H hm mem
    simp only [(same g g').2 mem, ex, ey]
  · show (fun t => f (ρ (g * S.u₁ t)) (x (g * S.u₁ t)) (y (g * S.u₁ t))) ∈ _
    simpa [← ρ_u₁, ← map_mul, u₁_add, mul_assoc] using
      degreeAtMost.translate (rows (ρ (g * (S.u₁ (x g))⁻¹)) (y g)) (x g)
  · show (fun t => f (ρ (g * S.u₂ t)) (x (g * S.u₂ t)) (y (g * S.u₂ t))) ∈ _
    simpa [← ρ_u₂, ← map_mul, u₂_add, mul_assoc] using
      degreeAtMost.translate (columns (ρ (g * (S.u₂ (y g))⁻¹)) (x g)) (y g)
  · show f (ρ g) (x g.val) (y g.val) = φ g
    rw [x_coe, y_coe, origin, hψ]

/-- So there is an independent solution for every sheet. -/
theorem one_le_ν {m : ℕ} (hm : 2 ≤ m) : 1 ≤ S.ν (S.N m) := by
  have := Fintype.ofFinite (S.H ⧸ (S.N m).subgroupOf S.H)
  let restrict := LinearMap.funLeft S.F S.F (sheet (S.N m)) ∘ₗ (S.solutions (S.N m)).subtype
  have onto : Function.Surjective restrict := fun φ =>
    let ⟨f, hf, e⟩ := exists_solution hm φ
    ⟨⟨f, hf⟩, funext (QuotientGroup.forall_mk.2 e)⟩
  have count := restrict.finrank_range_le
  rw [LinearMap.range_eq_top.2 onto, finrank_top, finrank_pi, ← Nat.card_eq_fintype_card] at count
  exact (one_le_div (index_cast_pos ((S.N m).subgroupOf S.H))).2 (Nat.cast_le.2 count)

end Lueck.Setting
